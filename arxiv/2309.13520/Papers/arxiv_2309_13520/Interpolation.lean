module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The prime-counting
   Copeland-Erd\H{o}s constant", arXiv:2309.13520v1, https://arxiv.org/abs/2309.13520v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.PrimeGap.Cramer
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Prime-Counting Interpolation Kernel

This module formalizes the piecewise-linear derivative kernel and the globally differentiable,
strictly increasing prime-counting interpolation function $f : \mathbb{R} \to \mathbb{R}$ from
Section 2 of John M. Campbell, *The prime-counting Copeland–Erdős constant* (`arXiv:2309.13520v1`).

## Main declarations

- `Papers.arxiv_2309_13520.primeSeq`, `Papers.arxiv_2309_13520.gapSeq`: $1$-indexed prime
  sequence $p_m = \mathrm{nth}\ \mathrm{Prime}\ (m - 1)$ and prime gaps $g_m = p_{m+1} - p_m$.
- `Papers.arxiv_2309_13520.q1Param`, `Papers.arxiv_2309_13520.q2Param`,
  `Papers.arxiv_2309_13520.q2Param_eq_reduced`, `Papers.arxiv_2309_13520.hEps`,
  `Papers.arxiv_2309_13520.hEps_bounds`, `Papers.arxiv_2309_13520.integral_hEps`:
  piecewise-linear interpolation kernel on $[p_m, p_{m+1}]$ when $1/g_{m-1} > 1/g_m$.
- `Papers.arxiv_2309_13520.r1Param`, `Papers.arxiv_2309_13520.r2Param`,
  `Papers.arxiv_2309_13520.r2Param_eq_reduced`, `Papers.arxiv_2309_13520.hDelta`,
  `Papers.arxiv_2309_13520.hDelta_bounds`, `Papers.arxiv_2309_13520.integral_hDelta`:
  piecewise-linear interpolation kernel on $[p_m, p_{m+1}]$ when $1/g_{m-1} < 1/g_m$.
- `Papers.arxiv_2309_13520.hNull`, `Papers.arxiv_2309_13520.gapKernel`,
  `Papers.arxiv_2309_13520.gapKernel_sandwich`, `Papers.arxiv_2309_13520.integral_gapKernel`:
  unified continuous derivative kernel on $[p_m, p_{m+1}]$ with unit integral and min/max bounds.
- `Papers.arxiv_2309_13520.primeCountingInterp`,
  `Papers.arxiv_2309_13520.differentiable_primeCountingInterp`,
  `Papers.arxiv_2309_13520.deriv_primeCountingInterp_of_three_le`,
  `Papers.arxiv_2309_13520.strictMono_primeCountingInterp`,
  `Papers.arxiv_2309_13520.primeCountingInterp_pos_of_nonneg`,
  `Papers.arxiv_2309_13520.floor_primeCountingInterp_eq_primeCounting`:
  smooth interpolation $f(x)$ of $\pi(x)$ with $\lfloor f(x) \rfloor = \pi(\lfloor x \rfloor)$
  for all $x \ge 0$.

## Source correspondence

- `main.tex` (Section 2, proof of Theorem 2):
  - `eq:q2m`, `eq:qreduced`, `eq:epsilonmsmall`, `eq:inviewqred`: `q1Param`, `q2Param`,
    `q2Param_eq_reduced`, `q2Param_pos`, `q2Param_lt`, `hEps`, `hEps_bounds`, `integral_hEps`.
  - `eq:setr2m`, `eq:r2reduce`, `eq:recallepsilonupper`: `r1Param`, `r2Param`,
    `r2Param_eq_reduced`, `r2Param_gt`, `hDelta`, `hDelta_bounds`, `integral_hDelta`.
  - Piece-wise definition of $f(x)$ and min/max derivative bounds: `hNull`, `gapKernel`,
    `gapKernel_sandwich`, `primeCountingInterp`, `differentiable_primeCountingInterp`,
    `deriv_primeCountingInterp_of_three_le`, `strictMono_primeCountingInterp`,
    `primeCountingInterp_pos_of_nonneg`, `floor_primeCountingInterp_eq_primeCounting`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory intervalIntegral Filter Set Topology PaperLib

namespace Papers.arxiv_2309_13520

/-! ### 1. One-Indexed Prime and Prime-Gap Sequences -/

/-- The `1`-indexed `m`-th prime `p_m = Nat.nth Nat.Prime (m - 1)`, so `p_1 = 2`, `p_2 = 3`,
`p_3 = 5`, and so on. -/
noncomputable def primeSeq (m : ℕ) : ℕ :=
  Nat.nth Nat.Prime (m - 1)

/-- Definitional equality for `primeSeq`. -/
lemma primeSeq_def (m : ℕ) : primeSeq m = Nat.nth Nat.Prime (m - 1) :=
  rfl

/-- The `1`-indexed `m`-th prime gap `g_m = Nat.primeGap (m - 1) = p_{m+1} - p_m` for `m ≥ 1`. -/
noncomputable def gapSeq (m : ℕ) : ℕ :=
  Nat.primeGap (m - 1)

/-- Definitional equality for `gapSeq`. -/
lemma gapSeq_def (m : ℕ) : gapSeq m = Nat.primeGap (m - 1) :=
  rfl

/-- The first prime is `p_1 = 2`. -/
@[simp]
theorem primeSeq_one : primeSeq 1 = 2 := by
  simp [primeSeq_def]

/-- The second prime is `p_2 = 3`. -/
@[simp]
theorem primeSeq_two : primeSeq 2 = 3 := by
  simp [primeSeq_def]

/-- The third prime is `p_3 = 5`. -/
@[simp]
theorem primeSeq_three : primeSeq 3 = 5 := by
  simp [primeSeq_def]

/-- The first prime gap is `g_1 = 1`. -/
@[simp]
theorem gapSeq_one : gapSeq 1 = 1 := by
  simp [gapSeq_def, Nat.primeGap_zero]

/-- The second prime gap is `g_2 = 2`. -/
@[simp]
theorem gapSeq_two : gapSeq 2 = 2 := by
  simp [gapSeq_def, Nat.primeGap_one]

/-- For `m ≥ 1`, consecutive `1`-indexed primes satisfy `p_m < p_{m+1}`. -/
theorem primeSeq_lt_primeSeq_succ {m : ℕ} (hm : 1 ≤ m) :
    primeSeq m < primeSeq (m + 1) := by
  rw [primeSeq_def, primeSeq_def, Nat.add_sub_cancel]
  have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [← h1]
  exact Nat.nth_prime_lt_nth_prime_succ (m - 1)

/-- For `m ≥ 1`, consecutive `1`-indexed primes satisfy `(p_m : ℝ) < (p_{m+1} : ℝ)`. -/
theorem primeSeq_lt_primeSeq_succ_real {m : ℕ} (hm : 1 ≤ m) :
    (primeSeq m : ℝ) < (primeSeq (m + 1) : ℝ) :=
  Nat.cast_lt.mpr (primeSeq_lt_primeSeq_succ hm)

/-- Every `1`-indexed prime gap is strictly positive. -/
theorem gapSeq_pos (m : ℕ) : 0 < gapSeq m :=
  Nat.primeGap_pos (m - 1)

/-- Every `1`-indexed prime gap is strictly positive as a real number. -/
theorem gapSeq_pos_real (m : ℕ) : (0 : ℝ) < (gapSeq m : ℝ) :=
  Nat.cast_pos.mpr (gapSeq_pos m)

/-- Every `1`-indexed prime gap is nonzero as a real number. -/
theorem gapSeq_ne_zero_real (m : ℕ) : (gapSeq m : ℝ) ≠ 0 :=
  (gapSeq_pos_real m).ne'

/-- For `m ≥ 2`, the `1`-indexed prime gap satisfies `2 ≤ gapSeq m`. -/
theorem two_le_gapSeq {m : ℕ} (hm : 2 ≤ m) : 2 ≤ gapSeq m :=
  Nat.two_le_primeGap (by omega)

/-- For `m ≥ 1`, `p_m + g_m = p_{m+1}`. -/
theorem primeSeq_add_gapSeq {m : ℕ} (hm : 1 ≤ m) :
    primeSeq m + gapSeq m = primeSeq (m + 1) := by
  rw [primeSeq_def, primeSeq_def, gapSeq_def, Nat.add_sub_cancel]
  have h1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [← h1]
  exact Nat.nth_prime_add_primeGap (m - 1)

/-- Real-valued form of `p_m + g_m = p_{m+1}` for `m ≥ 1`. -/
theorem primeSeq_add_gapSeq_real {m : ℕ} (hm : 1 ≤ m) :
    (primeSeq m : ℝ) + (gapSeq m : ℝ) = (primeSeq (m + 1) : ℝ) := by
  exact_mod_cast primeSeq_add_gapSeq hm

/-- For `m ≥ 2` and `x ∈ [p_m, p_{m+1})`, `(Nat.floor x).primeCounting = m`. -/
theorem primeCounting_floor_eq_of_mem_Ico {m : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (hlo : (primeSeq m : ℝ) ≤ x) (hhi : x < (primeSeq (m + 1) : ℝ)) :
    (Nat.floor x).primeCounting = m := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hlo
  have hfloor_lo : primeSeq m ≤ Nat.floor x := Nat.le_floor hlo
  have hfloor_hi : Nat.floor x < primeSeq (m + 1) := (Nat.floor_lt hx0).mpr hhi
  rw [primeSeq_def] at hfloor_lo
  rw [primeSeq_def, Nat.add_sub_cancel] at hfloor_hi
  exact Nat.primeCounting_eq_of_mem_Ico (by omega) hfloor_lo hfloor_hi

/-- Every `x ≥ 3` lies in `[p_m, p_{m+1})` with `m = (Nat.floor x).primeCounting ≥ 2`. -/
theorem mem_Ico_primeSeq_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    2 ≤ (Nat.floor x).primeCounting ∧
      (primeSeq (Nat.floor x).primeCounting : ℝ) ≤ x ∧
        x < (primeSeq ((Nat.floor x).primeCounting + 1) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  have h3floor : 3 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
  set m := (Nat.floor x).primeCounting
  have hm2 : 2 ≤ m := by
    have hmono := Nat.monotone_primeCounting h3floor
    have h3pc : (3 : ℕ).primeCounting = 2 :=
      Nat.primeCounting_eq_of_mem_Ico (by omega) (by norm_num) (by norm_num)
    omega
  obtain ⟨hlo, hhi⟩ := (Nat.primeCounting_eq_iff_mem_Ico (by omega : 1 ≤ m)).mp rfl
  refine ⟨hm2, ?_, ?_⟩
  · rw [primeSeq_def]
    exact le_trans (Nat.cast_le.mpr hlo) (Nat.floor_le hx0)
  · rw [primeSeq_def, Nat.add_sub_cancel]
    have hsucc : Nat.floor x + 1 ≤ Nat.nth Nat.Prime m := Nat.succ_le_of_lt hhi
    have hlt : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one x
    exact lt_of_lt_of_le hlt (Nat.cast_le.mpr hsucc)

/-! ### 2. Piecewise-Linear Kernel for Decreasing Prime Gaps -/

/-- Knot abscissa `q_1^{(m)} = p_m + ε` on `[p_m, p_{m+1}]`. -/
noncomputable def q1Param (ε : ℝ) (m : ℕ) : ℝ :=
  (primeSeq m : ℝ) + ε

/-- Definitional equality for `q1Param`. -/
lemma q1Param_def (ε : ℝ) (m : ℕ) : q1Param ε m = (primeSeq m : ℝ) + ε :=
  rfl

/-- Knot ordinate `q_2^{(m)}` defined so that the piecewise-linear kernel on `[p_m, p_{m+1}]`
with breakpoint `(q_1^{(m)}, q_2^{(m)})` integrates to `1`. -/
noncomputable def q2Param (ε : ℝ) (m : ℕ) : ℝ :=
  (q1Param ε m * ((gapSeq (m - 1) : ℝ) - (gapSeq m : ℝ))) /
      ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) +
    ((gapSeq m : ℝ) * (primeSeq m : ℝ) - (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) +
        (gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ)) /
      ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2)

/-- Definitional equality for `q2Param`. -/
lemma q2Param_def (ε : ℝ) (m : ℕ) :
    q2Param ε m =
      (q1Param ε m * ((gapSeq (m - 1) : ℝ) - (gapSeq m : ℝ))) /
          ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) +
        ((gapSeq m : ℝ) * (primeSeq m : ℝ) - (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) +
            (gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ)) /
          ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) :=
  rfl

/-- Algebraic reduction of `q2Param ε m` to `(ε * (1 / g_m - 1 / g_{m-1})) / g_m + 1 / g_m`. -/
theorem q2Param_eq_reduced (ε : ℝ) (m : ℕ) :
    q2Param ε m =
      (ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ))) / (gapSeq m : ℝ) +
        1 / (gapSeq m : ℝ) := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  rw [q2Param_def, q1Param_def]
  field_simp
  ring

/-- When `1 / g_{m-1} > 1 / g_m` and `ε < 1 / (1 / g_{m-1} - 1 / g_m)`, `0 < q2Param ε m`. -/
theorem q2Param_pos {ε : ℝ} {m : ℕ}
    (hgt : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ))
    (hε_lt : ε < 1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) :
    0 < q2Param ε m := by
  rw [q2Param_eq_reduced]
  have hg2 : (0 : ℝ) < (gapSeq m : ℝ) := gapSeq_pos_real m
  have hdiff : 0 < 1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ) := sub_pos.mpr hgt
  have hmul : ε * (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)) < 1 :=
    (lt_div_iff₀ hdiff).mp hε_lt
  have hnum : 0 < ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) + 1 := by linarith
  have hpos : 0 < (ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) + 1) / (gapSeq m : ℝ) :=
    div_pos hnum hg2
  calc
    (0 : ℝ) < (ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) + 1) / (gapSeq m : ℝ) := hpos
    _ = (ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ))) / (gapSeq m : ℝ) +
          1 / (gapSeq m : ℝ) := by ring

/-- When `1 / g_{m-1} > 1 / g_m` and `0 < ε`, `q2Param ε m < 1 / g_m`. -/
theorem q2Param_lt {ε : ℝ} {m : ℕ}
    (hgt : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ))
    (hε_pos : 0 < ε) :
    q2Param ε m < 1 / (gapSeq m : ℝ) := by
  rw [q2Param_eq_reduced]
  have hg2 : (0 : ℝ) < (gapSeq m : ℝ) := gapSeq_pos_real m
  have hneg : ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg hε_pos (sub_neg.mpr hgt)
  have hdiv : (ε * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ))) / (gapSeq m : ℝ) < 0 :=
    div_neg_of_neg_of_pos hneg hg2
  linarith

/-- Piecewise-linear derivative kernel `h_ε^{(m)}(x)` on `[p_m, p_{m+1}]` for the decreasing-gap
regime `1 / g_{m-1} > 1 / g_m`. -/
noncomputable def hEps (ε : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (primeSeq m : ℝ) + ε then
    (1 - q2Param ε m * (gapSeq (m - 1) : ℝ)) /
        ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m)) * x +
      (q2Param ε m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - q1Param ε m) /
        ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m))
  else
    (1 - q2Param ε m * (gapSeq m : ℝ)) /
        ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m)) * x +
      (q2Param ε m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - q1Param ε m) /
        ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m))

/-- Definitional equality for `hEps`. -/
lemma hEps_def (ε : ℝ) (m : ℕ) (x : ℝ) :
    hEps ε m x =
      if x ≤ (primeSeq m : ℝ) + ε then
        (1 - q2Param ε m * (gapSeq (m - 1) : ℝ)) /
            ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m)) * x +
          (q2Param ε m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - q1Param ε m) /
            ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m))
      else
        (1 - q2Param ε m * (gapSeq m : ℝ)) /
            ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m)) * x +
          (q2Param ε m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - q1Param ε m) /
            ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m)) :=
  rfl

private noncomputable def hEpsLeft (ε : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 - q2Param ε m * (gapSeq (m - 1) : ℝ)) /
      ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m)) * x +
    (q2Param ε m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - q1Param ε m) /
      ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - q1Param ε m))

private noncomputable def hEpsRight (ε : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 - q2Param ε m * (gapSeq m : ℝ)) /
      ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m)) * x +
    (q2Param ε m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - q1Param ε m) /
      ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - q1Param ε m))

private lemma hEpsLeft_at_primeSeq (ε : ℝ) (m : ℕ) (hε : ε ≠ 0) :
    hEpsLeft ε m (primeSeq m : ℝ) = 1 / (gapSeq (m - 1) : ℝ) := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  unfold hEpsLeft
  rw [q1Param_def]
  have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + ε) ≠ 0 := by intro h; apply hε; linarith
  field_simp
  ring

private lemma hEpsLeft_at_knot (ε : ℝ) (m : ℕ) (hε : ε ≠ 0) :
    hEpsLeft ε m ((primeSeq m : ℝ) + ε) = q2Param ε m := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  unfold hEpsLeft
  rw [q1Param_def]
  have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + ε) ≠ 0 := by intro h; apply hε; linarith
  field_simp
  ring

private lemma hEpsRight_at_knot {ε : ℝ} {m : ℕ} (hm : 1 ≤ m) (hε : ε < 1) :
    hEpsRight ε m ((primeSeq m : ℝ) + ε) = q2Param ε m := by
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  unfold hEpsRight
  rw [q1Param_def, hp]
  have hd : (primeSeq m : ℝ) + (gapSeq m : ℝ) - ((primeSeq m : ℝ) + ε) ≠ 0 := by linarith
  field_simp
  ring

private lemma hEpsRight_at_primeSeq_succ {ε : ℝ} {m : ℕ} (hm : 1 ≤ m) (hε : ε < 1) :
    hEpsRight ε m (primeSeq (m + 1) : ℝ) = 1 / (gapSeq m : ℝ) := by
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  unfold hEpsRight
  rw [q1Param_def, hp]
  have hd : (primeSeq m : ℝ) + (gapSeq m : ℝ) - ((primeSeq m : ℝ) + ε) ≠ 0 := by linarith
  field_simp
  ring

/-- Left endpoint value `hEps ε m p_m = 1 / g_{m-1}` for `0 < ε`. -/
theorem hEps_left_endpoint {ε : ℝ} {m : ℕ} (hε : 0 < ε) :
    hEps ε m (primeSeq m : ℝ) = 1 / (gapSeq (m - 1) : ℝ) := by
  rw [hEps_def, ite_eq_left (by linarith)]
  exact hEpsLeft_at_primeSeq ε m hε.ne'

/-- Right endpoint value `hEps ε m p_{m+1} = 1 / g_m` for `1 ≤ m` and `ε < 1`. -/
theorem hEps_right_endpoint {ε : ℝ} {m : ℕ} (hm : 1 ≤ m) (hε : ε < 1) :
    hEps ε m (primeSeq (m + 1) : ℝ) = 1 / (gapSeq m : ℝ) := by
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  rw [hEps_def, ite_eq_right (by linarith)]
  exact hEpsRight_at_primeSeq_succ hm hε

/-- Global continuity of `hEps ε m` on `ℝ` for `1 ≤ m` and `0 < ε < 1`. -/
theorem continuous_hEps {ε : ℝ} {m : ℕ} (hm : 1 ≤ m) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    Continuous (hEps ε m) := by
  have hcontL : Continuous (hEpsLeft ε m) := by unfold hEpsLeft; fun_prop
  have hcontR : Continuous (hEpsRight ε m) := by unfold hEpsRight; fun_prop
  have heq : hEps ε m = fun x ↦ if x ≤ (primeSeq m : ℝ) + ε then hEpsLeft ε m x
      else hEpsRight ε m x := rfl
  rw [heq]
  exact Continuous.if_le hcontL hcontR continuous_id continuous_const fun _ h ↦ by
    rw [h, hEpsLeft_at_knot ε m hε_pos.ne', hEpsRight_at_knot hm hε_lt]

/-- Two-sided bounds `0 < q2Param ε m ≤ hEps ε m x ≤ 1 / g_{m-1}` on `[p_m, p_{m+1}]` in the
decreasing-gap regime `1 / g_{m-1} > 1 / g_m`. -/
theorem hEps_bounds {ε : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hgt : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ))
    (hε_pos : 0 < ε)
    (hε_lt : ε < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    {x : ℝ} (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    0 < q2Param ε m ∧ q2Param ε m ≤ hEps ε m x ∧ hEps ε m x ≤ 1 / (gapSeq (m - 1) : ℝ) := by
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε2 : ε < 1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)) :=
    lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hq_pos : 0 < q2Param ε m := q2Param_pos hgt hε2
  have hq_lt : q2Param ε m < 1 / (gapSeq m : ℝ) := q2Param_lt hgt hε_pos
  refine ⟨hq_pos, ?_⟩
  by_cases hxm : x ≤ (primeSeq m : ℝ) + ε
  · have hval : hEps ε m x =
        q2Param ε m + (1 / (gapSeq (m - 1) : ℝ) - q2Param ε m) *
          (((primeSeq m : ℝ) + ε - x) / ε) := by
      have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + ε) = -ε := by ring
      rw [hEps_def, ite_eq_left hxm, q1Param_def, hd]
      field_simp
      ring
    have hfrac_nonneg : 0 ≤ ((primeSeq m : ℝ) + ε - x) / ε :=
      div_nonneg (by linarith) hε_pos.le
    have hfrac_le_one : ((primeSeq m : ℝ) + ε - x) / ε ≤ 1 :=
      (div_le_one hε_pos).mpr (by linarith)
    have hdiff_nonneg : 0 ≤ 1 / (gapSeq (m - 1) : ℝ) - q2Param ε m := by linarith
    rw [hval]
    refine ⟨by nlinarith, ?_⟩
    nlinarith
  · push Not at hxm
    have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
      (primeSeq_add_gapSeq_real hm).symm
    have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
    have hden_pos : 0 < (primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε) := by linarith
    have hval : hEps ε m x =
        q2Param ε m + (1 / (gapSeq m : ℝ) - q2Param ε m) *
          ((x - ((primeSeq m : ℝ) + ε)) /
            ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε))) := by
      have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
      have hden_ne : (primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε) ≠ 0 := hden_pos.ne'
      rw [hEps_def, ite_eq_right (not_le.mpr hxm), q1Param_def]
      field_simp
      ring
    have hfrac_nonneg :
        0 ≤ (x - ((primeSeq m : ℝ) + ε)) /
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε)) :=
      div_nonneg (by linarith) hden_pos.le
    have hfrac_le_one :
        (x - ((primeSeq m : ℝ) + ε)) /
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε)) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    have hdiff_nonneg : 0 ≤ 1 / (gapSeq m : ℝ) - q2Param ε m := by linarith
    rw [hval]
    refine ⟨by nlinarith, ?_⟩
    nlinarith

private lemma integral_affine_endpoints {a b c d : ℝ} :
    ∫ x in c..d, (a * x + b) = ((a * c + b) + (a * d + b)) / 2 * (d - c) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ a * x + b) volume c d :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable c d
  have hsub : ∫ x in c..d, (a * x + b) = (a / 2 * d ^ 2 + b * d) - (a / 2 * c ^ 2 + b * c) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ a / 2 * t ^ 2 + b * t) (fun x _ ↦ ?_) hint
    have h1 : HasDerivAt (fun t : ℝ ↦ a / 2 * t ^ 2 + b * t)
        (a / 2 * (↑(2 : ℕ) * x ^ (2 - 1)) + b * 1) x :=
      ((hasDerivAt_pow 2 x).const_mul (a / 2)).add ((hasDerivAt_id' x).const_mul b)
    exact h1.congr_deriv (by norm_num; ring)
  rw [hsub]
  ring

/-- Exact unit interval integral `∫ k in p_m..p_{m+1}, hEps ε m k = 1` for `1 ≤ m` and
`0 < ε < 1`. -/
theorem integral_hEps {ε : ℝ} {m : ℕ} (hm : 1 ≤ m) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ∫ k in (primeSeq m : ℝ)..(primeSeq (m + 1) : ℝ), hEps ε m k = 1 := by
  have hp' : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  have hcont := continuous_hEps hm hε_pos hε_lt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (primeSeq m : ℝ) ((primeSeq m : ℝ) + ε))
    (hcont.intervalIntegrable (μ := volume) ((primeSeq m : ℝ) + ε) (primeSeq (m + 1) : ℝ))
  rw [← hsplit]
  have hL_eq : ∀ x ∈ uIcc (primeSeq m : ℝ) ((primeSeq m : ℝ) + ε),
      hEps ε m x = hEpsLeft ε m x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (primeSeq m : ℝ) ≤ (primeSeq m : ℝ) + ε)] at hx
    exact ite_eq_left hx.2
  have hR_eq : ∀ x ∈ uIcc ((primeSeq m : ℝ) + ε) (primeSeq (m + 1) : ℝ),
      hEps ε m x = hEpsRight ε m x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (primeSeq m : ℝ) + ε ≤ (primeSeq (m + 1) : ℝ))] at hx
    by_cases hxq : x = (primeSeq m : ℝ) + ε
    · rw [hxq, hEps_def, ite_eq_left le_rfl]
      exact (hEpsLeft_at_knot ε m hε_pos.ne').trans (hEpsRight_at_knot hm hε_lt).symm
    · exact ite_eq_right (fun hle ↦ hxq (le_antisymm hle hx.1))
  rw [intervalIntegral.integral_congr hL_eq, intervalIntegral.integral_congr hR_eq]
  have hL_int : ∫ x in (primeSeq m : ℝ)..((primeSeq m : ℝ) + ε), hEpsLeft ε m x =
      (1 / (gapSeq (m - 1) : ℝ) + q2Param ε m) / 2 * ε := by
    have heq : ∫ x in (primeSeq m : ℝ)..((primeSeq m : ℝ) + ε), hEpsLeft ε m x =
        (hEpsLeft ε m (primeSeq m : ℝ) + hEpsLeft ε m ((primeSeq m : ℝ) + ε)) / 2 *
          (((primeSeq m : ℝ) + ε) - (primeSeq m : ℝ)) := by
      unfold hEpsLeft
      exact integral_affine_endpoints
    rw [heq, hEpsLeft_at_primeSeq ε m hε_pos.ne', hEpsLeft_at_knot ε m hε_pos.ne',
      add_sub_cancel_left]
  have hR_int : ∫ x in ((primeSeq m : ℝ) + ε)..(primeSeq (m + 1) : ℝ), hEpsRight ε m x =
      (q2Param ε m + 1 / (gapSeq m : ℝ)) / 2 * ((gapSeq m : ℝ) - ε) := by
    have heq : ∫ x in ((primeSeq m : ℝ) + ε)..(primeSeq (m + 1) : ℝ), hEpsRight ε m x =
        (hEpsRight ε m ((primeSeq m : ℝ) + ε) + hEpsRight ε m (primeSeq (m + 1) : ℝ)) / 2 *
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + ε)) := by
      unfold hEpsRight
      exact integral_affine_endpoints
    rw [heq, hEpsRight_at_knot hm hε_lt, hEpsRight_at_primeSeq_succ hm hε_lt, hp']
    ring
  rw [hL_int, hR_int, q2Param_eq_reduced]
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  field_simp
  ring

/-! ### 3. Piecewise-Linear Kernel for Increasing Prime Gaps -/

/-- Knot abscissa `r_1^{(m)} = p_m + δ` on `[p_m, p_{m+1}]`. -/
noncomputable def r1Param (δ : ℝ) (m : ℕ) : ℝ :=
  (primeSeq m : ℝ) + δ

/-- Definitional equality for `r1Param`. -/
lemma r1Param_def (δ : ℝ) (m : ℕ) : r1Param δ m = (primeSeq m : ℝ) + δ :=
  rfl

/-- Knot ordinate `r_2^{(m)}` defined so that the piecewise-linear kernel on `[p_m, p_{m+1}]`
with breakpoint `(r_1^{(m)}, r_2^{(m)})` integrates to `1`. -/
noncomputable def r2Param (δ : ℝ) (m : ℕ) : ℝ :=
  (r1Param δ m * ((gapSeq (m - 1) : ℝ) - (gapSeq m : ℝ))) /
      ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) +
    ((gapSeq m : ℝ) * (primeSeq m : ℝ) - (gapSeq (m - 1) : ℝ) * (primeSeq (m + 1) : ℝ) +
        2 * (gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ)) /
      ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2)

/-- Definitional equality for `r2Param`. -/
lemma r2Param_def (δ : ℝ) (m : ℕ) :
    r2Param δ m =
      (r1Param δ m * ((gapSeq (m - 1) : ℝ) - (gapSeq m : ℝ))) /
          ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) +
        ((gapSeq m : ℝ) * (primeSeq m : ℝ) - (gapSeq (m - 1) : ℝ) * (primeSeq (m + 1) : ℝ) +
            2 * (gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ)) /
          ((gapSeq (m - 1) : ℝ) * (gapSeq m : ℝ) ^ 2) :=
  rfl

/-- Algebraic reduction of `r2Param δ m` to `(δ * (1 / g_m - 1 / g_{m-1})) / g_m + 1 / g_m`
for `1 ≤ m`. -/
theorem r2Param_eq_reduced (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    r2Param δ m =
      (δ * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ))) / (gapSeq m : ℝ) +
        1 / (gapSeq m : ℝ) := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  rw [r2Param_def, r1Param_def, hp]
  field_simp
  ring

/-- When `1 / g_{m-1} < 1 / g_m`, `1 ≤ m`, and `0 < δ`, `1 / g_m < r2Param δ m`. -/
theorem r2Param_gt {δ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlt : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ))
    (hδ_pos : 0 < δ) :
    1 / (gapSeq m : ℝ) < r2Param δ m := by
  rw [r2Param_eq_reduced δ hm]
  have hg2 : (0 : ℝ) < (gapSeq m : ℝ) := gapSeq_pos_real m
  have hpos : 0 < δ * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) :=
    mul_pos hδ_pos (sub_pos.mpr hlt)
  have hdiv : 0 < (δ * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ))) / (gapSeq m : ℝ) :=
    div_pos hpos hg2
  linarith

/-- Piecewise-linear derivative kernel `h_δ^{(m)}(x)` on `[p_m, p_{m+1}]` for the increasing-gap
regime `1 / g_{m-1} < 1 / g_m`. -/
noncomputable def hDelta (δ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (primeSeq m : ℝ) + δ then
    (1 - r2Param δ m * (gapSeq (m - 1) : ℝ)) /
        ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m)) * x +
      (r2Param δ m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - r1Param δ m) /
        ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m))
  else
    (1 - r2Param δ m * (gapSeq m : ℝ)) /
        ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m)) * x +
      (r2Param δ m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - r1Param δ m) /
        ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m))

/-- Definitional equality for `hDelta`. -/
lemma hDelta_def (δ : ℝ) (m : ℕ) (x : ℝ) :
    hDelta δ m x =
      if x ≤ (primeSeq m : ℝ) + δ then
        (1 - r2Param δ m * (gapSeq (m - 1) : ℝ)) /
            ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m)) * x +
          (r2Param δ m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - r1Param δ m) /
            ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m))
      else
        (1 - r2Param δ m * (gapSeq m : ℝ)) /
            ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m)) * x +
          (r2Param δ m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - r1Param δ m) /
            ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m)) :=
  rfl

private noncomputable def hDeltaLeft (δ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 - r2Param δ m * (gapSeq (m - 1) : ℝ)) /
      ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m)) * x +
    (r2Param δ m * (gapSeq (m - 1) : ℝ) * (primeSeq m : ℝ) - r1Param δ m) /
      ((gapSeq (m - 1) : ℝ) * ((primeSeq m : ℝ) - r1Param δ m))

private noncomputable def hDeltaRight (δ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 - r2Param δ m * (gapSeq m : ℝ)) /
      ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m)) * x +
    (r2Param δ m * (gapSeq m : ℝ) * (primeSeq (m + 1) : ℝ) - r1Param δ m) /
      ((gapSeq m : ℝ) * ((primeSeq (m + 1) : ℝ) - r1Param δ m))

private lemma hDeltaLeft_at_primeSeq (δ : ℝ) (m : ℕ) (hδ : δ ≠ 0) :
    hDeltaLeft δ m (primeSeq m : ℝ) = 1 / (gapSeq (m - 1) : ℝ) := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  unfold hDeltaLeft
  rw [r1Param_def]
  have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + δ) ≠ 0 := by intro h; apply hδ; linarith
  field_simp
  ring

private lemma hDeltaLeft_at_knot (δ : ℝ) (m : ℕ) (hδ : δ ≠ 0) :
    hDeltaLeft δ m ((primeSeq m : ℝ) + δ) = r2Param δ m := by
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  unfold hDeltaLeft
  rw [r1Param_def]
  have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + δ) ≠ 0 := by intro h; apply hδ; linarith
  field_simp
  ring

private lemma hDeltaRight_at_knot {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ : δ < 1) :
    hDeltaRight δ m ((primeSeq m : ℝ) + δ) = r2Param δ m := by
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  unfold hDeltaRight
  rw [r1Param_def, hp]
  have hd : (primeSeq m : ℝ) + (gapSeq m : ℝ) - ((primeSeq m : ℝ) + δ) ≠ 0 := by linarith
  field_simp
  ring

private lemma hDeltaRight_at_primeSeq_succ {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ : δ < 1) :
    hDeltaRight δ m (primeSeq (m + 1) : ℝ) = 1 / (gapSeq m : ℝ) := by
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  unfold hDeltaRight
  rw [r1Param_def, hp]
  have hd : (primeSeq m : ℝ) + (gapSeq m : ℝ) - ((primeSeq m : ℝ) + δ) ≠ 0 := by linarith
  field_simp
  ring

/-- Left endpoint value `hDelta δ m p_m = 1 / g_{m-1}` for `0 < δ`. -/
theorem hDelta_left_endpoint {δ : ℝ} {m : ℕ} (hδ : 0 < δ) :
    hDelta δ m (primeSeq m : ℝ) = 1 / (gapSeq (m - 1) : ℝ) := by
  rw [hDelta_def, ite_eq_left (by linarith)]
  exact hDeltaLeft_at_primeSeq δ m hδ.ne'

/-- Right endpoint value `hDelta δ m p_{m+1} = 1 / g_m` for `1 ≤ m` and `δ < 1`. -/
theorem hDelta_right_endpoint {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ : δ < 1) :
    hDelta δ m (primeSeq (m + 1) : ℝ) = 1 / (gapSeq m : ℝ) := by
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  rw [hDelta_def, ite_eq_right (by linarith)]
  exact hDeltaRight_at_primeSeq_succ hm hδ

/-- Global continuity of `hDelta δ m` on `ℝ` for `1 ≤ m` and `0 < δ < 1`. -/
theorem continuous_hDelta {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    Continuous (hDelta δ m) := by
  have hcontL : Continuous (hDeltaLeft δ m) := by unfold hDeltaLeft; fun_prop
  have hcontR : Continuous (hDeltaRight δ m) := by unfold hDeltaRight; fun_prop
  have heq : hDelta δ m = fun x ↦ if x ≤ (primeSeq m : ℝ) + δ then hDeltaLeft δ m x
      else hDeltaRight δ m x := rfl
  rw [heq]
  exact Continuous.if_le hcontL hcontR continuous_id continuous_const fun _ h ↦ by
    rw [h, hDeltaLeft_at_knot δ m hδ_pos.ne', hDeltaRight_at_knot hm hδ_lt]

/-- Two-sided bounds `0 < 1 / g_{m-1} ≤ hDelta δ m x ≤ r2Param δ m` on `[p_m, p_{m+1}]` in the
increasing-gap regime `1 / g_{m-1} < 1 / g_m`. -/
theorem hDelta_bounds {δ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hlt : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ))
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {x : ℝ} (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    0 < 1 / (gapSeq (m - 1) : ℝ) ∧
      1 / (gapSeq (m - 1) : ℝ) ≤ hDelta δ m x ∧ hDelta δ m x ≤ r2Param δ m := by
  have hg1_pos : (0 : ℝ) < 1 / (gapSeq (m - 1) : ℝ) := one_div_pos.mpr (gapSeq_pos_real (m - 1))
  have hr_gt : 1 / (gapSeq m : ℝ) < r2Param δ m := r2Param_gt hm hlt hδ_pos
  refine ⟨hg1_pos, ?_⟩
  by_cases hxm : x ≤ (primeSeq m : ℝ) + δ
  · have hval : hDelta δ m x =
        1 / (gapSeq (m - 1) : ℝ) + (r2Param δ m - 1 / (gapSeq (m - 1) : ℝ)) *
          ((x - (primeSeq m : ℝ)) / δ) := by
      have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
      have hδ_ne : δ ≠ 0 := hδ_pos.ne'
      have hd : (primeSeq m : ℝ) - ((primeSeq m : ℝ) + δ) = -δ := by ring
      rw [hDelta_def, ite_eq_left hxm, r1Param_def, hd]
      field_simp
      ring
    have hfrac_nonneg : 0 ≤ (x - (primeSeq m : ℝ)) / δ := div_nonneg (by linarith) hδ_pos.le
    have hfrac_le_one : (x - (primeSeq m : ℝ)) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
    have hdiff_nonneg : 0 ≤ r2Param δ m - 1 / (gapSeq (m - 1) : ℝ) := by linarith
    rw [hval]
    refine ⟨by nlinarith, ?_⟩
    nlinarith
  · push Not at hxm
    have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
      (primeSeq_add_gapSeq_real hm).symm
    have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
    have hden_pos : 0 < (primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ) := by linarith
    have hval : hDelta δ m x =
        1 / (gapSeq m : ℝ) + (r2Param δ m - 1 / (gapSeq m : ℝ)) *
          (((primeSeq (m + 1) : ℝ) - x) /
            ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ))) := by
      have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
      have hden_ne : (primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ) ≠ 0 := hden_pos.ne'
      rw [hDelta_def, ite_eq_right (not_le.mpr hxm), r1Param_def]
      field_simp
      ring
    have hfrac_nonneg :
        0 ≤ ((primeSeq (m + 1) : ℝ) - x) /
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ)) :=
      div_nonneg (by linarith) hden_pos.le
    have hfrac_le_one :
        ((primeSeq (m + 1) : ℝ) - x) /
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ)) ≤ 1 :=
      (div_le_one hden_pos).mpr (by linarith)
    have hdiff_nonneg : 0 ≤ r2Param δ m - 1 / (gapSeq m : ℝ) := by linarith
    rw [hval]
    refine ⟨by nlinarith, ?_⟩
    nlinarith

/-- Exact unit interval integral `∫ k in p_m..p_{m+1}, hDelta δ m k = 1` for `1 ≤ m` and
`0 < δ < 1`. -/
theorem integral_hDelta {δ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    ∫ k in (primeSeq m : ℝ)..(primeSeq (m + 1) : ℝ), hDelta δ m k = 1 := by
  have hp' : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2_ge : (1 : ℝ) ≤ (gapSeq m : ℝ) := Nat.one_le_cast.mpr (gapSeq_pos m)
  have hcont := continuous_hDelta hm hδ_pos hδ_lt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (primeSeq m : ℝ) ((primeSeq m : ℝ) + δ))
    (hcont.intervalIntegrable (μ := volume) ((primeSeq m : ℝ) + δ) (primeSeq (m + 1) : ℝ))
  rw [← hsplit]
  have hL_eq : ∀ x ∈ uIcc (primeSeq m : ℝ) ((primeSeq m : ℝ) + δ),
      hDelta δ m x = hDeltaLeft δ m x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (primeSeq m : ℝ) ≤ (primeSeq m : ℝ) + δ)] at hx
    exact ite_eq_left hx.2
  have hR_eq : ∀ x ∈ uIcc ((primeSeq m : ℝ) + δ) (primeSeq (m + 1) : ℝ),
      hDelta δ m x = hDeltaRight δ m x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (primeSeq m : ℝ) + δ ≤ (primeSeq (m + 1) : ℝ))] at hx
    by_cases hxr : x = (primeSeq m : ℝ) + δ
    · rw [hxr, hDelta_def, ite_eq_left le_rfl]
      exact (hDeltaLeft_at_knot δ m hδ_pos.ne').trans (hDeltaRight_at_knot hm hδ_lt).symm
    · exact ite_eq_right (fun hle ↦ hxr (le_antisymm hle hx.1))
  rw [intervalIntegral.integral_congr hL_eq, intervalIntegral.integral_congr hR_eq]
  have hL_int : ∫ x in (primeSeq m : ℝ)..((primeSeq m : ℝ) + δ), hDeltaLeft δ m x =
      (1 / (gapSeq (m - 1) : ℝ) + r2Param δ m) / 2 * δ := by
    have heq : ∫ x in (primeSeq m : ℝ)..((primeSeq m : ℝ) + δ), hDeltaLeft δ m x =
        (hDeltaLeft δ m (primeSeq m : ℝ) + hDeltaLeft δ m ((primeSeq m : ℝ) + δ)) / 2 *
          (((primeSeq m : ℝ) + δ) - (primeSeq m : ℝ)) := by
      unfold hDeltaLeft
      exact integral_affine_endpoints
    rw [heq, hDeltaLeft_at_primeSeq δ m hδ_pos.ne', hDeltaLeft_at_knot δ m hδ_pos.ne',
      add_sub_cancel_left]
  have hR_int : ∫ x in ((primeSeq m : ℝ) + δ)..(primeSeq (m + 1) : ℝ), hDeltaRight δ m x =
      (r2Param δ m + 1 / (gapSeq m : ℝ)) / 2 * ((gapSeq m : ℝ) - δ) := by
    have heq : ∫ x in ((primeSeq m : ℝ) + δ)..(primeSeq (m + 1) : ℝ), hDeltaRight δ m x =
        (hDeltaRight δ m ((primeSeq m : ℝ) + δ) + hDeltaRight δ m (primeSeq (m + 1) : ℝ)) / 2 *
          ((primeSeq (m + 1) : ℝ) - ((primeSeq m : ℝ) + δ)) := by
      unfold hDeltaRight
      exact integral_affine_endpoints
    rw [heq, hDeltaRight_at_knot hm hδ_lt, hDeltaRight_at_primeSeq_succ hm hδ_lt, hp']
    ring
  rw [hL_int, hR_int, r2Param_eq_reduced δ hm]
  have hg1 : (gapSeq (m - 1) : ℝ) ≠ 0 := gapSeq_ne_zero_real (m - 1)
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  field_simp
  ring

/-! ### 4. Constant-Gap Kernel and Unified Derivative Kernel -/

/-- Constant derivative kernel `h_{\mathrm{null}}^{(m)}(x) = 1 / g_m` on `[p_m, p_{m+1}]`
when `1 / g_{m-1} = 1 / g_m`. -/
noncomputable def hNull (m : ℕ) (_x : ℝ) : ℝ :=
  1 / (gapSeq m : ℝ)

/-- Definitional equality for `hNull`. -/
lemma hNull_def (m : ℕ) (x : ℝ) : hNull m x = 1 / (gapSeq m : ℝ) :=
  rfl

/-- Global continuity of `hNull m`. -/
theorem continuous_hNull (m : ℕ) : Continuous (hNull m) := by
  unfold hNull
  fun_prop

/-- Exact unit interval integral `∫ k in p_m..p_{m+1}, hNull m k = 1` for `1 ≤ m`. -/
theorem integral_hNull {m : ℕ} (hm : 1 ≤ m) :
    ∫ k in (primeSeq m : ℝ)..(primeSeq (m + 1) : ℝ), hNull m k = 1 := by
  unfold hNull
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hp : (primeSeq (m + 1) : ℝ) = (primeSeq m : ℝ) + (gapSeq m : ℝ) :=
    (primeSeq_add_gapSeq_real hm).symm
  have hg2 : (gapSeq m : ℝ) ≠ 0 := gapSeq_ne_zero_real m
  rw [hp, add_sub_cancel_left]
  field_simp

/-- Unified piecewise-linear derivative kernel on `[p_m, p_{m+1}]` selecting `hEps`, `hDelta`,
or `hNull` according to the comparison between `1 / g_{m-1}` and `1 / g_m`. -/
noncomputable def gapKernel (eps delta : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
    hEps (eps m) m x
  else if 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) then
    hDelta (delta m) m x
  else
    hNull m x

/-- Definitional equality for `gapKernel`. -/
lemma gapKernel_def (eps delta : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    gapKernel eps delta m x =
      if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
        hEps (eps m) m x
      else if 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) then
        hDelta (delta m) m x
      else
        hNull m x :=
  rfl

/-- Global continuity of `gapKernel eps delta m` on `ℝ` for `1 ≤ m`. -/
theorem continuous_gapKernel {eps delta : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heps : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) → 0 < eps m ∧ eps m < 1)
    (hdelta : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) → 0 < delta m ∧ delta m < 1) :
    Continuous (gapKernel eps delta m) := by
  unfold gapKernel
  split_ifs with hgt hlt
  · exact continuous_hEps hm (heps hgt).1 (heps hgt).2
  · exact continuous_hDelta hm (hdelta hlt).1 (hdelta hlt).2
  · exact continuous_hNull m

/-- Left endpoint value `gapKernel eps delta m p_m = 1 / g_{m-1}`. -/
theorem gapKernel_left_endpoint {eps delta : ℕ → ℝ} {m : ℕ}
    (heps : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) → 0 < eps m)
    (hdelta : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) → 0 < delta m) :
    gapKernel eps delta m (primeSeq m : ℝ) = 1 / (gapSeq (m - 1) : ℝ) := by
  unfold gapKernel
  split_ifs with hgt hlt
  · exact hEps_left_endpoint (heps hgt)
  · exact hDelta_left_endpoint (hdelta hlt)
  · rw [hNull_def]
    linarith

/-- Right endpoint value `gapKernel eps delta m p_{m+1} = 1 / g_m` for `1 ≤ m`. -/
theorem gapKernel_right_endpoint {eps delta : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heps : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) → eps m < 1)
    (hdelta : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) → delta m < 1) :
    gapKernel eps delta m (primeSeq (m + 1) : ℝ) = 1 / (gapSeq m : ℝ) := by
  unfold gapKernel
  split_ifs with hgt hlt
  · exact hEps_right_endpoint hm (heps hgt)
  · exact hDelta_right_endpoint hm (hdelta hlt)
  · exact hNull_def m _

/-- Exact unit interval integral `∫ k in p_m..p_{m+1}, gapKernel eps delta m k = 1` for `1 ≤ m`. -/
theorem integral_gapKernel {eps delta : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heps : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) → 0 < eps m ∧ eps m < 1)
    (hdelta : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) → 0 < delta m ∧ delta m < 1) :
    ∫ k in (primeSeq m : ℝ)..(primeSeq (m + 1) : ℝ), gapKernel eps delta m k = 1 := by
  unfold gapKernel
  split_ifs with hgt hlt
  · exact integral_hEps hm (heps hgt).1 (heps hgt).2
  · exact integral_hDelta hm (hdelta hlt).1 (hdelta hlt).2
  · exact integral_hNull hm

/-- Min/max derivative sandwich bounds for `gapKernel eps delta m x` on `[p_m, p_{m+1}]`. -/
theorem gapKernel_sandwich {eps delta : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heps_pos : 0 < eps m)
    (heps_lt : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta_pos : 0 < delta m) (hdelta_lt : delta m < 1)
    {x : ℝ} (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    0 < min (eps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
          1 / (gapSeq m : ℝ)) (1 / (gapSeq (m - 1) : ℝ)) ∧
      min (eps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
            1 / (gapSeq m : ℝ)) (1 / (gapSeq (m - 1) : ℝ)) ≤
        gapKernel eps delta m x ∧
      gapKernel eps delta m x ≤
        max (delta m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
              1 / (gapSeq m : ℝ)) (1 / (gapSeq (m - 1) : ℝ)) := by
  have hg1_pos : (0 : ℝ) < 1 / (gapSeq (m - 1) : ℝ) := one_div_pos.mpr (gapSeq_pos_real (m - 1))
  have hg2_pos : (0 : ℝ) < (gapSeq m : ℝ) := gapSeq_pos_real m
  unfold gapKernel
  split_ifs with hgt hlt
  · obtain ⟨hq_pos, hq_le, hle_g1⟩ := hEps_bounds hm hgt heps_pos (heps_lt hgt) hx_lo hx_hi
    have hq_red : eps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
        1 / (gapSeq m : ℝ) = q2Param (eps m) m :=
      (q2Param_eq_reduced (eps m) m).symm
    rw [hq_red]
    have hq_lt_g1 : q2Param (eps m) m < 1 / (gapSeq (m - 1) : ℝ) :=
      lt_trans (q2Param_lt hgt heps_pos) hgt
    rw [min_eq_left hq_lt_g1.le]
    exact ⟨hq_pos, hq_le, le_trans hle_g1 (le_max_right _ _)⟩
  · obtain ⟨_, hg1_le, hle_r2⟩ := hDelta_bounds hm hlt hdelta_pos hdelta_lt hx_lo hx_hi
    have heps_term_pos :
        0 < eps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) :=
      div_pos (mul_pos heps_pos (sub_pos.mpr hlt)) hg2_pos
    have hmin_eq :
        min (eps m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
              1 / (gapSeq m : ℝ)) (1 / (gapSeq (m - 1) : ℝ)) =
          1 / (gapSeq (m - 1) : ℝ) :=
      min_eq_right (by linarith)
    have hr_red : delta m * (1 / (gapSeq m : ℝ) - 1 / (gapSeq (m - 1) : ℝ)) / (gapSeq m : ℝ) +
        1 / (gapSeq m : ℝ) = r2Param (delta m) m :=
      (r2Param_eq_reduced (delta m) hm).symm
    rw [hmin_eq, hr_red]
    have hg1_lt_r2 : 1 / (gapSeq (m - 1) : ℝ) < r2Param (delta m) m :=
      lt_trans hlt (r2Param_gt hm hlt hdelta_pos)
    rw [max_eq_left hg1_lt_r2.le]
    exact ⟨hg1_pos, hg1_le, hle_r2⟩
  · have heq : 1 / (gapSeq (m - 1) : ℝ) = 1 / (gapSeq m : ℝ) :=
      le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    rw [heq, sub_self, mul_zero, zero_div, zero_add, min_self, mul_zero, zero_div, zero_add,
      max_self, hNull_def]
    exact ⟨one_div_pos.mpr hg2_pos, le_rfl, le_rfl⟩

/-- Strict positivity of `gapKernel eps delta m x` on `[p_m, p_{m+1}]`. -/
theorem gapKernel_pos_on_Icc {eps delta : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heps : 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) → 0 < delta m ∧ delta m < 1)
    {x : ℝ} (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    0 < gapKernel eps delta m x := by
  unfold gapKernel
  split_ifs with hgt hlt
  · obtain ⟨hq_pos, hq_le, _⟩ :=
      hEps_bounds hm hgt (heps hgt).1 (heps hgt).2 hx_lo hx_hi
    exact lt_of_lt_of_le hq_pos hq_le
  · obtain ⟨hg1_pos, hg1_le, _⟩ :=
      hDelta_bounds hm hlt (hdelta hlt).1 (hdelta hlt).2 hx_lo hx_hi
    exact lt_of_lt_of_le hg1_pos hg1_le
  · rw [hNull_def]
    exact one_div_pos.mpr (gapSeq_pos_real m)

/-- Canonical admissible parameter sequence `ε^{(m)}` witnessing non-vacuity of the kernel
step-size hypotheses. -/
noncomputable def defaultEps (m : ℕ) : ℝ :=
  if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
    (1 / 2) * min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)))
  else
    1 / 2

/-- Canonical admissible parameter sequence `δ^{(m)} = 1 / 2`. -/
noncomputable def defaultDelta (_m : ℕ) : ℝ :=
  1 / 2

/-- `defaultEps` satisfies all positivity and smallness bounds for every `m`. -/
theorem defaultEps_spec (m : ℕ) :
    0 < defaultEps m ∧
      (1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
        defaultEps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ)))) := by
  unfold defaultEps
  split_ifs with hgt
  · have hdiff : 0 < 1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ) := sub_pos.mpr hgt
    have hmin_pos : 0 < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))) :=
      lt_min zero_lt_one (one_div_pos.mpr hdiff)
    refine ⟨by linarith, fun _ ↦ by linarith⟩
  · exact ⟨by norm_num, fun h ↦ absurd h hgt⟩

/-- `defaultDelta` lies strictly in `(0, 1)` for every `m`. -/
theorem defaultDelta_spec (m : ℕ) : 0 < defaultDelta m ∧ defaultDelta m < 1 := by
  unfold defaultDelta
  norm_num

/-! ### 5. Smooth Prime-Counting Interpolation Function -/

/-- Smooth piecewise-defined interpolation `f(x)` of the prime-counting function `π(x)`:
- `(1 / 8) * x + 13 / 32` for `x < 0`,
- `(1 / 96) * (4 * x ^ 2 + 12 * x + 39)` for `0 ≤ x ≤ 3 / 2`,
- `(1 / 4) * (3 * x ^ 2 - 8 * x + 8)` for `3 / 2 < x ≤ 2`,
- `x - 1` for `2 < x ≤ 3`,
- `m + ∫ k in p_m..x, gapKernel eps delta m k` for `3 ≤ x` with `m = (Nat.floor x).primeCounting`.
-/
noncomputable def primeCountingInterp (eps delta : ℕ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then
    (1 / 8) * x + 13 / 32
  else if x ≤ 3 / 2 then
    (1 / 96) * (4 * x ^ 2 + 12 * x + 39)
  else if x ≤ 2 then
    (1 / 4) * (3 * x ^ 2 - 8 * x + 8)
  else if x < 3 then
    x - 1
  else
    let m := (Nat.floor x).primeCounting
    (m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k

/-- Definitional equality for `primeCountingInterp`. -/
lemma primeCountingInterp_def (eps delta : ℕ → ℝ) (x : ℝ) :
    primeCountingInterp eps delta x =
      if x < 0 then
        (1 / 8) * x + 13 / 32
      else if x ≤ 3 / 2 then
        (1 / 96) * (4 * x ^ 2 + 12 * x + 39)
      else if x ≤ 2 then
        (1 / 4) * (3 * x ^ 2 - 8 * x + 8)
      else if x < 3 then
        x - 1
      else
        let m := (Nat.floor x).primeCounting
        (m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k :=
  rfl

private noncomputable def branch0 (x : ℝ) : ℝ := (1 / 8) * x + 13 / 32
private noncomputable def branch1 (x : ℝ) : ℝ := (1 / 96) * (4 * x ^ 2 + 12 * x + 39)
private noncomputable def branch2 (x : ℝ) : ℝ := (1 / 4) * (3 * x ^ 2 - 8 * x + 8)
private noncomputable def branch3 (x : ℝ) : ℝ := x - 1
private noncomputable def branchPrime (eps delta : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k

/-- Evaluation of `primeCountingInterp` on `(-∞, 0]`. -/
theorem primeCountingInterp_of_le_zero (eps delta : ℕ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    primeCountingInterp eps delta x = (1 / 8) * x + 13 / 32 := by
  by_cases hx0 : x < 0
  · rw [primeCountingInterp_def, ite_eq_left hx0]
  · have hxeq : x = 0 := le_antisymm hx (not_lt.mp hx0)
    rw [hxeq, primeCountingInterp_def, ite_eq_right (lt_irrefl 0), ite_eq_left (by norm_num)]
    norm_num

/-- Evaluation of `primeCountingInterp` on `[0, 3 / 2]`. -/
theorem primeCountingInterp_of_mem_Icc_zero (eps delta : ℕ → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) :
    primeCountingInterp eps delta x = (1 / 96) * (4 * x ^ 2 + 12 * x + 39) := by
  rw [primeCountingInterp_def, ite_eq_right (not_lt.mpr hx0), ite_eq_left hx1]

/-- Evaluation of `primeCountingInterp` on `[3 / 2, 2]`. -/
theorem primeCountingInterp_of_mem_Icc_three_halves (eps delta : ℕ → ℝ) {x : ℝ}
    (hx0 : 3 / 2 ≤ x) (hx1 : x ≤ 2) :
    primeCountingInterp eps delta x = (1 / 4) * (3 * x ^ 2 - 8 * x + 8) := by
  by_cases hxeq : x = 3 / 2
  · rw [hxeq, primeCountingInterp_def, ite_eq_right (by norm_num), ite_eq_left le_rfl]
    norm_num
  · have hgt : 3 / 2 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq)
    rw [primeCountingInterp_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hgt),
      ite_eq_left hx1]

/-- Evaluation of `primeCountingInterp` on `[2, 3]`. -/
theorem primeCountingInterp_of_mem_Icc_two (eps delta : ℕ → ℝ) {x : ℝ}
    (hx0 : 2 ≤ x) (hx1 : x ≤ 3) :
    primeCountingInterp eps delta x = x - 1 := by
  by_cases hxeq2 : x = 2
  · rw [hxeq2, primeCountingInterp_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left le_rfl]
    norm_num
  · by_cases hxeq3 : x = 3
    · have h3pc : (Nat.floor (3 : ℝ)).primeCounting = 2 := by
        have hfl : Nat.floor (3 : ℝ) = 3 := by norm_num
        rw [hfl]
        exact Nat.primeCounting_eq_of_mem_Ico (by omega) (by norm_num) (by norm_num)
      have h3c : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [hxeq3, primeCountingInterp_def, ite_eq_right (by norm_num), ite_eq_right (by norm_num),
        ite_eq_right (by norm_num), ite_eq_right (lt_irrefl 3)]
      dsimp only
      rw [h3pc, primeSeq_two, h3c, intervalIntegral.integral_same, add_zero]
      norm_num
    · have hgt2 : 2 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq2)
      have hlt3 : x < 3 := lt_of_le_of_ne hx1 hxeq3
      rw [primeCountingInterp_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (not_le.mpr hgt2), ite_eq_left hlt3]

/-- Evaluation of `primeCountingInterp` for `3 ≤ x`. -/
theorem primeCountingInterp_of_three_le (eps delta : ℕ → ℝ) {x : ℝ} (hx : 3 ≤ x) :
    primeCountingInterp eps delta x =
      let m := (Nat.floor x).primeCounting
      (m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k := by
  rw [primeCountingInterp_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

/-- On `[p_m, p_{m+1}]` for `m ≥ 2`, `primeCountingInterp eps delta x` agrees with the
`m`-th integral branch `m + ∫ k in p_m..x, gapKernel eps delta m k`, including at `p_{m+1}`. -/
theorem primeCountingInterp_eq_on_prime_Icc {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < 1)
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    {m : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (hx_lo : (primeSeq m : ℝ) ≤ x) (hx_hi : x ≤ (primeSeq (m + 1) : ℝ)) :
    primeCountingInterp eps delta x =
      (m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k := by
  have hp2 : (3 : ℝ) ≤ (primeSeq m : ℝ) := by
    have h3 : primeSeq 2 ≤ primeSeq m := by
      rw [primeSeq_def, primeSeq_def]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    exact_mod_cast (by simpa using h3 : 3 ≤ primeSeq m)
  have hx3 : 3 ≤ x := le_trans hp2 hx_lo
  rw [primeCountingInterp_of_three_le eps delta hx3]
  dsimp only
  by_cases htop : x < (primeSeq (m + 1) : ℝ)
  · rw [primeCounting_floor_eq_of_mem_Ico hm hx_lo htop]
  · have hxeq : x = (primeSeq (m + 1) : ℝ) := le_antisymm hx_hi (not_lt.mp htop)
    have hpc : (Nat.floor (primeSeq (m + 1) : ℝ)).primeCounting = m + 1 := by
      rw [Nat.floor_natCast]
      refine Nat.primeCounting_eq_of_mem_Ico (by omega) ?_ ?_
      · simp [primeSeq_def]
      · simpa [primeSeq_def] using Nat.nth_prime_lt_nth_prime_succ m
    rw [hxeq, hpc, intervalIntegral.integral_same, add_zero,
      integral_gapKernel (by omega) (heps m hm) (hdelta m hm), Nat.cast_add, Nat.cast_one]

private lemma hasDerivAt_branch0 (x : ℝ) : HasDerivAt branch0 (1 / 8) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 8) * t + 13 / 32) ((1 / 8) * 1) x :=
    ((hasDerivAt_id' x).const_mul (1 / 8)).add_const (13 / 32)
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_branch1 (x : ℝ) :
    HasDerivAt branch1 ((1 / 96) * (8 * x + 12)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 96) * (4 * t ^ 2 + 12 * t + 39))
      ((1 / 96) * (4 * (↑(2 : ℕ) * x ^ (2 - 1)) + 12 * 1)) x :=
    ((((hasDerivAt_pow 2 x).const_mul 4).add ((hasDerivAt_id' x).const_mul 12)).add_const
      39).const_mul (1 / 96)
  exact h1.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_branch2 (x : ℝ) :
    HasDerivAt branch2 ((1 / 4) * (6 * x - 8)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 4) * (3 * t ^ 2 - 8 * t + 8))
      ((1 / 4) * (3 * (↑(2 : ℕ) * x ^ (2 - 1)) - 8 * 1)) x :=
    ((((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_id' x).const_mul 8)).add_const
      8).const_mul (1 / 4)
  exact h1.congr_deriv (by norm_num; ring)

private lemma hasDerivAt_branch3 (x : ℝ) : HasDerivAt branch3 1 x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  exact h1

private lemma hasDerivAt_branchPrime {eps delta : ℕ → ℝ} {m : ℕ}
    (hcont : Continuous (gapKernel eps delta m)) (x : ℝ) :
    HasDerivAt (branchPrime eps delta m) (gapKernel eps delta m x) x := by
  unfold branchPrime
  have hint : IntervalIntegrable (gapKernel eps delta m) volume (primeSeq m : ℝ) x :=
    hcont.intervalIntegrable _ _
  have hmeas : StronglyMeasurableAtFilter (gapKernel eps delta m) (𝓝 x) :=
    hcont.stronglyMeasurableAtFilter _ _
  have hi := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont.continuousAt
  simpa using hi.const_add (m : ℝ)

private lemma hasDerivAt_glue {f gL gR : ℝ → ℝ} {f' c a b : ℝ}
    (hac : a < c) (hcb : c < b)
    (hL : ∀ x ∈ Icc a c, f x = gL x) (hR : ∀ x ∈ Icc c b, f x = gR x)
    (hdL : HasDerivAt gL f' c) (hdR : HasDerivAt gR f' c) :
    HasDerivAt f f' c := by
  have heqL : f =ᶠ[𝓝[Iic c] c] gL := by
    filter_upwards [Icc_mem_nhdsLE hac] with x hx
    exact hL x hx
  have heqR : f =ᶠ[𝓝[Ici c] c] gR := by
    filter_upwards [Icc_mem_nhdsGE hcb] with x hx
    exact hR x hx
  have hwL : HasDerivWithinAt f f' (Iic c) c :=
    hdL.hasDerivWithinAt.congr_of_eventuallyEq heqL (hL c ⟨hac.le, le_rfl⟩)
  have hwR : HasDerivWithinAt f f' (Ici c) c :=
    hdR.hasDerivWithinAt.congr_of_eventuallyEq heqR (hR c ⟨le_rfl, hcb.le⟩)
  have hu := hwL.union hwR
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu

/-- For every `x ≥ 3`, `primeCountingInterp eps delta` has derivative `gapKernel eps delta m x`
at `x`, where `m = (Nat.floor x).primeCounting`. -/
theorem hasDerivAt_primeCountingInterp_of_three_le {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < 1)
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt (primeCountingInterp eps delta)
      (gapKernel eps delta (Nat.floor x).primeCounting x) x := by
  obtain ⟨hm2, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hx
  set m := (Nat.floor x).primeCounting
  have hcont_m : Continuous (gapKernel eps delta m) :=
    continuous_gapKernel (by omega) (heps m hm2) (hdelta m hm2)
  by_cases hx_eq : x = (primeSeq m : ℝ)
  · by_cases hm_eq : m = 2
    · have hval : gapKernel eps delta m x = 1 := by
        rw [hx_eq, hm_eq, gapKernel_left_endpoint
          (fun h ↦ (heps 2 le_rfl h).1) (fun h ↦ (hdelta 2 le_rfl h).1)]
        norm_num
      have hx3 : x = 3 := by rw [hx_eq, hm_eq, primeSeq_two]; norm_num
      rw [hval, hx3]
      refine hasDerivAt_glue (by norm_num : (2 : ℝ) < 3)
        (by simpa using primeSeq_lt_primeSeq_succ_real (by omega : 1 ≤ 2))
        (fun y hy ↦ primeCountingInterp_of_mem_Icc_two eps delta hy.1 hy.2)
        (fun y hy ↦ primeCountingInterp_eq_on_prime_Icc heps hdelta le_rfl
          (by simpa using hy.1) (by simpa using hy.2))
        (hasDerivAt_branch3 3)
        ?_
      have hd2 := hasDerivAt_branchPrime (eps := eps) (delta := delta) (m := 2)
        (continuous_gapKernel (by omega) (heps 2 le_rfl) (hdelta 2 le_rfl)) 3
      have hgk2 : gapKernel eps delta 2 3 = 1 := by
        have h3 : (3 : ℝ) = (primeSeq 2 : ℝ) := by simp
        rw [h3, gapKernel_left_endpoint
          (fun h ↦ (heps 2 le_rfl h).1) (fun h ↦ (hdelta 2 le_rfl h).1)]
        norm_num
      rwa [hgk2] at hd2
    · have hm3 : 3 ≤ m := by omega
      set k := m - 1
      have hk2 : 2 ≤ k := by omega
      have hkm : k + 1 = m := Nat.sub_add_cancel (by omega)
      have hval : gapKernel eps delta m x = 1 / (gapSeq k : ℝ) := by
        rw [hx_eq, gapKernel_left_endpoint
          (fun h ↦ (heps m hm2 h).1) (fun h ↦ (hdelta m hm2 h).1)]
      rw [hval, hx_eq, ← hkm]
      refine hasDerivAt_glue (primeSeq_lt_primeSeq_succ_real (by omega : 1 ≤ k))
        (primeSeq_lt_primeSeq_succ_real (by omega : 1 ≤ k + 1))
        (fun y hy ↦ primeCountingInterp_eq_on_prime_Icc heps hdelta hk2 hy.1 hy.2)
        (fun y hy ↦ primeCountingInterp_eq_on_prime_Icc heps hdelta (by omega) hy.1 hy.2)
        ?_ ?_
      · have hdk := hasDerivAt_branchPrime (eps := eps) (delta := delta) (m := k)
          (continuous_gapKernel (by omega) (heps k hk2) (hdelta k hk2))
          (primeSeq (k + 1) : ℝ)
        rwa [gapKernel_right_endpoint (by omega)
          (fun h ↦ (heps k hk2 h).2) (fun h ↦ (hdelta k hk2 h).2)] at hdk
      · have hdk1 := hasDerivAt_branchPrime (eps := eps) (delta := delta) (m := k + 1)
          (continuous_gapKernel (by omega) (heps (k + 1) (by omega)) (hdelta (k + 1) (by omega)))
          (primeSeq (k + 1) : ℝ)
        have hgk1 : gapKernel eps delta (k + 1) (primeSeq (k + 1) : ℝ) = 1 / (gapSeq k : ℝ) := by
          rw [gapKernel_left_endpoint
            (fun h ↦ (heps (k + 1) (by omega) h).1) (fun h ↦ (hdelta (k + 1) (by omega) h).1),
            Nat.add_sub_cancel]
        rwa [hgk1] at hdk1
  · have hgt : (primeSeq m : ℝ) < x := lt_of_le_of_ne hlo (Ne.symm hx_eq)
    have hd := hasDerivAt_branchPrime hcont_m x
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt hhi] with y hy
    exact primeCountingInterp_eq_on_prime_Icc heps hdelta hm2 hy.1.le hy.2.le

/-- Derivative formula `deriv (primeCountingInterp eps delta) x = gapKernel eps delta m x`
for `3 ≤ x` and `m = (Nat.floor x).primeCounting`. -/
theorem deriv_primeCountingInterp_of_three_le {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < 1)
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    {x : ℝ} (hx : 3 ≤ x) :
    deriv (primeCountingInterp eps delta) x =
      gapKernel eps delta (Nat.floor x).primeCounting x :=
  (hasDerivAt_primeCountingInterp_of_three_le heps hdelta hx).deriv

private lemma exists_hasDerivAt_pos_primeCountingInterp {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    (x : ℝ) :
    ∃ f' : ℝ, HasDerivAt (primeCountingInterp eps delta) f' x ∧ 0 < f' := by
  have heps1 : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < 1 := fun m hm hgt ↦
    ⟨(heps m hm hgt).1, lt_of_lt_of_le (heps m hm hgt).2 (min_le_left _ _)⟩
  by_cases hlt0 : x < 0
  · refine ⟨1 / 8, ?_, by norm_num⟩
    refine (hasDerivAt_branch0 x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt0] with y hy
    exact primeCountingInterp_of_le_zero eps delta hy.le
  · push Not at hlt0
    by_cases heq0 : x = 0
    · rw [heq0]
      exact ⟨1 / 8, hasDerivAt_glue (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 3 / 2)
        (fun y hy ↦ primeCountingInterp_of_le_zero eps delta hy.2)
        (fun y hy ↦ primeCountingInterp_of_mem_Icc_zero eps delta hy.1 hy.2)
        (hasDerivAt_branch0 0) ((hasDerivAt_branch1 0).congr_deriv (by norm_num)), by norm_num⟩
    · have hgt0 : 0 < x := lt_of_le_of_ne hlt0 (Ne.symm heq0)
      by_cases hlt1 : x < 3 / 2
      · refine ⟨(1 / 96) * (8 * x + 12), ?_, by linarith⟩
        refine (hasDerivAt_branch1 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with y hy
        exact primeCountingInterp_of_mem_Icc_zero eps delta hy.1.le hy.2.le
      · push Not at hlt1
        by_cases heq1 : x = 3 / 2
        · rw [heq1]
          exact ⟨1 / 4, hasDerivAt_glue (by norm_num : (0 : ℝ) < 3 / 2)
            (by norm_num : (3 / 2 : ℝ) < 2)
            (fun y hy ↦ primeCountingInterp_of_mem_Icc_zero eps delta hy.1 hy.2)
            (fun y hy ↦ primeCountingInterp_of_mem_Icc_three_halves eps delta hy.1 hy.2)
            ((hasDerivAt_branch1 (3 / 2)).congr_deriv (by norm_num))
            ((hasDerivAt_branch2 (3 / 2)).congr_deriv (by norm_num)), by norm_num⟩
        · have hgt1 : 3 / 2 < x := lt_of_le_of_ne hlt1 (Ne.symm heq1)
          by_cases hlt2 : x < 2
          · refine ⟨(1 / 4) * (6 * x - 8), ?_, by linarith⟩
            refine (hasDerivAt_branch2 x).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds hgt1 hlt2] with y hy
            exact primeCountingInterp_of_mem_Icc_three_halves eps delta hy.1.le hy.2.le
          · push Not at hlt2
            by_cases heq2 : x = 2
            · rw [heq2]
              exact ⟨1, hasDerivAt_glue (by norm_num : (3 / 2 : ℝ) < 2)
                (by norm_num : (2 : ℝ) < 3)
                (fun y hy ↦ primeCountingInterp_of_mem_Icc_three_halves eps delta hy.1 hy.2)
                (fun y hy ↦ primeCountingInterp_of_mem_Icc_two eps delta hy.1 hy.2)
                ((hasDerivAt_branch2 2).congr_deriv (by norm_num))
                (hasDerivAt_branch3 2), by norm_num⟩
            · have hgt2 : 2 < x := lt_of_le_of_ne hlt2 (Ne.symm heq2)
              by_cases hlt3 : x < 3
              · refine ⟨1, ?_, by norm_num⟩
                refine (hasDerivAt_branch3 x).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds hgt2 hlt3] with y hy
                exact primeCountingInterp_of_mem_Icc_two eps delta hy.1.le hy.2.le
              · push Not at hlt3
                obtain ⟨hm2, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hlt3
                refine ⟨gapKernel eps delta (Nat.floor x).primeCounting x,
                  hasDerivAt_primeCountingInterp_of_three_le heps1 hdelta hlt3,
                  gapKernel_pos_on_Icc (by omega)
                    (heps (Nat.floor x).primeCounting hm2)
                    (hdelta (Nat.floor x).primeCounting hm2) hlo hhi.le⟩

/-- Global differentiability of `primeCountingInterp eps delta` on `ℝ`. -/
theorem differentiable_primeCountingInterp {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1) :
    Differentiable ℝ (primeCountingInterp eps delta) := fun x ↦
  let ⟨_, hd, _⟩ := exists_hasDerivAt_pos_primeCountingInterp heps hdelta x
  hd.differentiableAt

/-- Strict monotonicity of `primeCountingInterp eps delta` on `ℝ`. -/
theorem strictMono_primeCountingInterp {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1) :
    StrictMono (primeCountingInterp eps delta) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  obtain ⟨f', hd, hf'⟩ := exists_hasDerivAt_pos_primeCountingInterp heps hdelta x
  rwa [hd.deriv]

/-- Strict positivity `0 < primeCountingInterp eps delta x` for all `x ≥ 0`. -/
theorem primeCountingInterp_pos_of_nonneg {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    0 < primeCountingInterp eps delta x := by
  have h0 : primeCountingInterp eps delta 0 = 13 / 32 := by
    rw [primeCountingInterp_of_le_zero eps delta le_rfl]
    norm_num
  have hle := (strictMono_primeCountingInterp heps hdelta).monotone hx
  linarith

/-- Floor projection identity
`Nat.floor (primeCountingInterp eps delta x) = (Nat.floor x).primeCounting` for all `x ≥ 0`. -/
theorem floor_primeCountingInterp_eq_primeCounting {eps delta : ℕ → ℝ}
    (heps : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) →
      0 < eps m ∧ eps m < min 1 (1 / (1 / (gapSeq (m - 1) : ℝ) - 1 / (gapSeq m : ℝ))))
    (hdelta : ∀ m : ℕ, 2 ≤ m → 1 / (gapSeq (m - 1) : ℝ) < 1 / (gapSeq m : ℝ) →
      0 < delta m ∧ delta m < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    Nat.floor (primeCountingInterp eps delta x) = (Nat.floor x).primeCounting := by
  have hmono := strictMono_primeCountingInterp heps hdelta
  have hf_nonneg : 0 ≤ primeCountingInterp eps delta x :=
    (primeCountingInterp_pos_of_nonneg heps hdelta hx).le
  by_cases hx2 : x < 2
  · have hfl_lt2 : Nat.floor x < 2 := (Nat.floor_lt hx).mpr hx2
    have hpc0 : (Nat.floor x).primeCounting = 0 :=
      Nat.primeCounting_eq_zero_iff.mpr (by omega)
    rw [hpc0]
    have hf2 : primeCountingInterp eps delta 2 = 1 := by
      rw [primeCountingInterp_of_mem_Icc_two eps delta le_rfl (by norm_num)]
      norm_num
    have hf_lt1 : primeCountingInterp eps delta x < (1 : ℕ) := by
      rw [Nat.cast_one, ← hf2]
      exact hmono hx2
    have hfl_lt1 : Nat.floor (primeCountingInterp eps delta x) < 1 :=
      (Nat.floor_lt hf_nonneg).mpr hf_lt1
    omega
  · push Not at hx2
    by_cases hx3 : x < 3
    · have hfl_eq2 : Nat.floor x = 2 := by
        have h1 : 2 ≤ Nat.floor x := Nat.le_floor hx2
        have h2 : Nat.floor x < 3 := (Nat.floor_lt hx).mpr hx3
        omega
      rw [hfl_eq2]
      have hpc2 : (2 : ℕ).primeCounting = 1 :=
        Nat.primeCounting_eq_of_mem_Ico (by omega) (by norm_num) (by norm_num)
      rw [hpc2, primeCountingInterp_of_mem_Icc_two eps delta hx2 hx3.le]
      have h1 : 1 ≤ Nat.floor (x - 1) := Nat.le_floor (by norm_num; linarith)
      have h2 : Nat.floor (x - 1) < 2 :=
        (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
      omega
    · push Not at hx3
      obtain ⟨hm2, hlo, hhi⟩ := mem_Ico_primeSeq_of_three_le hx3
      have heps1 : ∀ k : ℕ, 2 ≤ k → 1 / (gapSeq k : ℝ) < 1 / (gapSeq (k - 1) : ℝ) →
          0 < eps k ∧ eps k < 1 := fun k hk hgt ↦
        ⟨(heps k hk hgt).1, lt_of_lt_of_le (heps k hk hgt).2 (min_le_left _ _)⟩
      rw [primeCountingInterp_of_three_le eps delta hx3]
      dsimp only
      generalize (Nat.floor x).primeCounting = m at hm2 hlo hhi ⊢
      have hcont_m : Continuous (gapKernel eps delta m) :=
        continuous_gapKernel (by omega) (heps1 m hm2) (hdelta m hm2)
      have hint_nonneg : 0 ≤ ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k := by
        refine intervalIntegral.integral_nonneg hlo fun k hk ↦ ?_
        exact (gapKernel_pos_on_Icc (by omega) (heps m hm2) (hdelta m hm2)
          hk.1 (le_trans hk.2 hhi.le)).le
      have hint_lt_one : ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k < 1 := by
        have htot : ∫ k in (primeSeq m : ℝ)..(primeSeq (m + 1) : ℝ), gapKernel eps delta m k = 1 :=
          integral_gapKernel (by omega) (heps1 m hm2) (hdelta m hm2)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hcont_m.intervalIntegrable (μ := volume) (primeSeq m : ℝ) x)
          (hcont_m.intervalIntegrable (μ := volume) x (primeSeq (m + 1) : ℝ))
        have hrem_pos : 0 < ∫ k in x..(primeSeq (m + 1) : ℝ), gapKernel eps delta m k := by
          set c := if 1 / (gapSeq m : ℝ) < 1 / (gapSeq (m - 1) : ℝ) then
            q2Param (eps m) m else 1 / (gapSeq (m - 1) : ℝ)
          have hc_pos : 0 < c := by
            dsimp only [c]
            split_ifs with hgt
            · exact q2Param_pos hgt
                (lt_of_lt_of_le (heps m hm2 hgt).2 (min_le_right _ _))
            · exact one_div_pos.mpr (gapSeq_pos_real (m - 1))
          have hconst_pos : 0 < ∫ _ in x..(primeSeq (m + 1) : ℝ), c := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            exact mul_pos (sub_pos.mpr hhi) hc_pos
          have hmono_int : (∫ _ in x..(primeSeq (m + 1) : ℝ), c) ≤
              ∫ k in x..(primeSeq (m + 1) : ℝ), gapKernel eps delta m k := by
            refine intervalIntegral.integral_mono_on hhi.le
              (continuous_const.intervalIntegrable (μ := volume) _ _)
              (hcont_m.intervalIntegrable (μ := volume) _ _) ?_
            intro k hk
            dsimp only [c]
            unfold gapKernel
            split_ifs with hgt hlt
            · exact (hEps_bounds (by omega) hgt (heps m hm2 hgt).1 (heps m hm2 hgt).2
                (le_trans hlo hk.1) hk.2).2.1
            · exact (hDelta_bounds (by omega) hlt (hdelta m hm2 hlt).1 (hdelta m hm2 hlt).2
                (le_trans hlo hk.1) hk.2).2.1
            · rw [hNull_def]
              linarith [not_lt.mp hgt, not_lt.mp hlt]
          exact lt_of_lt_of_le hconst_pos hmono_int
        linarith
      have hge_m : m ≤ Nat.floor ((m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k) :=
        Nat.le_floor (by linarith)
      have hlt_m1 : Nat.floor ((m : ℝ) + ∫ k in (primeSeq m : ℝ)..x, gapKernel eps delta m k) <
          m + 1 := by
        refine (Nat.floor_lt (by positivity)).mpr ?_
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      omega

end Papers.arxiv_2309_13520
