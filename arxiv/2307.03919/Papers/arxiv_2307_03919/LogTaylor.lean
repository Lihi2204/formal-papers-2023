module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_03919.QInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Exact FTC Taylor Bounds and Certified 80-Digit Core Logarithm Enclosures

Kernel-verifiable rational Taylor bounds for `Real.log` via the Mean Value Theorem and certified
$80$-digit rational enclosures (`hi - lo = 10^{-80}`) for $\log 2$, $\log 3$, $\log 5$, and
$\log 31$.

## Main declarations

- `logOneAddLower`, `logOneAddLower_def`, `logOneAddUpper`, `logOneAddUpper_def`,
  `atanhSeriesLower`, `atanhSeriesLower_def`, `atanhSeriesUpper`, `atanhSeriesUpper_def`,
  `logOneAddHorner`, `logOneAddHorner_def`
- `logOneAddLower_le_log`, `log_le_logOneAddUpper`, `neg_logOneAddUpper_le_log`,
  `log_le_neg_logOneAddLower`, `atanhLower_le_log_div`, `log_div_le_atanhUpper`
- `log2_lo`, `log2_hi`, `log2_lo_lt`, `lt_log2_hi`, `log3_lo`, `log3_hi`, `log3_lo_lt`,
  `lt_log3_hi`, `log5_lo`, `log5_hi`, `log5_lo_lt`, `lt_log5_hi`, `log31_lo`, `log31_hi`,
  `log31_lo_lt`, `lt_log31_hi`, `log_two_eq`, `log_three_eq`, `log_five_eq`

## Source correspondence

Supports the numerical logarithm enclosures and Taylor remainder bounds in `arXiv:2307.03919`
(`Sections 2 and 3`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_03919

open Finset

private lemma qpToRat_intCast (z : ℤ) : qpToRat (z, 1) = (z : ℚ) := by
  rw [qpToRat_def, Rat.mkRat_eq_div]; simp

/-! ### 1. Exact FTC Taylor Bounds for `Real.log` -/

/-- Alternating Taylor lower approximant $\sum_{j=0}^{2N-1} \frac{(-1)^j x^{j+1}}{j+1}$ for
$\log(1 + x)$. -/
abbrev logOneAddLower (N : ℕ) (x : ℚ) : ℚ :=
  qpToRat (logOneAddHornerQP (qpOfRat x) (2 * N) (0, 1))

/-- Definitional formula for `logOneAddLower`. -/
theorem logOneAddLower_def (N : ℕ) (x : ℚ) :
    logOneAddLower N x =
      ∑ j ∈ Finset.range (2 * N), (-1 : ℚ) ^ j * x ^ (j + 1) / (j + 1 : ℚ) := by
  dsimp only [logOneAddLower]
  rw [qpToRat_logOneAddHornerQP _ (qpOfRat_den_ne_zero x) (2 * N) (0, 1) one_ne_zero,
    qpToRat_qpOfRat, qpToRat_intCast]
  simp

/-- Alternating Taylor upper approximant $\sum_{j=0}^{2N} \frac{(-1)^j x^{j+1}}{j+1}$ for
$\log(1 + x)$. -/
abbrev logOneAddUpper (N : ℕ) (x : ℚ) : ℚ :=
  qpToRat (logOneAddHornerQP (qpOfRat x) (2 * N + 1) (0, 1))

/-- Definitional formula for `logOneAddUpper`. -/
theorem logOneAddUpper_def (N : ℕ) (x : ℚ) :
    logOneAddUpper N x =
      ∑ j ∈ Finset.range (2 * N + 1), (-1 : ℚ) ^ j * x ^ (j + 1) / (j + 1 : ℚ) := by
  dsimp only [logOneAddUpper]
  rw [qpToRat_logOneAddHornerQP _ (qpOfRat_den_ne_zero x) (2 * N + 1) (0, 1) one_ne_zero,
    qpToRat_qpOfRat, qpToRat_intCast]
  simp

/-- Horner evaluator for the alternating Taylor series of $\log(1 + x)$. -/
abbrev logOneAddHorner (x : ℚ) (M : ℕ) (acc : ℚ) : ℚ :=
  qpToRat (logOneAddHornerQP (qpOfRat x) M (qpOfRat acc))

/-- Definitional formula for `logOneAddHorner`. -/
theorem logOneAddHorner_def (x : ℚ) (M : ℕ) (acc : ℚ) :
    logOneAddHorner x M acc = match M with
      | 0 => x * acc
      | j + 1 =>
        let term := (if j % 2 = 0 then (1 : ℚ) else -1) / ((j + 1 : ℕ) : ℚ)
        logOneAddHorner x j (term + x * acc) := by
  cases M with
  | zero =>
    dsimp only [logOneAddHorner]
    rw [logOneAddHornerQP_def, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat]
  | succ j =>
    dsimp only [logOneAddHorner]
    rw [logOneAddHornerQP_def]
    dsimp only
    set termQP : QPair := (if j % 2 = 0 then 1 else -1, j + 1)
    have hterm_den : termQP.2 ≠ 0 := Nat.succ_ne_zero j
    have ha1 : (qpAdd termQP (qpMul (qpOfRat x) (qpOfRat acc))).2 ≠ 0 :=
      qpAdd_den_ne_zero hterm_den
        (qpMul_den_ne_zero (qpOfRat_den_ne_zero x) (qpOfRat_den_ne_zero acc))
    rw [qpToRat_logOneAddHornerQP _ (qpOfRat_den_ne_zero x) j _ ha1,
      qpToRat_logOneAddHornerQP _ (qpOfRat_den_ne_zero x) j _ (qpOfRat_den_ne_zero _),
      qpToRat_qpOfRat, qpToRat_qpAdd hterm_den (qpMul_den_ne_zero (qpOfRat_den_ne_zero x)
        (qpOfRat_den_ne_zero acc)), qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat]
    congr 2
    rw [qpToRat_def]
    dsimp only [termQP]
    rw [Rat.mkRat_eq_div]
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩ <;> simp [qpToRat_qpOfRat]

/-- Odd-degree series lower approximant
$2 \sum_{j=0}^{N-1} \frac{u^{2j+1}}{2j+1}$ for $\log\bigl(\frac{1 + u}{1 - u}\bigr)$. -/
abbrev atanhSeriesLower (N : ℕ) (u : ℚ) : ℚ :=
  qpToRat (qpMul (2, 1) (atanhSumQP (qpOfRat u) N (0, 1)))

/-- Definitional formula for `atanhSeriesLower`. -/
theorem atanhSeriesLower_def (N : ℕ) (u : ℚ) :
    atanhSeriesLower N u =
      2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℚ) := by
  dsimp only [atanhSeriesLower]
  rw [qpToRat_qpMul, qpToRat_atanhSumQP _ (qpOfRat_den_ne_zero u) N (0, 1) one_ne_zero,
    qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
  simp

private lemma atanhSumQP_den_ne_zero (u : QPair) (hu : u.2 ≠ 0) (N : ℕ) (acc : QPair)
    (hacc : acc.2 ≠ 0) : (atanhSumQP u N acc).2 ≠ 0 := by
  induction N generalizing acc with
  | zero => exact hacc
  | succ j ih =>
    rw [atanhSumQP_def]
    exact ih _ (qpAdd_den_ne_zero hacc (Nat.mul_ne_zero (pow_ne_zero _ hu) (Nat.succ_ne_zero _)))

/-- Odd-degree series upper approximant
$2 \sum_{j=0}^{N-1} \frac{u^{2j+1}}{2j+1} + \frac{2 u^{2N+1}}{(2N+1)(1 - u^2)}$ for
$\log\bigl(\frac{1 + u}{1 - u}\bigr)$. -/
abbrev atanhSeriesUpper (N : ℕ) (u : ℚ) : ℚ :=
  let uQP := qpOfRat u
  let sQP := qpMul (2, 1) (atanhSumQP uQP N (0, 1))
  let remQP := qpDiv (qpMul (2, 1) (qpPow uQP (2 * N + 1)))
    (qpMul (2 * N + 1, 1) (qpSub (1, 1) (qpPow uQP 2)))
  qpToRat (qpAdd sQP remQP)

/-- Definitional formula for `atanhSeriesUpper`. -/
theorem atanhSeriesUpper_def (N : ℕ) (u : ℚ) :
    atanhSeriesUpper N u =
      2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℚ) +
        2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℚ) * (1 - u ^ 2)) := by
  dsimp only [atanhSeriesUpper]
  have hu := qpOfRat_den_ne_zero u
  have hs_den : (qpMul (2, 1) (atanhSumQP (qpOfRat u) N (0, 1))).2 ≠ 0 :=
    qpMul_den_ne_zero one_ne_zero (atanhSumQP_den_ne_zero (qpOfRat u) hu N (0, 1) one_ne_zero)
  have hnum_den : (qpMul (2, 1) (qpPow (qpOfRat u) (2 * N + 1))).2 ≠ 0 :=
    qpMul_den_ne_zero one_ne_zero (qpPow_den_ne_zero hu _)
  have hden_ne : (qpMul (2 * N + 1, 1) (qpSub (1, 1) (qpPow (qpOfRat u) 2))).2 ≠ 0 :=
    qpMul_den_ne_zero one_ne_zero (qpSub_den_ne_zero one_ne_zero (qpPow_den_ne_zero hu 2))
  rw [qpToRat_qpAdd hs_den (qpDiv_den_ne_zero hnum_den), qpToRat_qpMul,
    qpToRat_atanhSumQP _ hu N (0, 1) one_ne_zero, qpToRat_qpOfRat, qpToRat_intCast,
    qpToRat_intCast]
  simp only [Int.cast_ofNat, Int.cast_zero, zero_add]
  by_cases h1u2 : (1 : ℚ) - u ^ 2 = 0
  · have hden_val : qpToRat (qpMul (2 * N + 1, 1) (qpSub (1, 1) (qpPow (qpOfRat u) 2))) = 0 := by
      rw [qpToRat_qpMul, qpToRat_qpSub one_ne_zero (qpPow_den_ne_zero hu 2), qpToRat_qpPow,
        qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast]
      simp [h1u2]
    have hden0 : (qpMul (2 * N + 1, 1) (qpSub (1, 1) (qpPow (qpOfRat u) 2))).1 = 0 := by
      have h := hden_val
      rw [qpToRat_def, Rat.mkRat_eq_div, div_eq_zero_iff] at h
      exact Int.cast_eq_zero.mp (h.resolve_right (Nat.cast_ne_zero.mpr hden_ne))
    have hdiv0 : qpDiv (qpMul (2, 1) (qpPow (qpOfRat u) (2 * N + 1)))
        (qpMul (2 * N + 1, 1) (qpSub (1, 1) (qpPow (qpOfRat u) 2))) = (0, 1) := by
      rw [qpDiv_def, ite_eq_left hden0]
    rw [hdiv0, qpToRat_intCast]
    simp [h1u2]
  · rw [qpToRat_qpDiv hnum_den hden_ne, qpToRat_qpMul, qpToRat_qpPow, qpToRat_qpMul,
      qpToRat_qpSub one_ne_zero (qpPow_den_ne_zero hu 2), qpToRat_qpPow, qpToRat_qpOfRat,
      qpToRat_intCast, qpToRat_intCast, qpToRat_intCast]
    push_cast
    rfl

private noncomputable def logOneAddPolyReal (M : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ (j + 1) / (j + 1 : ℝ)

private lemma hasDerivAt_logOneAddPolyReal (M : ℕ) (t : ℝ) :
    HasDerivAt (logOneAddPolyReal M) (∑ j ∈ Finset.range M, (-t) ^ j) t := by
  unfold logOneAddPolyReal
  have hterm : ∀ j ∈ Finset.range M,
      HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ j * s ^ (j + 1) / (j + 1 : ℝ)) ((-t) ^ j) t := by
    intro j _
    convert ((hasDerivAt_pow (j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const (j + 1 : ℝ) using 1
    have hj : (j + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, neg_eq_neg_one_mul, mul_pow]
    push_cast
    field_simp [hj]
  simpa only [Finset.sum_fn] using HasDerivAt.sum hterm

private lemma hasDerivAt_log_sub_poly (M : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - logOneAddPolyReal M s)
      ((-1 : ℝ) ^ M * t ^ M / (1 + t)) t := by
  have h1t : 0 < 1 + t := by linarith
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_add 1)
  convert hlog.sub (hasDerivAt_logOneAddPolyReal M t) using 1
  have hneg_pow : ∀ k : ℕ, (-t) ^ k = (-1 : ℝ) ^ k * t ^ k := fun k ↦ by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hgeom : (1 + t) * ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * t ^ j =
      1 - (-1 : ℝ) ^ M * t ^ M := by
    have hg := mul_geom_sum (-t) M
    simp_rw [hneg_pow] at hg
    linear_combination -hg
  simp_rw [hneg_pow]
  field_simp [h1t.ne']
  linear_combination hgeom

private lemma continuousOn_log_one_add :
    ContinuousOn (fun s : ℝ ↦ Real.log (1 + s)) (Set.Ici 0) :=
  Real.continuousOn_log.comp (by fun_prop)
    (fun s hs ↦ by simp only [Set.mem_Ici] at hs; exact ne_of_gt (by positivity))

/-- For $x \ge 0$ in $\mathbb{Q}$ and any $N \in \mathbb{N}$, the alternating Taylor polynomial
`logOneAddLower N x` bounds $\log(1 + x)$ from below. -/
theorem logOneAddLower_le_log {N : ℕ} {x : ℚ} (hx : 0 ≤ x) :
    (logOneAddLower N x : ℝ) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun s ↦ Real.log (1 + s) - logOneAddPolyReal (2 * N) s
  have hcont : ContinuousOn f (Set.Ici 0) :=
    continuousOn_log_one_add.sub (Continuous.continuousOn (by unfold logOneAddPolyReal; fun_prop))
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f ((-1 : ℝ) ^ (2 * N) * s ^ (2 * N) / (1 + s))
        (interior (Set.Ici (0 : ℝ))) s := by
    intro s hs; rw [interior_Ici, Set.mem_Ioi] at hs
    exact (hasDerivAt_log_sub_poly (2 * N) hs.le).hasDerivWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ (-1 : ℝ) ^ (2 * N) * s ^ (2 * N) / (1 + s) := by
    intro s hs; rw [interior_Ici, Set.mem_Ioi] at hs
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_mul]
    positivity
  have hxR : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
    (Set.mem_Ici.mpr le_rfl) hxR hxR
  have hf0 : f 0 = 0 := by simp [f, logOneAddPolyReal]
  have hcast : ((logOneAddLower N x : ℚ) : ℝ) = logOneAddPolyReal (2 * N) (x : ℝ) := by
    rw [logOneAddLower_def, logOneAddPolyReal]; push_cast; rfl
  rw [hf0] at hle; rw [hcast]; linarith

/-- For $x \ge 0$ in $\mathbb{Q}$ and any $N \in \mathbb{N}$, $\log(1 + x)$ is bounded above by the
alternating Taylor polynomial `logOneAddUpper N x`. -/
theorem log_le_logOneAddUpper {N : ℕ} {x : ℚ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ (logOneAddUpper N x : ℝ) := by
  let f : ℝ → ℝ := fun s ↦ logOneAddPolyReal (2 * N + 1) s - Real.log (1 + s)
  have hcont : ContinuousOn f (Set.Ici 0) :=
    (Continuous.continuousOn (by unfold logOneAddPolyReal; fun_prop)).sub continuousOn_log_one_add
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt f (s ^ (2 * N + 1) / (1 + s)) (interior (Set.Ici (0 : ℝ))) s := by
    intro s hs; rw [interior_Ici, Set.mem_Ioi] at hs
    have hneg1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    convert (hasDerivAt_log_sub_poly (2 * N + 1) hs.le).neg.hasDerivWithinAt using 1
    · ext y; simp [f]
    · rw [hneg1]; ring
  have hnonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ s ^ (2 * N + 1) / (1 + s) := by
    intro s hs; rw [interior_Ici, Set.mem_Ioi] at hs; positivity
  have hxR : (0 : ℝ) ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
    (Set.mem_Ici.mpr le_rfl) hxR hxR
  have hf0 : f 0 = 0 := by simp [f, logOneAddPolyReal]
  have hcast : ((logOneAddUpper N x : ℚ) : ℝ) = logOneAddPolyReal (2 * N + 1) (x : ℝ) := by
    rw [logOneAddUpper_def, logOneAddPolyReal]; push_cast; rfl
  rw [hf0] at hle; rw [hcast]; linarith

private lemma one_add_eq_inv_of_gt_neg_one {x : ℚ} (hx1 : -1 < x) :
    (1 : ℝ) + (x : ℝ) = ((1 : ℝ) + ((-x / (1 + x) : ℚ) : ℝ))⁻¹ := by
  push_cast
  have hne : (1 : ℝ) + (x : ℝ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℚ) + x ≠ 0)
  field_simp [hne]; ring

/-- For $-1 < x \le 0$ in $\mathbb{Q}$, $\log(1 + x) \ge -\mathrm{logOneAddUpper}(N, -x / (1 + x))$.
-/
theorem neg_logOneAddUpper_le_log {N : ℕ} {x : ℚ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    -(logOneAddUpper N (-x / (1 + x)) : ℝ) ≤ Real.log (1 + x) := by
  have hdiv : 0 ≤ -x / (1 + x) := div_nonneg (neg_nonneg.mpr hx0) (by linarith)
  have hup := log_le_logOneAddUpper (N := N) hdiv
  rw [one_add_eq_inv_of_gt_neg_one hx1, Real.log_inv]; linarith

/-- For $-1 < x \le 0$ in $\mathbb{Q}$, $\log(1 + x) \le -\mathrm{logOneAddLower}(N, -x / (1 + x))$.
-/
theorem log_le_neg_logOneAddLower {N : ℕ} {x : ℚ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    Real.log (1 + x) ≤ -(logOneAddLower N (-x / (1 + x)) : ℝ) := by
  have hdiv : 0 ≤ -x / (1 + x) := div_nonneg (neg_nonneg.mpr hx0) (by linarith)
  have hlo := logOneAddLower_le_log (N := N) hdiv
  rw [one_add_eq_inv_of_gt_neg_one hx1, Real.log_inv]; linarith

private noncomputable def atanhPolyReal (N : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.range N, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)

private lemma hasDerivAt_atanhPolyReal (N : ℕ) (t : ℝ) :
    HasDerivAt (atanhPolyReal N) (2 * ∑ j ∈ Finset.range N, (t ^ 2) ^ j) t := by
  unfold atanhPolyReal
  have hterm : ∀ j ∈ Finset.range N,
      HasDerivAt (fun s : ℝ ↦ s ^ (2 * j + 1) / (2 * j + 1 : ℝ)) ((t ^ 2) ^ j) t := by
    intro j _
    convert (hasDerivAt_pow (2 * j + 1) t).div_const (2 * j + 1 : ℝ) using 1
    have hj : (2 * j + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, ← pow_mul]
    push_cast
    field_simp [hj]
  simpa only [Finset.sum_fn] using (HasDerivAt.sum hterm).const_mul 2

private lemma hasDerivAt_log_div_sub_atanh (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s)) - atanhPolyReal N s)
      (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
    · ext x; rfl
    · norm_num
  have hdiv : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    hnum.div hden h1mt.ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s)))
      (((1 + t) / (1 - t))⁻¹ * ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2)) t := by
    convert (Real.hasDerivAt_log (div_pos h1pt h1mt).ne').comp t hdiv using 1
    ext x; rfl
  convert hlog.sub (hasDerivAt_atanhPolyReal N t) using 1
  have hgeom : (1 - t ^ 2) * ∑ j ∈ Finset.range N, (t ^ 2) ^ j = 1 - t ^ (2 * N) := by
    have hg := mul_geom_sum (t ^ 2) N; rw [← pow_mul] at hg; linear_combination -hg
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [h1pt.ne', h1mt.ne', h1mt2]
  linear_combination 2 * (1 + t) * (1 - t) * hgeom

private lemma continuousOn_log_one_add_div_sub :
    ContinuousOn (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (Set.Ico 0 1) :=
  Real.continuousOn_log.comp
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun s hs ↦ by simp only [Set.mem_Ico] at hs; linarith))
    (fun s hs ↦ by simp only [Set.mem_Ico] at hs; exact div_ne_zero (by linarith) (by linarith))

/-- For $0 \le u < 1$ in $\mathbb{Q}$ and any $N \in \mathbb{N}$,
`2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℚ)` bounds $\log\frac{1 + u}{1 - u}$
from below. -/
theorem atanhLower_le_log_div {N : ℕ} {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℚ) : ℝ) ≤
      Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - atanhPolyReal N s
  have hcont : ContinuousOn f (Set.Ico 0 1) :=
    continuousOn_log_one_add_div_sub.sub
      (Continuous.continuousOn (by unfold atanhPolyReal; fun_prop))
  have hderiv : ∀ s ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f (2 * s ^ (2 * N) / (1 - s ^ 2)) (interior (Set.Ico (0 : ℝ) 1)) s := by
    intro s hs; rw [interior_Ico, Set.mem_Ioo] at hs
    exact (hasDerivAt_log_div_sub_atanh N hs.1.le hs.2).hasDerivWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ 2 * s ^ (2 * N) / (1 - s ^ 2) := by
    intro s hs; rw [interior_Ico, Set.mem_Ioo] at hs
    have hnum : 0 ≤ 2 * s ^ (2 * N) := mul_nonneg (by norm_num) (pow_nonneg hs.1.le _)
    have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact div_nonneg hnum hden.le
  have hu0R : (0 : ℝ) ≤ (u : ℝ) := Rat.cast_nonneg.mpr hu0
  have hu1R : (u : ℝ) < 1 := by exact_mod_cast hu1
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
    ⟨le_rfl, zero_lt_one⟩ ⟨hu0R, hu1R⟩ hu0R
  have hf0 : f 0 = 0 := by simp [f, atanhPolyReal]
  change f 0 ≤ f (u : ℝ) at hle
  rw [hf0] at hle
  have hgoal : atanhPolyReal N (u : ℝ) ≤ Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) := by
    dsimp only [f] at hle; linarith
  convert hgoal using 1
  unfold atanhPolyReal
  push_cast
  rfl

/-- For $0 \le u < 1$ in $\mathbb{Q}$ and any $N \in \mathbb{N}$,
$\log\frac{1 + u}{1 - u}$ is bounded above by `atanhSeriesUpper N u`. -/
theorem log_div_le_atanhUpper {N : ℕ} {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      (2 * ∑ j ∈ Finset.range N, u ^ (2 * j + 1) / (2 * j + 1 : ℚ) +
        2 * u ^ (2 * N + 1) / ((2 * N + 1 : ℚ) * (1 - u ^ 2)) : ℝ) := by
  let rem : ℝ → ℝ := fun s ↦ 2 * s ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - s ^ 2))
  let f : ℝ → ℝ := fun s ↦ atanhPolyReal N s + rem s - Real.log ((1 + s) / (1 - s))
  have hcont : ContinuousOn f (Set.Ico 0 1) := by
    refine ((Continuous.continuousOn (by unfold atanhPolyReal; fun_prop)).add ?_).sub
      continuousOn_log_one_add_div_sub
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs ↦ ?_)
    simp only [Set.mem_Ico] at hs; have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    positivity
  have hderiv : ∀ s ∈ interior (Set.Ico (0 : ℝ) 1),
      HasDerivWithinAt f (4 * s ^ (2 * N + 2) / ((2 * N + 1 : ℝ) * (1 - s ^ 2) ^ 2))
        (interior (Set.Ico (0 : ℝ) 1)) s := by
    intro s hs; rw [interior_Ico, Set.mem_Ioo] at hs
    have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x ^ (2 * N + 1))
        (2 * ((2 * N + 1 : ℝ) * s ^ (2 * N))) s := by
      simpa using (hasDerivAt_pow (2 * N + 1) s).const_mul 2
    have hden : HasDerivAt (fun x : ℝ ↦ (2 * N + 1 : ℝ) * (1 - x ^ 2))
        ((2 * N + 1 : ℝ) * (-2 * s)) s := by
      have h1x2 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x ^ 2) (-2 * s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s) using 1
        ring
      exact h1x2.const_mul (2 * N + 1 : ℝ)
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hrem := hnum.div hden (mul_ne_zero (by positivity) h1s2)
    convert (hrem.add (hasDerivAt_log_div_sub_atanh N hs.1.le hs.2).neg).hasDerivWithinAt using 1
    · ext x; simp [f]; ring
    · have hN : (2 * N + 1 : ℝ) ≠ 0 := by positivity
      have hs22 : s ^ (2 * N + 2) = s ^ (2 * N) * s ^ 2 := by rw [← pow_add]
      have hs21 : s ^ (2 * N + 1) = s ^ (2 * N) * s := by rw [← pow_succ]
      rw [hs22, hs21]; field_simp [hN, h1s2]; ring
  have hnonneg : ∀ s ∈ interior (Set.Ico (0 : ℝ) 1),
      0 ≤ 4 * s ^ (2 * N + 2) / ((2 * N + 1 : ℝ) * (1 - s ^ 2) ^ 2) := by
    intro s hs; rw [interior_Ico, Set.mem_Ioo] at hs
    have hnum : 0 ≤ 4 * s ^ (2 * N + 2) := mul_nonneg (by norm_num) (pow_nonneg hs.1.le _)
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hden : 0 < (2 * N + 1 : ℝ) * (1 - s ^ 2) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos h1s2)
    exact div_nonneg hnum hden.le
  have hu0R : (0 : ℝ) ≤ (u : ℝ) := Rat.cast_nonneg.mpr hu0
  have hu1R : (u : ℝ) < 1 := by exact_mod_cast hu1
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
    ⟨le_rfl, zero_lt_one⟩ ⟨hu0R, hu1R⟩ hu0R
  have hf0 : f 0 = 0 := by simp [f, rem, atanhPolyReal]
  change f 0 ≤ f (u : ℝ) at hle
  rw [hf0] at hle
  have hgoal : Real.log ((1 + (u : ℝ)) / (1 - (u : ℝ))) ≤
      atanhPolyReal N (u : ℝ) + rem (u : ℝ) := by
    dsimp only [f] at hle; linarith
  convert hgoal using 1
  unfold atanhPolyReal rem
  push_cast
  rfl

/-! ### 2. Certified 80-Digit Rational Bounds for Core Logarithms -/

/-- $86$-digit rational lower bound for $\mathrm{atanh}(1/31)$. -/
abbrev atanh31_lo86 : ℚ :=
  mkRat 6453852113757117167292391568399292812890862534975384283537781286190120695251213091970
    (10 ^ 86)
/-- Definitional formula for `atanh31_lo86`. -/
theorem atanh31_lo86_def : atanh31_lo86 =
    mkRat 6453852113757117167292391568399292812890862534975384283537781286190120695251213091970
      (10 ^ 86) := rfl

/-- $86$-digit rational upper bound for $\mathrm{atanh}(1/31)$. -/
abbrev atanh31_hi86 : ℚ :=
  mkRat 6453852113757117167292391568399292812890862534975384283537781286190120695251213091971
    (10 ^ 86)
/-- Definitional formula for `atanh31_hi86`. -/
theorem atanh31_hi86_def : atanh31_hi86 =
    mkRat 6453852113757117167292391568399292812890862534975384283537781286190120695251213091971
      (10 ^ 86) := rfl

/-- $86$-digit rational lower bound for $\mathrm{atanh}(1/49)$. -/
abbrev atanh49_lo86 : ℚ :=
  mkRat 4082199452025512955457706515531987017721174763352022972856142083068281628762241556906
    (10 ^ 86)
/-- Definitional formula for `atanh49_lo86`. -/
theorem atanh49_lo86_def : atanh49_lo86 =
    mkRat 4082199452025512955457706515531987017721174763352022972856142083068281628762241556906
      (10 ^ 86) := rfl

/-- $86$-digit rational upper bound for $\mathrm{atanh}(1/49)$. -/
abbrev atanh49_hi86 : ℚ :=
  mkRat 4082199452025512955457706515531987017721174763352022972856142083068281628762241556907
    (10 ^ 86)
/-- Definitional formula for `atanh49_hi86`. -/
theorem atanh49_hi86_def : atanh49_hi86 =
    mkRat 4082199452025512955457706515531987017721174763352022972856142083068281628762241556907
      (10 ^ 86) := rfl

/-- $86$-digit rational lower bound for $\mathrm{atanh}(1/161)$. -/
abbrev atanh161_lo86 : ℚ :=
  mkRat 1242251999855715331129312863120890676236033958145906854340940510222369728799924044087
    (10 ^ 86)
/-- Definitional formula for `atanh161_lo86`. -/
theorem atanh161_lo86_def : atanh161_lo86 =
    mkRat 1242251999855715331129312863120890676236033958145906854340940510222369728799924044087
      (10 ^ 86) := rfl

/-- $86$-digit rational upper bound for $\mathrm{atanh}(1/161)$. -/
abbrev atanh161_hi86 : ℚ :=
  mkRat 1242251999855715331129312863120890676236033958145906854340940510222369728799924044088
    (10 ^ 86)
/-- Definitional formula for `atanh161_hi86`. -/
theorem atanh161_hi86_def : atanh161_hi86 =
    mkRat 1242251999855715331129312863120890676236033958145906854340940510222369728799924044088
      (10 ^ 86) := rfl

/-- $86$-digit rational lower bound for $\mathrm{atanh}(1/1921)$. -/
abbrev atanh1921_lo86 : ℚ :=
  mkRat 104112450841056935893135018694166827378514270838524514201386287792782045066743928880
    (10 ^ 86)
/-- Definitional formula for `atanh1921_lo86`. -/
theorem atanh1921_lo86_def : atanh1921_lo86 =
    mkRat 104112450841056935893135018694166827378514270838524514201386287792782045066743928880
      (10 ^ 86) := rfl

/-- $86$-digit rational upper bound for $\mathrm{atanh}(1/1921)$. -/
abbrev atanh1921_hi86 : ℚ :=
  mkRat 104112450841056935893135018694166827378514270838524514201386287792782045066743928881
    (10 ^ 86)
/-- Definitional formula for `atanh1921_hi86`. -/
theorem atanh1921_hi86_def : atanh1921_hi86 =
    mkRat 104112450841056935893135018694166827378514270838524514201386287792782045066743928881
      (10 ^ 86) := rfl

/-- Encloses $\log((k+1)/(k-1))$ from $28$-term `atanh` series bounds at $1/k$. -/
theorem log_div_bounds_of_atanh (k : ℕ) (hk : 2 ≤ k) (lo hi : ℚ)
    (hlo : lo ≤ atanhSeriesLower 28 (mkRat 1 k))
    (hhi : atanhSeriesUpper 28 (mkRat 1 k) ≤ hi) :
    (lo : ℝ) ≤ Real.log (((k + 1 : ℚ) / (k - 1 : ℚ) : ℚ) : ℝ) ∧
      Real.log (((k + 1 : ℚ) / (k - 1 : ℚ) : ℚ) : ℝ) ≤ (hi : ℝ) := by
  have hu0 : (0 : ℚ) ≤ mkRat 1 k := Rat.mkRat_nonneg (by omega) k
  have hu1 : mkRat 1 k < 1 := by
    rw [Rat.mkRat_eq_div]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < k))
  have h1 := atanhLower_le_log_div (N := 28) hu0 hu1
  have h2 := log_div_le_atanhUpper (N := 28) hu0 hu1
  have hid : (1 + ((mkRat 1 k : ℚ) : ℝ)) / (1 - ((mkRat 1 k : ℚ) : ℝ)) =
      (((k + 1 : ℚ) / (k - 1 : ℚ) : ℚ) : ℝ) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hk0, hk1]
  have hloR : (lo : ℝ) ≤ (atanhSeriesLower 28 (mkRat 1 k) : ℝ) := Rat.cast_le.mpr hlo
  have hhiR : (atanhSeriesUpper 28 (mkRat 1 k) : ℝ) ≤ (hi : ℝ) := Rat.cast_le.mpr hhi
  rw [atanhSeriesLower_def] at hloR
  rw [atanhSeriesUpper_def] at hhiR
  push_cast at h1 h2 hloR hhiR
  rw [← hid]
  exact ⟨hloR.trans h1, h2.trans hhiR⟩

/-- $86$-digit rational enclosure for $\log(32/30)$. -/
theorem atanh31_bounds :
    (atanh31_lo86 : ℝ) ≤ Real.log ((32 / 30 : ℚ) : ℝ) ∧
      Real.log ((32 / 30 : ℚ) : ℝ) ≤ (atanh31_hi86 : ℝ) := by
  have h := log_div_bounds_of_atanh 31 (by omega) atanh31_lo86 atanh31_hi86
    (by decide) (by decide)
  have hid : ((((31 : ℕ) + 1 : ℚ) / ((31 : ℕ) - 1 : ℚ) : ℚ) : ℝ) = ((32 / 30 : ℚ) : ℝ) := by
    norm_num
  rwa [hid] at h

/-- $86$-digit rational enclosure for $\log(50/48)$. -/
theorem atanh49_bounds :
    (atanh49_lo86 : ℝ) ≤ Real.log ((50 / 48 : ℚ) : ℝ) ∧
      Real.log ((50 / 48 : ℚ) : ℝ) ≤ (atanh49_hi86 : ℝ) := by
  have h := log_div_bounds_of_atanh 49 (by omega) atanh49_lo86 atanh49_hi86
    (by decide) (by decide)
  have hid : ((((49 : ℕ) + 1 : ℚ) / ((49 : ℕ) - 1 : ℚ) : ℚ) : ℝ) = ((50 / 48 : ℚ) : ℝ) := by
    norm_num
  rwa [hid] at h

/-- $86$-digit rational enclosure for $\log(162/160)$. -/
theorem atanh161_bounds :
    (atanh161_lo86 : ℝ) ≤ Real.log ((162 / 160 : ℚ) : ℝ) ∧
      Real.log ((162 / 160 : ℚ) : ℝ) ≤ (atanh161_hi86 : ℝ) := by
  have h := log_div_bounds_of_atanh 161 (by omega) atanh161_lo86 atanh161_hi86
    (by decide) (by decide)
  have hid : ((((161 : ℕ) + 1 : ℚ) / ((161 : ℕ) - 1 : ℚ) : ℚ) : ℝ) = ((162 / 160 : ℚ) : ℝ) := by
    norm_num
  rwa [hid] at h

/-- $86$-digit rational enclosure for $\log(1922/1920)$. -/
theorem atanh1921_bounds :
    (atanh1921_lo86 : ℝ) ≤ Real.log ((1922 / 1920 : ℚ) : ℝ) ∧
      Real.log ((1922 / 1920 : ℚ) : ℝ) ≤ (atanh1921_hi86 : ℝ) := by
  have h := log_div_bounds_of_atanh 1921 (by omega) atanh1921_lo86 atanh1921_hi86
    (by decide) (by decide)
  have hid : ((((1921 : ℕ) + 1 : ℚ) / ((1921 : ℕ) - 1 : ℚ) : ℚ) : ℝ) =
      ((1922 / 1920 : ℚ) : ℝ) := by norm_num
  rwa [hid] at h

private lemma log_prime_combo {p a b c : ℕ}
    (hid : (p : ℝ) = ((32 / 30 : ℚ) : ℝ) ^ a * ((50 / 48 : ℚ) : ℝ) ^ b *
      ((162 / 160 : ℚ) : ℝ) ^ c) :
    Real.log p = a * Real.log ((32 / 30 : ℚ) : ℝ) +
      b * Real.log ((50 / 48 : ℚ) : ℝ) + c * Real.log ((162 / 160 : ℚ) : ℝ) := by
  have h1 : ((32 / 30 : ℚ) : ℝ) ^ a > 0 := by positivity
  have h2 : ((50 / 48 : ℚ) : ℝ) ^ b > 0 := by positivity
  have h3 : ((162 / 160 : ℚ) : ℝ) ^ c > 0 := by positivity
  rw [hid, Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_pow, Real.log_pow, Real.log_pow]

/-- Prime decomposition identity for $\log 2$. -/
theorem log_two_eq :
    Real.log 2 = 7 * Real.log ((32 / 30 : ℚ) : ℝ) +
      5 * Real.log ((50 / 48 : ℚ) : ℝ) + 3 * Real.log ((162 / 160 : ℚ) : ℝ) := by
  simpa using log_prime_combo (p := 2) (a := 7) (b := 5) (c := 3) (by norm_num)

/-- Prime decomposition identity for $\log 3$. -/
theorem log_three_eq :
    Real.log 3 = 11 * Real.log ((32 / 30 : ℚ) : ℝ) +
      8 * Real.log ((50 / 48 : ℚ) : ℝ) + 5 * Real.log ((162 / 160 : ℚ) : ℝ) := by
  simpa using log_prime_combo (p := 3) (a := 11) (b := 8) (c := 5) (by norm_num)

/-- Prime decomposition identity for $\log 5$. -/
theorem log_five_eq :
    Real.log 5 = 16 * Real.log ((32 / 30 : ℚ) : ℝ) +
      12 * Real.log ((50 / 48 : ℚ) : ℝ) + 7 * Real.log ((162 / 160 : ℚ) : ℝ) := by
  simpa using log_prime_combo (p := 5) (a := 16) (b := 12) (c := 7) (by norm_num)

private lemma two_mul_log_31_eq :
    2 * Real.log 31 = Real.log ((1922 / 1920 : ℚ) : ℝ) +
      69 * Real.log ((32 / 30 : ℚ) : ℝ) + 50 * Real.log ((50 / 48 : ℚ) : ℝ) +
      30 * Real.log ((162 / 160 : ℚ) : ℝ) := by
  have h0 : ((1922 / 1920 : ℚ) : ℝ) > 0 := by norm_num
  have h1 : ((32 / 30 : ℚ) : ℝ) ^ 69 > 0 := by norm_num
  have h2 : ((50 / 48 : ℚ) : ℝ) ^ 50 > 0 := by norm_num
  have h3 : ((162 / 160 : ℚ) : ℝ) ^ 30 > 0 := by norm_num
  have hid : (31 : ℝ) ^ 2 = ((1922 / 1920 : ℚ) : ℝ) * ((32 / 30 : ℚ) : ℝ) ^ 69 *
      ((50 / 48 : ℚ) : ℝ) ^ 50 * ((162 / 160 : ℚ) : ℝ) ^ 30 := by norm_num
  have hpow : 2 * Real.log 31 = Real.log ((31 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
  rw [hpow, hid, Real.log_mul (mul_pos (mul_pos h0 h1) h2).ne' h3.ne',
    Real.log_mul (mul_pos h0 h1).ne' h2.ne', Real.log_mul h0.ne' h1.ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  rfl

/-- Bridges a `QPair` strict inequality `q < a*x + b*y + c*z` to `ℝ`. -/
theorem real_lt_lincomb3 {q x y z : ℚ} {a b c : ℤ}
    (h : qpLt (qpOfRat q) (qpAdd (qpAdd (qpMul (a, 1) (qpOfRat x))
      (qpMul (b, 1) (qpOfRat y))) (qpMul (c, 1) (qpOfRat z))) = true) :
    (q : ℝ) < (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) + (c : ℝ) * (z : ℝ) := by
  have hq := (qpLt_iff (qpOfRat_den_ne_zero q) (qpAdd_den_ne_zero
    (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)))).mp h
  rw [qpToRat_qpOfRat, qpToRat_qpAdd (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero
    (qpOfRat_den_ne_zero x)) (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)),
    qpToRat_qpAdd (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat,
    qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast] at hq
  exact_mod_cast hq

/-- Bridges a `QPair` strict inequality `a*x + b*y + c*z < q` to `ℝ`. -/
theorem lincomb3_lt_real {q x y z : ℚ} {a b c : ℤ}
    (h : qpLt (qpAdd (qpAdd (qpMul (a, 1) (qpOfRat x))
      (qpMul (b, 1) (qpOfRat y))) (qpMul (c, 1) (qpOfRat z))) (qpOfRat q) = true) :
    (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) + (c : ℝ) * (z : ℝ) < (q : ℝ) := by
  have hq := (qpLt_iff (qpAdd_den_ne_zero
    (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z))) (qpOfRat_den_ne_zero q)).mp h
  rw [qpToRat_qpOfRat, qpToRat_qpAdd (qpAdd_den_ne_zero (qpMul_den_ne_zero one_ne_zero
    (qpOfRat_den_ne_zero x)) (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)))
    (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero z)),
    qpToRat_qpAdd (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero x))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero y)),
    qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat,
    qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast] at hq
  exact_mod_cast hq

/-- Certified $80$-digit rational lower bound for $\log 2$. -/
abbrev log2_lo : ℚ :=
  mkRat 69314718055994530941723212145817656807550013436025525412068000949339362196969471 (10 ^ 80)
/-- Definitional formula for `log2_lo`. -/
theorem log2_lo_def : log2_lo =
    69314718055994530941723212145817656807550013436025525412068000949339362196969471 /
      10 ^ 80 := by
  rw [log2_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log 2$. -/
abbrev log2_hi : ℚ :=
  mkRat 69314718055994530941723212145817656807550013436025525412068000949339362196969472 (10 ^ 80)
/-- Definitional formula for `log2_hi`. -/
theorem log2_hi_def : log2_hi =
    69314718055994530941723212145817656807550013436025525412068000949339362196969472 /
      10 ^ 80 := by
  rw [log2_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(log2_lo : ℝ) < Real.log 2`. -/
theorem log2_lo_lt : (log2_lo : ℝ) < Real.log 2 := by
  have hq := real_lt_lincomb3 (q := log2_lo) (a := 7) (b := 5) (c := 3)
    (x := atanh31_lo86) (y := atanh49_lo86) (z := atanh161_lo86) (by decide)
  norm_num at hq
  rw [log_two_eq]; linarith [atanh31_bounds.1, atanh49_bounds.1, atanh161_bounds.1]

/-- Certified $80$-digit upper bound `Real.log 2 < (log2_hi : ℝ)`. -/
theorem lt_log2_hi : Real.log 2 < (log2_hi : ℝ) := by
  have hq := lincomb3_lt_real (q := log2_hi) (a := 7) (b := 5) (c := 3)
    (x := atanh31_hi86) (y := atanh49_hi86) (z := atanh161_hi86) (by decide)
  norm_num at hq
  rw [log_two_eq]; linarith [atanh31_bounds.2, atanh49_bounds.2, atanh161_bounds.2]

/-- Certified $80$-digit rational lower bound for $\log 3$. -/
abbrev log3_lo : ℚ :=
  mkRat 109861228866810969139524523692252570464749055782274945173469433363749429321860896 (10 ^ 80)
/-- Definitional formula for `log3_lo`. -/
theorem log3_lo_def : log3_lo =
    109861228866810969139524523692252570464749055782274945173469433363749429321860896 /
      10 ^ 80 := by
  rw [log3_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log 3$. -/
abbrev log3_hi : ℚ :=
  mkRat 109861228866810969139524523692252570464749055782274945173469433363749429321860897 (10 ^ 80)
/-- Definitional formula for `log3_hi`. -/
theorem log3_hi_def : log3_hi =
    109861228866810969139524523692252570464749055782274945173469433363749429321860897 /
      10 ^ 80 := by
  rw [log3_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(log3_lo : ℝ) < Real.log 3`. -/
theorem log3_lo_lt : (log3_lo : ℝ) < Real.log 3 := by
  have hq := real_lt_lincomb3 (q := log3_lo) (a := 11) (b := 8) (c := 5)
    (x := atanh31_lo86) (y := atanh49_lo86) (z := atanh161_lo86) (by decide)
  norm_num at hq
  rw [log_three_eq]; linarith [atanh31_bounds.1, atanh49_bounds.1, atanh161_bounds.1]

/-- Certified $80$-digit upper bound `Real.log 3 < (log3_hi : ℝ)`. -/
theorem lt_log3_hi : Real.log 3 < (log3_hi : ℝ) := by
  have hq := lincomb3_lt_real (q := log3_hi) (a := 11) (b := 8) (c := 5)
    (x := atanh31_hi86) (y := atanh49_hi86) (z := atanh161_hi86) (by decide)
  norm_num at hq
  rw [log_three_eq]; linarith [atanh31_bounds.2, atanh49_bounds.2, atanh161_bounds.2]

/-- Certified $80$-digit rational lower bound for $\log 5$. -/
abbrev log5_lo : ℚ :=
  mkRat 160943791243410037460075933322618763952560135426851772191264789147417898770765776 (10 ^ 80)
/-- Definitional formula for `log5_lo`. -/
theorem log5_lo_def : log5_lo =
    160943791243410037460075933322618763952560135426851772191264789147417898770765776 /
      10 ^ 80 := by
  rw [log5_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log 5$. -/
abbrev log5_hi : ℚ :=
  mkRat 160943791243410037460075933322618763952560135426851772191264789147417898770765777 (10 ^ 80)
/-- Definitional formula for `log5_hi`. -/
theorem log5_hi_def : log5_hi =
    160943791243410037460075933322618763952560135426851772191264789147417898770765777 /
      10 ^ 80 := by
  rw [log5_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(log5_lo : ℝ) < Real.log 5`. -/
theorem log5_lo_lt : (log5_lo : ℝ) < Real.log 5 := by
  have hq := real_lt_lincomb3 (q := log5_lo) (a := 16) (b := 12) (c := 7)
    (x := atanh31_lo86) (y := atanh49_lo86) (z := atanh161_lo86) (by decide)
  norm_num at hq
  rw [log_five_eq]; linarith [atanh31_bounds.1, atanh49_bounds.1, atanh161_bounds.1]

/-- Certified $80$-digit upper bound `Real.log 5 < (log5_hi : ℝ)`. -/
theorem lt_log5_hi : Real.log 5 < (log5_hi : ℝ) := by
  have hq := lincomb3_lt_real (q := log5_hi) (a := 16) (b := 12) (c := 7)
    (x := atanh31_hi86) (y := atanh49_hi86) (z := atanh161_hi86) (by decide)
  norm_num at hq
  rw [log_five_eq]; linarith [atanh31_bounds.2, atanh49_bounds.2, atanh161_bounds.2]

/-- Certified $80$-digit rational lower bound for $\log 31$. -/
abbrev log31_lo : ℚ :=
  mkRat 343398720448514624592916432454235721044993893048059197175671807247498141659755123 (10 ^ 80)
/-- Definitional formula for `log31_lo`. -/
theorem log31_lo_def : log31_lo =
    343398720448514624592916432454235721044993893048059197175671807247498141659755123 /
      10 ^ 80 := by
  rw [log31_lo, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit rational upper bound for $\log 31$. -/
abbrev log31_hi : ℚ :=
  mkRat 343398720448514624592916432454235721044993893048059197175671807247498141659755124 (10 ^ 80)
/-- Definitional formula for `log31_hi`. -/
theorem log31_hi_def : log31_hi =
    343398720448514624592916432454235721044993893048059197175671807247498141659755124 /
      10 ^ 80 := by
  rw [log31_hi, Rat.mkRat_eq_div]; push_cast; rfl
/-- Certified $80$-digit lower bound `(log31_lo : ℝ) < Real.log 31`. -/
theorem log31_lo_lt : (log31_lo : ℝ) < Real.log 31 := by
  have hdec : qpLt (qpMul (2, 1) (qpOfRat log31_lo))
      (qpAdd (qpAdd (qpAdd (qpOfRat atanh1921_lo86) (qpMul (69, 1) (qpOfRat atanh31_lo86)))
        (qpMul (50, 1) (qpOfRat atanh49_lo86)))
        (qpMul (30, 1) (qpOfRat atanh161_lo86))) = true := by decide
  have hq : 2 * log31_lo < atanh1921_lo86 + 69 * atanh31_lo86 + 50 * atanh49_lo86 +
      30 * atanh161_lo86 := by
    rw [qpLt_iff (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _))
      (qpAdd_den_ne_zero (qpAdd_den_ne_zero (qpAdd_den_ne_zero (qpOfRat_den_ne_zero _)
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))] at hdec
    rw [qpToRat_qpMul, qpToRat_qpAdd, qpToRat_qpAdd, qpToRat_qpAdd, qpToRat_qpMul, qpToRat_qpMul,
      qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_qpOfRat,
      qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast] at hdec
    · exact_mod_cast hdec
    all_goals decide
  have hqR : 2 * (log31_lo : ℝ) < (atanh1921_lo86 : ℝ) + 69 * (atanh31_lo86 : ℝ) +
      50 * (atanh49_lo86 : ℝ) + 30 * (atanh161_lo86 : ℝ) := by exact_mod_cast hq
  have ha0 := atanh1921_bounds.1
  have ha1 := atanh31_bounds.1
  have ha2 := atanh49_bounds.1
  have ha3 := atanh161_bounds.1
  have hsum : (atanh1921_lo86 : ℝ) + 69 * (atanh31_lo86 : ℝ) + 50 * (atanh49_lo86 : ℝ) +
      30 * (atanh161_lo86 : ℝ) ≤ 2 * Real.log 31 := by
    rw [two_mul_log_31_eq]
    gcongr
  linarith

/-- Certified $80$-digit upper bound `Real.log 31 < (log31_hi : ℝ)`. -/
theorem lt_log31_hi : Real.log 31 < (log31_hi : ℝ) := by
  have hdec : qpLt
      (qpAdd (qpAdd (qpAdd (qpOfRat atanh1921_hi86) (qpMul (69, 1) (qpOfRat atanh31_hi86)))
        (qpMul (50, 1) (qpOfRat atanh49_hi86)))
        (qpMul (30, 1) (qpOfRat atanh161_hi86)))
      (qpMul (2, 1) (qpOfRat log31_hi)) = true := by decide
  have hq : atanh1921_hi86 + 69 * atanh31_hi86 + 50 * atanh49_hi86 + 30 * atanh161_hi86 <
      2 * log31_hi := by
    rw [qpLt_iff (qpAdd_den_ne_zero (qpAdd_den_ne_zero (qpAdd_den_ne_zero (qpOfRat_den_ne_zero _)
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))
        (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _)))
      (qpMul_den_ne_zero one_ne_zero (qpOfRat_den_ne_zero _))] at hdec
    rw [qpToRat_qpAdd, qpToRat_qpAdd, qpToRat_qpAdd, qpToRat_qpMul, qpToRat_qpMul,
      qpToRat_qpMul, qpToRat_qpMul, qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_qpOfRat,
      qpToRat_qpOfRat, qpToRat_qpOfRat, qpToRat_intCast, qpToRat_intCast, qpToRat_intCast,
      qpToRat_intCast] at hdec
    · exact_mod_cast hdec
    all_goals decide
  have hqR : (atanh1921_hi86 : ℝ) + 69 * (atanh31_hi86 : ℝ) + 50 * (atanh49_hi86 : ℝ) +
      30 * (atanh161_hi86 : ℝ) < 2 * (log31_hi : ℝ) := by exact_mod_cast hq
  have ha0 := atanh1921_bounds.2
  have ha1 := atanh31_bounds.2
  have ha2 := atanh49_bounds.2
  have ha3 := atanh161_bounds.2
  have hsum : 2 * Real.log 31 ≤ (atanh1921_hi86 : ℝ) + 69 * (atanh31_hi86 : ℝ) +
      50 * (atanh49_hi86 : ℝ) + 30 * (atanh161_hi86 : ℝ) := by
    rw [two_mul_log_31_eq]
    gcongr
  linarith

end Papers.arxiv_2307_03919
