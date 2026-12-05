module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Masetti, "A new conjecture
   equivalent to Collatz conjecture", arXiv:2305.10117 (v1), https://arxiv.org/abs/2305.10117.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2305_10117.Equivalence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Power Series Functional Equations for the Arrival Sequence

This module formalizes the generating-function equations of Section 3 of Masetti
(`arXiv:2305.10117v1`) in the canonical ring `PowerSeries R` (`R⟦X⟧`):

1. **Even/odd projection and monomial substitution operators**:
   - `evenPart f` ($\sum_{n \ge 0} c_{2n} X^n$, formalizing $(f(\sqrt{X}) + f(-\sqrt{X})) / 2$),
   - `oddFilter f` ($\sum_{j \ge 0} c_{2j+1} X^{2j+1}$, formalizing $(f(X) - f(-X)) / 2$),
   - `substNegX f` ($f(-X) = \sum_{n \ge 0} (-1)^n c_n X^n$) and `substPow d f` ($f(X^d)$),
   together with the algebraic identities `2 • substPow 2 (evenPart f) = f + substNegX f` and
   `2 • oddFilter f = f - substNegX f`.
2. **Functional equations for invariant measures and weighted arrival series**:
   - Eq. (7): `invariantMeasureFPS_eq` for `IsColInvariantSeq`.
   - Eq. (8): `arrivalFPS_eq` for `arrivalFPS wb wf k` when `‖wb‖ + ‖wf‖ < 1`.
   - Eq. (9): `arrivalFPS_square_eq` obtained by substituting $X \mapsto X^2$
     and clearing denominators.
   - Generalized Collatz generating series equation (Eq. 4 `\label{eq:generalization}`):
     `genArrivalFPS_eq` for $T_{h,+}$ with arbitrary odd $h \ge 1$.
3. **Formal power series equivalence (`arrivalFPSCoeff_one_ne_zero_iff_collatzConjecture`)**:
   - For $w_b, w_f > 0$ with $w_b + w_f < 1$, non-vanishing of the linear Taylor coefficient
     `PowerSeries.coeff 1 (arrivalFPS wb wf k)` for all $k \in \mathbb{N}^+$ is equivalent to
     `NumberTheory.CollatzConjecture`.

## Main declarations

- `Papers.arxiv_2305_10117.evenPart`, `Papers.arxiv_2305_10117.oddFilter`,
  `Papers.arxiv_2305_10117.substNegX`, `Papers.arxiv_2305_10117.substPow`.
- `Papers.arxiv_2305_10117.invariantMeasureFPS`,
  `Papers.arxiv_2305_10117.invariantMeasureFPS_eq`.
- `Papers.arxiv_2305_10117.arrivalFPS`, `Papers.arxiv_2305_10117.arrivalFPS_eq`,
  `Papers.arxiv_2305_10117.arrivalFPS_square_eq`.
- `Papers.arxiv_2305_10117.genOrbitWeight`, `Papers.arxiv_2305_10117.genWeightedArrival`,
  `Papers.arxiv_2305_10117.genArrivalFPS`, `Papers.arxiv_2305_10117.genArrivalFPS_eq`.
- `Papers.arxiv_2305_10117.arrivalFPSCoeff_one_ne_zero_iff_collatzConjecture`.

## Source correspondence

In `main.tex` (`arXiv:2305.10117v1`):

- Eq. (7): `invariantMeasureFPS_eq`.
- Eq. (8): `arrivalFPS_eq`.
- Eq. (9): `arrivalFPS_square_eq`.
- Conjecture 4: `arrivalFPSCoeff_one_ne_zero_iff_collatzConjecture`.
- Eq. (4) and unnumbered generating equation (line 297):
  `genArrivalFPS_eq`.

## Formalization Notes

- In Eq. (8), the right-hand side prints $A$ in place of $A_k$;
  `arrivalFPS_eq` states the equation with `arrivalFPS wb wf k` on both sides, matching Eq. (9).
-/

public section

open Filter Set PowerSeries
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_10117

/-! ### 1. Even/Odd Projection and Monomial Substitution on Formal Power Series -/

section PowerSeriesOps

variable {R : Type*} [CommRing R]

/-- Even-index subseries $\sum_{n \ge 0} c_{2n} X^n$ of a formal power series $f = \sum c_n X^n$,
representing $(f(\sqrt{X}) + f(-\sqrt{X})) / 2$. -/
noncomputable def evenPart (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (2 * n) f

/-- Odd-degree filter $\sum_{j \ge 0} c_{2j+1} X^{2j+1}$ of a formal power series
$f = \sum c_n X^n$, representing $(f(X) - f(-X)) / 2$. -/
noncomputable def oddFilter (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if Odd n then PowerSeries.coeff n f else 0

/-- Sign-reflection substitution $f(-X) = \sum_{n \ge 0} (-1)^n c_n X^n$ on formal power series. -/
noncomputable def substNegX (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * PowerSeries.coeff n f

/-- Monomial substitution $f(X^d) = \sum_{n \ge 0} c_n X^{dn}$ for $d \ge 1$ (and constant term
$c_0$ when $d = 0$). -/
noncomputable def substPow (d : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if d = 0 then (if n = 0 then PowerSeries.coeff 0 f else 0)
    else if d ∣ n then PowerSeries.coeff (n / d) f else 0

@[simp]
theorem coeff_evenPart (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (evenPart f) = PowerSeries.coeff (2 * n) f :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_oddFilter (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (oddFilter f) = if Odd n then PowerSeries.coeff n f else 0 :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_substNegX (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (substNegX f) = (-1 : R) ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

theorem coeff_substPow_of_pos {d : ℕ} (hd : 0 < d) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (substPow d f) =
      if d ∣ n then PowerSeries.coeff (n / d) f else 0 := by
  rw [substPow, PowerSeries.coeff_mk, ite_eq_right hd.ne']

/-- Doubling identity $2 \cdot (\mathrm{evenPart}\, f)(X^2) = f(X) + f(-X)$ in `PowerSeries R`. -/
theorem two_smul_substPow_two_evenPart (f : PowerSeries R) :
    (2 : R) • substPow 2 (evenPart f) = f + substNegX f := by
  ext n
  rw [PowerSeries.coeff_smul, coeff_substPow_of_pos (by omega), coeff_evenPart,
    map_add, coeff_substNegX, smul_eq_mul]
  rcases Nat.even_or_odd n with hev | hodd
  · have hdvd : 2 ∣ n := even_iff_two_dvd.mp hev
    rw [ite_eq_left hdvd, Nat.mul_div_cancel' hdvd, hev.neg_one_pow, one_mul, two_mul]
  · have hndvd : ¬ 2 ∣ n := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hodd
    rw [ite_eq_right hndvd, hodd.neg_one_pow]
    ring

/-- Odd-part identity $2 \cdot \mathrm{oddFilter}(g) = g(X) - g(-X)$ in `PowerSeries R`. -/
theorem two_smul_oddFilter (g : PowerSeries R) :
    (2 : R) • oddFilter g = g - substNegX g := by
  ext n
  rw [PowerSeries.coeff_smul, coeff_oddFilter, map_sub, coeff_substNegX, smul_eq_mul]
  rcases Nat.even_or_odd n with hev | hodd
  · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    rw [ite_eq_right hnot, hev.neg_one_pow]
    ring
  · rw [ite_eq_left hodd, hodd.neg_one_pow]
    ring

/-- Squaring substitution distributes over `X * oddFilter (substPow 3 f)` as
`substPow 2 (X * oddFilter (substPow 3 f)) = X ^ 2 * substPow 6 (oddFilter f)`. -/
theorem substPow_two_X_mul_oddFilter_substPow_three (f : PowerSeries R) :
    substPow 2 (PowerSeries.X * oddFilter (substPow 3 f)) =
      PowerSeries.X ^ 2 * substPow 6 (oddFilter f) := by
  ext n
  rw [coeff_substPow_of_pos (by omega)]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    cases n with
    | zero =>
      have hndvd : ¬ 2 ∣ 1 := by decide
      rw [ite_eq_right hndvd, pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul]
    | succ m =>
      have hcomm : m + 1 + 1 = m + 2 := rfl
      rw [hcomm, PowerSeries.coeff_X_pow_mul]
      by_cases h2 : 2 ∣ (m + 2)
      · rw [ite_eq_left h2]
        have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hdiv, PowerSeries.coeff_succ_X_mul, coeff_oddFilter,
          coeff_substPow_of_pos (by omega), coeff_substPow_of_pos (by omega), coeff_oddFilter]
        by_cases h6 : 6 ∣ m
        · have h3 : 3 ∣ (m / 2) := by omega
          have hdiv_eq : m / 2 / 3 = m / 6 := Nat.div_div_eq_div_mul m 2 3
          have hodd_iff : Odd (m / 2) ↔ Odd (m / 6) := by
            obtain ⟨q, rfl⟩ := h6
            have hq2 : 6 * q / 2 = 3 * q := by omega
            have hq6 : 6 * q / 6 = q := by omega
            rw [hq2, hq6]
            exact ⟨fun ho ↦ by obtain ⟨r, hr⟩ := ho; exact ⟨r / 3, by omega⟩,
              fun ho ↦ by obtain ⟨r, hr⟩ := ho; exact ⟨3 * r + 1, by omega⟩⟩
          rw [ite_eq_left h3, ite_eq_left h6, hdiv_eq]
          by_cases ho : Odd (m / 6)
          · rw [ite_eq_left (hodd_iff.mpr ho), ite_eq_left ho]
          · rw [ite_eq_right (fun h ↦ ho (hodd_iff.mp h)), ite_eq_right ho]
        · have hnot3 : ¬ 3 ∣ (m / 2) := by omega
          rw [ite_eq_right hnot3, ite_eq_right h6, ite_self]
      · rw [ite_eq_right h2]
        have hnot6 : ¬ 6 ∣ m := by omega
        rw [coeff_substPow_of_pos (by omega), ite_eq_right hnot6]

theorem substPow_two_add (f g : PowerSeries R) :
    substPow 2 (f + g) = substPow 2 f + substPow 2 g := by
  ext n
  rw [map_add, coeff_substPow_of_pos (by omega), coeff_substPow_of_pos (by omega),
    coeff_substPow_of_pos (by omega), map_add]
  split_ifs <;> ring

theorem substPow_two_smul (c : R) (f : PowerSeries R) :
    substPow 2 (c • f) = c • substPow 2 f := by
  ext n
  rw [PowerSeries.coeff_smul, coeff_substPow_of_pos (by omega),
    coeff_substPow_of_pos (by omega), PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring

theorem substPow_two_X_pow (k : ℕ) :
    substPow 2 ((PowerSeries.X : PowerSeries R) ^ k) =
      (PowerSeries.X : PowerSeries R) ^ (2 * k) := by
  ext n
  rw [coeff_substPow_of_pos (by omega), PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left h2]
    by_cases hnk : n = 2 * k
    · subst hnk
      rw [Nat.mul_div_cancel_left _ (by omega), ite_eq_left rfl, ite_eq_left rfl]
    · have hneq : n / 2 ≠ k := by omega
      rw [ite_eq_right hneq, ite_eq_right hnk]
  · rw [ite_eq_right h2, ite_eq_right (by omega)]

end PowerSeriesOps

/-! ### 2. Generating Functions for Invariant Measures and Arrival Sequences -/

/-- Formal power series $A(X) := \sum_{n \ge 1} a_n X^n \in \mathbb{R}\llbracket X \rrbracket$
associated with a sequence `a : ℕ+ → ℝ`. -/
noncomputable def invariantMeasureFPS (a : ℕ+ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if h : n = 0 then 0 else a ⟨n, Nat.pos_of_ne_zero h⟩

@[simp]
theorem coeff_invariantMeasureFPS_zero (a : ℕ+ → ℝ) :
    PowerSeries.coeff 0 (invariantMeasureFPS a) = 0 := by
  rw [invariantMeasureFPS, PowerSeries.coeff_mk, dite_eq_left rfl]

@[simp]
theorem coeff_invariantMeasureFPS_succ (a : ℕ+ → ℝ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (invariantMeasureFPS a) = a (Nat.succPNat n) := by
  rw [invariantMeasureFPS, PowerSeries.coeff_mk, dite_eq_right (Nat.succ_ne_zero n)]
  rfl

private lemma odd_and_three_dvd_iff_hasOddThirdPred (m : ℕ) :
    (Odd m ∧ 3 ∣ m) ↔ HasOddThirdPred (Nat.succPNat m) := by
  rw [hasOddThirdPred_def]
  have hsub : ((Nat.succPNat m : ℕ+) : ℕ) - 1 = m := rfl
  rw [hsub]
  constructor
  · rintro ⟨hodd, h3⟩
    refine ⟨h3, ?_⟩
    obtain ⟨q, rfl⟩ := h3
    rw [Nat.mul_div_cancel_left q (by omega)]
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r / 3, by omega⟩
  · rintro ⟨h3, ho⟩
    refine ⟨?_, h3⟩
    obtain ⟨q, rfl⟩ := h3
    have hdiv : 3 * q / 3 = q := Nat.mul_div_cancel_left q (by omega)
    rw [hdiv] at ho
    obtain ⟨r, hr⟩ := ho
    exact ⟨3 * r + 1, by omega⟩

/-- **Eq. (7)**: If `a : ℕ+ → ℝ` satisfies the $\mathrm{Col}$-invariance
recurrence `IsColInvariantSeq a`, then its formal power series $A(X)$ satisfies
$$A(X) = \mathrm{evenPart}(A) + X \cdot \mathrm{oddFilter}(A(X^3)).$$ -/
theorem invariantMeasureFPS_eq {a : ℕ+ → ℝ} (hinv : IsColInvariantSeq a) :
    invariantMeasureFPS a =
      evenPart (invariantMeasureFPS a) +
        PowerSeries.X * oddFilter (substPow 3 (invariantMeasureFPS a)) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, coeff_invariantMeasureFPS_zero, coeff_evenPart, mul_zero,
      coeff_invariantMeasureFPS_zero, PowerSeries.coeff_zero_X_mul, add_zero]
  | succ m =>
    rw [map_add, coeff_invariantMeasureFPS_succ, coeff_evenPart,
      PowerSeries.coeff_succ_X_mul, coeff_oddFilter, coeff_substPow_of_pos (by omega)]
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, coeff_invariantMeasureFPS_succ]
    have h2eq : Nat.succPNat (2 * m + 1) = (2 : ℕ+) * Nat.succPNat m := by
      apply PNat.eq
      change (2 * m + 1) + 1 = 2 * (m + 1)
      omega
    rw [h2eq, hinv (Nat.succPNat m)]
    congr 1
    by_cases hpred : HasOddThirdPred (Nat.succPNat m)
    · have hcond : Odd m ∧ 3 ∣ m := (odd_and_three_dvd_iff_hasOddThirdPred m).mpr hpred
      rw [ite_eq_left hpred, ite_eq_left hcond.1, ite_eq_left hcond.2]
      have hm_pos : 0 < m / 3 := by
        obtain ⟨r, hr⟩ := hcond.1
        obtain ⟨q, hq⟩ := hcond.2
        omega
      have hsucc_eq : m / 3 = (m / 3 - 1) + 1 := by omega
      rw [hsucc_eq, coeff_invariantMeasureFPS_succ]
      congr 1
      apply PNat.eq
      rw [val_oddThirdPred_of_hasOddThirdPred hpred]
      simp only [Nat.succPNat_coe]
      omega
    · have hnot : ¬ (Odd m ∧ 3 ∣ m) := fun hc ↦
        hpred ((odd_and_three_dvd_iff_hasOddThirdPred m).mp hc)
      rw [ite_eq_right hpred]
      by_cases hm_odd : Odd m
      · have hnot3 : ¬ 3 ∣ m := fun h3 ↦ hnot ⟨hm_odd, h3⟩
        rw [ite_eq_left hm_odd, ite_eq_right hnot3]
      · rw [ite_eq_right hm_odd]

/-- Formal power series
$A_k(X) := \sum_{n \ge 1} a_{k,n}(w_b, w_f) X^n \in \mathbb{C}\llbracket X \rrbracket$
associated with the weighted arrival sequence. -/
noncomputable def arrivalFPS (wb wf : ℂ) (k : ℕ+) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if h : n = 0 then 0 else weightedArrival wb wf k ⟨n, Nat.pos_of_ne_zero h⟩

@[simp]
theorem coeff_arrivalFPS_zero (wb wf : ℂ) (k : ℕ+) :
    PowerSeries.coeff 0 (arrivalFPS wb wf k) = 0 := by
  rw [arrivalFPS, PowerSeries.coeff_mk, dite_eq_left rfl]

@[simp]
theorem coeff_arrivalFPS_succ (wb wf : ℂ) (k : ℕ+) (n : ℕ) :
    PowerSeries.coeff (n + 1) (arrivalFPS wb wf k) =
      weightedArrival wb wf k (Nat.succPNat n) := by
  rw [arrivalFPS, PowerSeries.coeff_mk, dite_eq_right (Nat.succ_ne_zero n)]
  rfl

/-- **Eq. (8)**: For `‖wb‖ + ‖wf‖ < 1`, the formal power series
`arrivalFPS wb wf k` satisfies
$$A_k(X) = w_b \, \mathrm{evenPart}(A_k) + w_f \, X \cdot \mathrm{oddFilter}(A_k(X^3)) + X^k.$$ -/
theorem arrivalFPS_eq {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    arrivalFPS wb wf k =
      wb • evenPart (arrivalFPS wb wf k) +
        wf • (PowerSeries.X * oddFilter (substPow 3 (arrivalFPS wb wf k))) +
        (PowerSeries.X : PowerSeries ℂ) ^ (k : ℕ) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, map_add, coeff_arrivalFPS_zero, PowerSeries.coeff_smul, coeff_evenPart,
      mul_zero, coeff_arrivalFPS_zero, smul_eq_mul, mul_zero, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_X_mul, smul_eq_mul, mul_zero, PowerSeries.coeff_X_pow,
      ite_eq_right (Ne.symm (Nat.ne_of_gt k.pos)), add_zero, add_zero]
  | succ m =>
    rw [map_add, map_add, coeff_arrivalFPS_succ, PowerSeries.coeff_smul, coeff_evenPart,
      PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul, coeff_oddFilter,
      coeff_substPow_of_pos (by omega), PowerSeries.coeff_X_pow, smul_eq_mul, smul_eq_mul]
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, coeff_arrivalFPS_succ]
    have h2eq : Nat.succPNat (2 * m + 1) = (2 : ℕ+) * Nat.succPNat m := by
      apply PNat.eq
      change (2 * m + 1) + 1 = 2 * (m + 1)
      omega
    rw [h2eq, weightedArrival_eq_recurrence hw k (Nat.succPNat m)]
    have hdelta :
        (if Nat.succPNat m = k then (1 : ℂ) else 0) = if m + 1 = (k : ℕ) then 1 else 0 := by
      by_cases hNk : Nat.succPNat m = k
      · have hm1 : m + 1 = (k : ℕ) := congrArg PNat.val hNk
        rw [ite_eq_left hNk, ite_eq_left hm1]
      · have hm1 : m + 1 ≠ (k : ℕ) := fun h ↦ hNk (PNat.eq h)
        rw [ite_eq_right hNk, ite_eq_right hm1]
    rw [hdelta]
    have htail :
        (if HasOddThirdPred (Nat.succPNat m) then
          wf * weightedArrival wb wf k (oddThirdPred (Nat.succPNat m)) else 0) =
          wf * if Odd m then
            if 3 ∣ m then PowerSeries.coeff (m / 3) (arrivalFPS wb wf k) else 0
          else 0 := by
      by_cases hpred : HasOddThirdPred (Nat.succPNat m)
      · have hcond : Odd m ∧ 3 ∣ m := (odd_and_three_dvd_iff_hasOddThirdPred m).mpr hpred
        rw [ite_eq_left hpred, ite_eq_left hcond.1, ite_eq_left hcond.2]
        have hm_pos : 0 < m / 3 := by
          obtain ⟨r, hr⟩ := hcond.1
          obtain ⟨q, hq⟩ := hcond.2
          omega
        have hsucc_eq : m / 3 = (m / 3 - 1) + 1 := by omega
        rw [hsucc_eq, coeff_arrivalFPS_succ]
        congr 2
        apply PNat.eq
        rw [val_oddThirdPred_of_hasOddThirdPred hpred]
        simp only [Nat.succPNat_coe]
        omega
      · have hnot : ¬ (Odd m ∧ 3 ∣ m) := fun hc ↦
          hpred ((odd_and_three_dvd_iff_hasOddThirdPred m).mp hc)
        rw [ite_eq_right hpred]
        by_cases hm_odd : Odd m
        · have hnot3 : ¬ 3 ∣ m := fun h3 ↦ hnot ⟨hm_odd, h3⟩
          rw [ite_eq_left hm_odd, ite_eq_right hnot3, mul_zero]
        · rw [ite_eq_right hm_odd, mul_zero]
    rw [htail]
    ring

/-- **Eq. (9)**: Substituting $X \mapsto X^2$ into Eq. (8) and multiplying by
$2$ yields the polynomial-argument functional equation
$$2 A_k(X^2) = w_b (A_k(X) + A_k(-X)) + w_f X^2 (A_k(X^6) - A_k(-X^6)) + 2 X^{2k}.$$ -/
theorem arrivalFPS_square_eq {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    (2 : ℂ) • substPow 2 (arrivalFPS wb wf k) =
      wb • (arrivalFPS wb wf k + substNegX (arrivalFPS wb wf k)) +
        wf • (PowerSeries.X ^ 2 * substPow 6
          (arrivalFPS wb wf k - substNegX (arrivalFPS wb wf k))) +
        (2 : ℂ) • (PowerSeries.X : PowerSeries ℂ) ^ (2 * (k : ℕ)) := by
  have h0 := congrArg (fun f ↦ (2 : ℂ) • substPow 2 f) (arrivalFPS_eq hw k)
  rw [substPow_two_add, substPow_two_add, substPow_two_smul, substPow_two_smul,
    substPow_two_X_pow, smul_add, smul_add] at h0
  rw [h0]
  congr 1
  congr 1
  · rw [smul_comm (2 : ℂ) wb, two_smul_substPow_two_evenPart]
  · rw [substPow_two_X_mul_oddFilter_substPow_three, smul_comm (2 : ℂ) wf, ← mul_smul_comm]
    congr 2
    ext n
    rw [PowerSeries.coeff_smul, coeff_substPow_of_pos (by omega),
      coeff_substPow_of_pos (by omega), smul_eq_mul, ← two_smul_oddFilter,
      PowerSeries.coeff_smul, smul_eq_mul]
    split_ifs <;> ring

/-- **Conjecture 4 (`\label{conj:arrival_fps}`, formal power series form)**: For any strictly
positive real weights `wb, wf > 0` with `wb + wf < 1`, non-vanishing of the linear coefficient
`PowerSeries.coeff 1 (arrivalFPS wb wf k)` for all `k : ℕ+` is equivalent to the Collatz
conjecture (`NumberTheory.CollatzConjecture`). -/
theorem arrivalFPSCoeff_one_ne_zero_iff_collatzConjecture {wb wf : ℝ} (hwb : 0 < wb)
    (hwf : 0 < wf) (hw : wb + wf < 1) :
    (∀ k : ℕ+, PowerSeries.coeff 1 (arrivalFPS (wb : ℂ) (wf : ℂ) k) ≠ 0) ↔
      NumberTheory.CollatzConjecture := by
  have hcoeff : ∀ k : ℕ+,
      PowerSeries.coeff 1 (arrivalFPS (wb : ℂ) (wf : ℂ) k) =
        weightedArrival (wb : ℂ) (wf : ℂ) k 1 := fun k ↦
    coeff_arrivalFPS_succ (wb : ℂ) (wf : ℂ) k 0
  simp_rw [hcoeff]
  exact weightedArrival_one_ne_zero_iff_collatzConjecture hwb hwf hw

/-! ### 3. Generalized Collatz Generating Series (Eq. 4) -/

/-- Trajectory step weight $W_{k,i}^{(h)}(w_b, w_f)$ for the generalized map $T_{h,+}$
(`genCollatzStep h true`). -/
def genOrbitWeight (h : ℕ) (wb wf : ℂ) (k : ℕ+) : ℕ → ℂ
  | 0 => 1
  | i + 1 =>
      (if Even (((genCollatzStep h true)^[i] k : ℕ+) : ℕ) then wb else wf) *
        genOrbitWeight h wb wf k i

private lemma norm_genOrbitWeight_le (h : ℕ) (wb wf : ℂ) (k : ℕ+) (i : ℕ) :
    ‖genOrbitWeight h wb wf k i‖ ≤ (‖wb‖ + ‖wf‖) ^ i := by
  induction i with
  | zero => simp [genOrbitWeight]
  | succ i ih =>
    simp only [genOrbitWeight, norm_mul, pow_succ']
    have hstep : ‖if Even (((genCollatzStep h true)^[i] k : ℕ+) : ℕ) then wb else wf‖ ≤
        ‖wb‖ + ‖wf‖ := by
      split_ifs <;> linarith [norm_nonneg wb, norm_nonneg wf]
    exact mul_le_mul hstep ih (norm_nonneg _) (add_nonneg (norm_nonneg wb) (norm_nonneg wf))

/-- Weighted arrival sequence $a_{k,n}^{(h)}(w_b, w_f)$ for the generalized map $T_{h,+}$
(`genCollatzStep h true`). -/
noncomputable def genWeightedArrival (h : ℕ) (wb wf : ℂ) (k n : ℕ+) : ℂ :=
  ∑' i : ℕ, if (genCollatzStep h true)^[i] k = n then genOrbitWeight h wb wf k i else 0

private lemma summable_genWeightedArrival_term {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1)
    (h : ℕ) (k n : ℕ+) :
    Summable (fun i : ℕ ↦
      if (genCollatzStep h true)^[i] k = n then genOrbitWeight h wb wf k i else 0) := by
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ (‖wb‖ + ‖wf‖) ^ i) ?_ ?_
  · exact summable_geometric_of_lt_one (add_nonneg (norm_nonneg wb) (norm_nonneg wf)) hw
  · intro i
    split_ifs
    · exact norm_genOrbitWeight_le h wb wf k i
    · rw [norm_zero]
      exact pow_nonneg (add_nonneg (norm_nonneg wb) (norm_nonneg wf)) i

private lemma genCollatzStep_true_of_even {h : ℕ} {m : ℕ+} (hev : Even (m : ℕ)) :
    ((genCollatzStep h true m : ℕ+) : ℕ) = (m : ℕ) / 2 := by
  simp [genCollatzStep_def, hev]

private lemma genCollatzStep_true_of_odd {h : ℕ} {m : ℕ+} (hnot : ¬ Even (m : ℕ)) :
    ((genCollatzStep h true m : ℕ+) : ℕ) = h * (m : ℕ) + 1 := by
  simp [genCollatzStep_def, hnot]

private lemma genCollatzStep_eq_iff {h : ℕ} (hh_odd : Odd h) (m n : ℕ+) :
    genCollatzStep h true m = n ↔
      m = 2 * n ∨ (h ∣ ((n : ℕ) - 1) ∧ Odd (((n : ℕ) - 1) / h) ∧
        (m : ℕ) = ((n : ℕ) - 1) / h) := by
  have hh_pos : 0 < h := Odd.pos hh_odd
  constructor
  · intro heq
    by_cases hev : Even (m : ℕ)
    · left
      have hval : ((genCollatzStep h true m : ℕ+) : ℕ) = (n : ℕ) := congrArg PNat.val heq
      rw [genCollatzStep_true_of_even hev] at hval
      obtain ⟨q, hq⟩ := hev
      apply PNat.eq
      simp only [PNat.mul_coe, PNat.val_ofNat]
      omega
    · right
      have hodd : Odd (m : ℕ) := Nat.not_even_iff_odd.mp hev
      have hval : ((genCollatzStep h true m : ℕ+) : ℕ) = (n : ℕ) := congrArg PNat.val heq
      rw [genCollatzStep_true_of_odd hev] at hval
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      have hsub_eq : (n : ℕ) - 1 = h * (m : ℕ) := by omega
      have hdvd : h ∣ ((n : ℕ) - 1) := ⟨(m : ℕ), hsub_eq⟩
      have hdiv : ((n : ℕ) - 1) / h = (m : ℕ) := by
        rw [hsub_eq, Nat.mul_div_cancel_left _ hh_pos]
      exact ⟨hdvd, hdiv ▸ hodd, hdiv.symm⟩
  · rintro (rfl | ⟨hdvd, hodd, hmval⟩)
    · have hev : Even ((2 * n : ℕ+) : ℕ) := ⟨(n : ℕ), by simp [two_mul]⟩
      apply PNat.eq
      rw [genCollatzStep_true_of_even hev]
      simp only [PNat.mul_coe, PNat.val_ofNat]
      omega
    · have hm_odd : Odd (m : ℕ) := hmval ▸ hodd
      have hnot : ¬ Even (m : ℕ) := Nat.not_even_iff_odd.mpr hm_odd
      apply PNat.eq
      rw [genCollatzStep_true_of_odd hnot]
      obtain ⟨q, hq⟩ := hdvd
      have hn1 : 1 ≤ (n : ℕ) := n.pos
      have hm_eq_q : (m : ℕ) = q := by
        rw [hmval, hq, Nat.mul_div_cancel_left _ hh_pos]
      rw [hm_eq_q, ← hq]
      omega

/-- Formal power series $A_k^{(h)}(X) := \sum_{n \ge 1} a_{k,n}^{(h)}(w_b, w_f) X^n$ for the
generalized Collatz map $T_{h,+}$ with odd $h \ge 1$. -/
noncomputable def genArrivalFPS (h : ℕ) (wb wf : ℂ) (k : ℕ+) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦
    if hn : n = 0 then 0 else genWeightedArrival h wb wf k ⟨n, Nat.pos_of_ne_zero hn⟩

private lemma div_pos_of_odd_and_dvd {h m : ℕ} (hh : Odd h) (hm : Odd m) (hdvd : h ∣ m) :
    0 < m / h := by
  have hh_pos : 0 < h := Odd.pos hh
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_div_cancel_left _ hh_pos]
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · rw [mul_zero] at hq
    subst hq
    exact absurd hm (by decide)
  · exact hqpos

private def oddDivPNat (h m : ℕ) : ℕ+ :=
  if hp : 0 < m / h then ⟨m / h, hp⟩ else 1

private lemma oddDivPNat_of_pos {h m : ℕ} (hp : 0 < m / h) :
    oddDivPNat h m = ⟨m / h, hp⟩ :=
  dite_eq_left hp

/-- **Generalized functional equation (Eq. 4 `\label{eq:generalization}` & line 297)**:
For any odd $h \ge 1$ and weights `‖wb‖ + ‖wf‖ < 1`, the generating series $A_k^{(h)}$ of $T_{h,+}$
satisfies
$$A_k^{(h)}(X) = w_b \, \mathrm{evenPart}(A_k^{(h)}) +
  w_f \, X \cdot \mathrm{oddFilter}(A_k^{(h)}(X^h)) + X^k.$$ -/
theorem genArrivalFPS_eq {h : ℕ} (hh_odd : Odd h) {wb wf : ℂ} (hw : ‖wb‖ + ‖wf‖ < 1) (k : ℕ+) :
    genArrivalFPS h wb wf k =
      wb • evenPart (genArrivalFPS h wb wf k) +
        wf • (PowerSeries.X * oddFilter (substPow h (genArrivalFPS h wb wf k))) +
        (PowerSeries.X : PowerSeries ℂ) ^ (k : ℕ) := by
  have hh_pos : 0 < h := Odd.pos hh_odd
  ext n
  cases n with
  | zero =>
    rw [genArrivalFPS, PowerSeries.coeff_mk, dite_eq_left rfl, map_add, map_add,
      PowerSeries.coeff_smul, coeff_evenPart, PowerSeries.coeff_mk, dite_eq_left rfl,
      smul_eq_mul, mul_zero, PowerSeries.coeff_smul, PowerSeries.coeff_zero_X_mul,
      smul_eq_mul, mul_zero, PowerSeries.coeff_X_pow,
      ite_eq_right (Ne.symm (Nat.ne_of_gt k.pos)), add_zero, add_zero]
  | succ m =>
    rw [genArrivalFPS, PowerSeries.coeff_mk, dite_eq_right (Nat.succ_ne_zero m),
      map_add, map_add, PowerSeries.coeff_smul, coeff_evenPart, PowerSeries.coeff_mk,
      dite_eq_right (by omega), PowerSeries.coeff_smul, PowerSeries.coeff_succ_X_mul,
      coeff_oddFilter, coeff_substPow_of_pos hh_pos, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow, smul_eq_mul, smul_eq_mul]
    let N : ℕ+ := Nat.succPNat m
    have hmeq : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) = N := rfl
    have h2eq : (⟨2 * (m + 1), by omega⟩ : ℕ+) = (2 : ℕ+) * N := by
      apply PNat.eq
      change 2 * (m + 1) = 2 * (m + 1)
      rfl
    rw [hmeq, h2eq]
    unfold genWeightedArrival
    rw [(summable_genWeightedArrival_term hw h k N).tsum_eq_zero_add]
    have h0 : (if (genCollatzStep h true)^[0] k = N then genOrbitWeight h wb wf k 0 else 0) =
        if m + 1 = (k : ℕ) then 1 else 0 := by
      simp only [Function.iterate_zero_apply, genOrbitWeight]
      by_cases hkN : k = N
      · have hm1 : m + 1 = (k : ℕ) := (congrArg PNat.val hkN).symm
        simp [hkN, hm1]
      · have hm1 : m + 1 ≠ (k : ℕ) := fun eq1 ↦ hkN (PNat.eq eq1.symm)
        simp [hkN, hm1]
    rw [h0]
    have hsplit :
        (fun j : ℕ ↦
          if (genCollatzStep h true)^[j + 1] k = N then
            genOrbitWeight h wb wf k (j + 1)
          else 0) =
        fun j : ℕ ↦
          wb * (if (genCollatzStep h true)^[j] k = (2 : ℕ+) * N then
            genOrbitWeight h wb wf k j else 0) +
          if Odd m ∧ h ∣ m then
            wf * (if (genCollatzStep h true)^[j] k = oddDivPNat h m then
              genOrbitWeight h wb wf k j else 0)
          else 0 := by
      ext j
      simp only [Function.iterate_succ_apply', genCollatzStep_eq_iff hh_odd]
      by_cases h2 : (genCollatzStep h true)^[j] k = (2 : ℕ+) * N
      · have hev : Even (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) := by
          rw [h2]; exact ⟨(N : ℕ), by simp [two_mul]⟩
        have hnot_odd : ¬ (h ∣ ((N : ℕ) - 1) ∧ Odd (((N : ℕ) - 1) / h) ∧
            (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) = ((N : ℕ) - 1) / h) := by
          rintro ⟨_, hodd_div, hmval⟩
          rw [h2] at hmval
          obtain ⟨q, hq⟩ := hodd_div
          simp only [PNat.mul_coe, PNat.val_ofNat] at hmval
          omega
        rw [ite_eq_left (Or.inl h2), genOrbitWeight, ite_eq_left hev, ite_eq_left h2]
        by_cases hcond : Odd m ∧ h ∣ m
        · have hp : 0 < m / h := div_pos_of_odd_and_dvd hh_odd hcond.1 hcond.2
          have hne_pred : (genCollatzStep h true)^[j] k ≠ oddDivPNat h m := by
            intro heq
            rw [oddDivPNat_of_pos hp] at heq
            have hval := congrArg PNat.val heq
            rw [h2] at hval
            change 2 * (m + 1) = m / h at hval
            have hle := Nat.div_le_self m h
            omega
          rw [ite_eq_left hcond, ite_eq_right hne_pred, mul_zero, add_zero]
        · rw [ite_eq_right hcond, add_zero]
      · by_cases hcond : Odd m ∧ h ∣ m
        · have hp : 0 < m / h := div_pos_of_odd_and_dvd hh_odd hcond.1 hcond.2
          have hdvdN : h ∣ ((N : ℕ) - 1) := hcond.2
          have hoddN : Odd (((N : ℕ) - 1) / h) := by
            obtain ⟨q, hq⟩ := hcond.2
            have hsub : ((N : ℕ) - 1) / h = q := by
              change m / h = q
              rw [hq, Nat.mul_div_cancel_left _ hh_pos]
            rw [hsub]
            have hm_odd := hcond.1
            rw [hq] at hm_odd
            rcases Nat.even_or_odd q with hev_q | ho_q
            · exfalso
              obtain ⟨a, ha⟩ := hh_odd
              obtain ⟨b, hb⟩ := hev_q
              obtain ⟨c, hc⟩ := hm_odd
              rw [ha, hb] at hc
              ring_nf at hc
              omega
            · exact ho_q
          by_cases hP : (genCollatzStep h true)^[j] k = oddDivPNat h m
          · have hmval : (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) = ((N : ℕ) - 1) / h := by
              rw [hP, oddDivPNat_of_pos hp]
              rfl
            have hnot_ev : ¬ Even (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) := by
              rw [hmval]; exact Nat.not_even_iff_odd.mpr hoddN
            rw [ite_eq_left (Or.inr ⟨hdvdN, hoddN, hmval⟩), genOrbitWeight,
              ite_eq_right hnot_ev, ite_eq_right h2, mul_zero, zero_add,
              ite_eq_left hcond, ite_eq_left hP]
          · have hnot_rhs : ¬ ((genCollatzStep h true)^[j] k = (2 : ℕ+) * N ∨
                h ∣ ((N : ℕ) - 1) ∧ Odd (((N : ℕ) - 1) / h) ∧
                (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) = ((N : ℕ) - 1) / h) := by
              rintro (h2' | ⟨_, _, hmval⟩)
              · exact h2 h2'
              · apply hP
                rw [oddDivPNat_of_pos hp]
                exact PNat.eq hmval
            rw [ite_eq_right hnot_rhs, ite_eq_right h2, mul_zero, zero_add,
              ite_eq_left hcond, ite_eq_right hP, mul_zero]
        · have hnot_rhs : ¬ ((genCollatzStep h true)^[j] k = (2 : ℕ+) * N ∨
              h ∣ ((N : ℕ) - 1) ∧ Odd (((N : ℕ) - 1) / h) ∧
              (((genCollatzStep h true)^[j] k : ℕ+) : ℕ) = ((N : ℕ) - 1) / h) := by
            rintro (h2' | ⟨hdvdN, hoddN, _⟩)
            · exact h2 h2'
            · apply hcond
              refine ⟨?_, hdvdN⟩
              obtain ⟨q, hq⟩ := hdvdN
              change m = h * q at hq
              have hsub : ((N : ℕ) - 1) / h = q := by
                change m / h = q
                rw [hq, Nat.mul_div_cancel_left _ hh_pos]
              rw [hsub] at hoddN
              obtain ⟨a, ha⟩ := hh_odd
              obtain ⟨b, hb⟩ := hoddN
              rw [ha, hb] at hq
              exact ⟨a * (2 * b + 1) + b, by ring_nf at hq ⊢; exact hq⟩
          rw [ite_eq_right hnot_rhs, ite_eq_right h2, mul_zero, zero_add, ite_eq_right hcond]
    have hs2 : Summable (fun j : ℕ ↦
        wb * (if (genCollatzStep h true)^[j] k = (2 : ℕ+) * N then
          genOrbitWeight h wb wf k j else 0)) :=
      (summable_genWeightedArrival_term hw h k ((2 : ℕ+) * N)).mul_left wb
    have hs3 : Summable (fun j : ℕ ↦
        if Odd m ∧ h ∣ m then
          wf * (if (genCollatzStep h true)^[j] k = oddDivPNat h m then
            genOrbitWeight h wb wf k j else 0)
        else 0) := by
      by_cases hcond : Odd m ∧ h ∣ m
      · simp only [ite_eq_left hcond]
        exact (summable_genWeightedArrival_term hw h k (oddDivPNat h m)).mul_left wf
      · simp only [ite_eq_right hcond]
        exact summable_zero
    rw [hsplit, hs2.tsum_add hs3, tsum_mul_left]
    by_cases hcond : Odd m ∧ h ∣ m
    · have hp : 0 < m / h := div_pos_of_odd_and_dvd hh_odd hcond.1 hcond.2
      have hmnz : m / h ≠ 0 := Nat.ne_of_gt hp
      rw [oddDivPNat_of_pos hp]
      simp only [ite_eq_left hcond, ite_eq_left hcond.1, ite_eq_left hcond.2,
        dite_eq_right hmnz, tsum_mul_left]
      ring
    · by_cases hm_odd : Odd m
      · have hnot_dvd : ¬ h ∣ m := fun hd ↦ hcond ⟨hm_odd, hd⟩
        simp only [ite_eq_right hcond, ite_eq_left hm_odd, ite_eq_right hnot_dvd,
          tsum_zero, mul_zero]
        ring
      · simp only [ite_eq_right hcond, ite_eq_right hm_odd, tsum_zero, mul_zero]
        ring

end Papers.arxiv_2305_10117
