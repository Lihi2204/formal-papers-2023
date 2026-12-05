module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13317.GraphDefs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas

/-!
# $k$-Fibonacci Generating Function and Order of Generalized Pell Graphs

This module provides the generating function of the $k$-Fibonacci numbers $F_{n,k}$ (via
`LinearRecurrence.kFib`, including `kFib_two_eq_pell`) and the vertex count $|V(\Pi_{n,k})| =
F_{n+1,k}$ for
`arXiv:2307.13317v2`, re-exporting `Papers.«arxiv-2307.13317».GraphDefs` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 1. $k$-Fibonacci Numbers and Their Generating Function -/

/-- Specialization of `LinearRecurrence.kFib` at `k = 2` to the two-sided Pell sequence
`Int.pell`. -/
theorem kFib_two_eq_pell_int (n : ℕ) : LinearRecurrence.kFib (2 : ℤ) n = Int.pell n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.kFib_add_two, ih0, ih1, Int.pell_natCast, Int.pell_natCast,
      Int.pell_natCast]
    norm_cast

/-- Specialization of `(LinearRecurrence.kFib (2 : ℤ) n).toNat` to `Nat.pell n`. -/
private lemma kFib_two_eq_pell (n : ℕ) : (LinearRecurrence.kFib (2 : ℤ) n).toNat = Nat.pell n := by
  rw [kFib_two_eq_pell_int, Int.pell_natCast, Int.toNat_natCast]

/-- The formal generating function $\sum_{n \ge 0} F_{n,k} t^n$ in `PowerSeries ℤ`. -/
noncomputable def kFibGF (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => LinearRecurrence.kFib (k : ℤ) n

theorem kFibGF_def (k : ℕ) :
    kFibGF k = PowerSeries.mk fun n => LinearRecurrence.kFib (k : ℤ) n := by
  unfold kFibGF; rfl

@[simp] theorem coeff_kFibGF (k n : ℕ) :
    PowerSeries.coeff n (kFibGF k) = LinearRecurrence.kFib (k : ℤ) n := by
  simp [kFibGF_def]

/-- Generating function identity `(1 - k t - t^2) * F(t) = t` (Eq. (2)). -/
theorem kFibGF_mul_denom (k : ℕ) :
    (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kFibGF k =
      PowerSeries.X := by
  ext n
  have h1 : PowerSeries.coeff n
      ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kFibGF k) =
      PowerSeries.coeff n (kFibGF k) -
        PowerSeries.coeff n (PowerSeries.C (k : ℤ) * (PowerSeries.X * kFibGF k)) -
        PowerSeries.coeff n (PowerSeries.X ^ 2 * kFibGF k) := by
    have hmul :
        (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kFibGF k =
        kFibGF k - PowerSeries.C (k : ℤ) * (PowerSeries.X * kFibGF k) -
          PowerSeries.X ^ 2 * kFibGF k := by ring
    rw [hmul, map_sub, map_sub]
  rw [h1]
  match n with
  | 0 =>
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * kFibGF k) = 0 := by
      simp [PowerSeries.coeff_zero_X_mul]
    have hX20 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * kFibGF k) = 0 := by
      rw [sq, mul_assoc]; simp [PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_C_mul, hX0, hX20]
    simp
  | 1 =>
    have hX21 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * kFibGF k) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]; simp [PowerSeries.coeff_zero_X_mul]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX21]
    simp
  | m + 2 =>
    have hX2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * kFibGF k) =
        PowerSeries.coeff m (kFibGF k) := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    rw [hX2, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    simp [LinearRecurrence.kFib_add_two]

/-- The denominator `1 - k t - t^2` is a unit in `ℤ⟦t⟧`. -/
theorem isUnit_kFibDenom (k : ℕ) :
    IsUnit (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Generating function identity $F(t) = t (1 - k t - t^2)^{-1}$ in `ℤ⟦t⟧` (Eq. (2)). -/
theorem kFibGF_eq (k : ℕ) :
    kFibGF k =
      PowerSeries.X *
        Ring.inverse (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) := by
  have hu := isUnit_kFibDenom k
  apply hu.mul_left_cancel
  calc
    (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) * kFibGF k
      = PowerSeries.X := kFibGF_mul_denom k
    _ = ((1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) *
          Ring.inverse (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2)) *
          PowerSeries.X := by rw [Ring.mul_inverse_cancel _ hu, one_mul]
    _ = (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2) *
          (PowerSeries.X *
            Ring.inverse
              (1 - PowerSeries.C (k : ℤ) * PowerSeries.X - PowerSeries.X ^ 2)) := by
      ring


/-! ### 2. Vertex Count $|\mathcal{F}_{n,k}| = F_{n+1,k}$ -/

/-- The number of generalized Pell strings of length $n$ is $F_{n+1,k}$ (in `ℤ`). -/
theorem card_kPellString_int (n k : ℕ) :
    (Fintype.card (KPellString n k) : ℤ) = LinearRecurrence.kFib (k : ℤ) (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [Fintype.card_congr (kPellStringZeroEquiv k)]
      simp
    | 1 =>
      rw [Fintype.card_congr (kPellStringOneEquiv k), Fintype.card_fin,
        show (1 + 1 : ℕ) = 2 from rfl, LinearRecurrence.kFib_two]
    | m + 2 =>
      rw [Fintype.card_congr (kPellStringDecompEquiv m k), Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin]
      push_cast
      rw [ih (m + 1) (by omega), ih m (by omega)]
      exact (LinearRecurrence.kFib_add_two (k : ℤ) (m + 1)).symm

/-- The number of generalized Pell strings of length $n$ is $F_{n+1,k}$ (in `ℕ`). -/
theorem card_kPellString (n k : ℕ) :
    Fintype.card (KPellString n k) = (LinearRecurrence.kFib (k : ℤ) (n + 1)).toNat := by
  exact Int.ofNat.inj (by
    simpa [Int.toNat_of_nonneg (LinearRecurrence.kFib_nonneg (Int.natCast_nonneg k) (n + 1))]
      using card_kPellString_int n k)


end Papers.arxiv_2307_13317
