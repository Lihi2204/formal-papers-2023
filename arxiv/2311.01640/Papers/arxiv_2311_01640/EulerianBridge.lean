module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01640.ElemSymRange
public import Papers.arxiv_2311_01640.FactorPolynomials

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Mixed Eulerian Simplicial Basis and Elementary Symmetric Bridges

Mixed Eulerian coefficients `eulerianMixedCoeff` expanding `(X + 1)^(m - 1) * X^(k - m)` in the
simplicial binomial basis `Ring.choose (X + C (k - 1 - c)) (k - 1)`, together with the monomial
basis expansions `varphiPoly_eq_sum_elemSymRange` and `psiPoly_eq_sum_elemSymRange` reducing
Ehrhart positivity of panhandle matroids and stressed-hyperplane relaxations to the enumerative
formulas of Danai Deligeorgaki, Daniel McGinnis, and Andrés R. Vindas-Meléndez, *"Ehrhart Bounds
for Panhandle and Paving Matroids through Enumeration of Chain Forests"* (`arXiv:2311.01640v3`),
proved under standard Lean axioms.

## Main declarations

- `eulerianMixedCoeff`, `eulerianMixedCoeff_def`, `one_le_eulerianMixedCoeff_sub`,
  `poly_shift_pow_eq_sum_choose`.
- `varphiPoly_eq_sum_elemSymRange`, `psiPoly_eq_sum_elemSymRange`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Reduction from `\label{conj:main}` (lines 220–225) to `\label{thm:PosMain}` (lines 232–234):
  `eulerianMixedCoeff`, `one_le_eulerianMixedCoeff_sub`, `poly_shift_pow_eq_sum_choose`,
  `varphiPoly_eq_sum_elemSymRange`.
- Reduction from `\label{thm:Uppermain}` (lines 1472–1479) to `\label{obs}` (lines 1423–1432) and
  `\label{thm:UpperBound}` (lines 252–257): `psiPoly_eq_sum_elemSymRange`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_01640

/-- Explicit nonnegative coefficients `eulerianMixedCoeff m k c` expanding the mixed shifted
monomial `(X + 1) ^ (m - 1) * X ^ (k - m)` in the simplicial basis
`Ring.choose (X + (k - 1 - c)) (k - 1)` for `c ∈ Finset.range k`. -/
def eulerianMixedCoeff : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 0
  | _, 1, 0 => 1
  | _, 1, _ + 1 => 0
  | m, n + 2, 0 =>
      if m ≤ n + 1 then 0 else eulerianMixedCoeff (n + 1) (n + 1) 0
  | m, n + 2, c + 1 =>
      if m ≤ n + 1 then
        (c + 1) * eulerianMixedCoeff m (n + 1) (c + 1) +
          (n + 1 - c) * eulerianMixedCoeff m (n + 1) c
      else
        (c + 2) * eulerianMixedCoeff (n + 1) (n + 1) (c + 1) +
          (n - c) * eulerianMixedCoeff (n + 1) (n + 1) c

/-- Definitional unfolding of `eulerianMixedCoeff`. -/
theorem eulerianMixedCoeff_def (m k c : ℕ) :
    eulerianMixedCoeff m k c =
      match m, k, c with
      | _, 0, _ => 0
      | _, 1, 0 => 1
      | _, 1, _ + 1 => 0
      | m, n + 2, 0 =>
          if m ≤ n + 1 then 0 else eulerianMixedCoeff (n + 1) (n + 1) 0
      | m, n + 2, c + 1 =>
          if m ≤ n + 1 then
            (c + 1) * eulerianMixedCoeff m (n + 1) (c + 1) +
              (n + 1 - c) * eulerianMixedCoeff m (n + 1) c
          else
            (c + 2) * eulerianMixedCoeff (n + 1) (n + 1) (c + 1) +
              (n - c) * eulerianMixedCoeff (n + 1) (n + 1) c := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => cases c <;> rfl
    | succ n => cases c <;> rfl

@[simp, grind =]
theorem eulerianMixedCoeff_zero_middle (m c : ℕ) : eulerianMixedCoeff m 0 c = 0 := by rfl

@[simp, grind =]
theorem eulerianMixedCoeff_one_zero (m : ℕ) : eulerianMixedCoeff m 1 0 = 1 := by rfl

@[simp, grind =]
theorem eulerianMixedCoeff_one_succ (m c : ℕ) : eulerianMixedCoeff m 1 (c + 1) = 0 := by rfl

private lemma eulerianMixedCoeff_eq_zero_of_le {m k c : ℕ} (hk : 1 ≤ k) (hc : k ≤ c) :
    eulerianMixedCoeff m k c = 0 := by
  induction k generalizing m c with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => cases c with | zero => omega | succ _ => rfl
    | succ n =>
      cases c with
      | zero => omega
      | succ c =>
        rw [eulerianMixedCoeff_def]; dsimp only
        have hc1 : n + 1 ≤ c := by omega
        have h1 : eulerianMixedCoeff m (n + 1) (c + 1) = 0 := ih (by omega) (by omega)
        have h2 : eulerianMixedCoeff (n + 1) (n + 1) (c + 1) = 0 := ih (by omega) (by omega)
        split_ifs
        · rw [h1, mul_zero, zero_add]
          rcases eq_or_lt_of_le hc1 with rfl | hlt
          · simp
          · rw [ih (by omega) (by omega), mul_zero]
        · rw [h2, mul_zero, zero_add, Nat.sub_eq_zero_of_le (by omega), zero_mul]

/-- Positivity of the diagonal-offset coefficient `eulerianMixedCoeff m k (k - m)` for
`1 ≤ m ≤ k`. -/
theorem one_le_eulerianMixedCoeff_sub {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    1 ≤ eulerianMixedCoeff m k (k - m) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain rfl : m = 1 := by omega
      simp
    | succ n =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · rw [Nat.sub_self, eulerianMixedCoeff_def]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        simpa using ih (m := n + 1) (by omega) le_rfl
      · have hle : m ≤ n + 1 := Nat.lt_succ_iff.mp hlt
        rw [show n + 2 - m = (n + 1 - m) + 1 by omega, eulerianMixedCoeff_def]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        have hprod : 1 ≤ (n + 1 - (n + 1 - m)) * eulerianMixedCoeff m (n + 1) (n + 1 - m) :=
          Nat.mul_pos (by omega) (ih hm hle)
        omega

attribute [local instance] BinomialRing.toHasUniqueDiv in
private lemma X_mul_ringChoose_shift {n c : ℕ} (hc : c ≤ n) :
    Polynomial.X * Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) n =
      Polynomial.C ((c : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ)) (n + 1) +
        Polynomial.C ((n + 1 - c : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1) := by
  let y : Polynomial ℝ := Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)
  have hy_succ : Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ) = y + 1 := by
    dsimp only [y]
    rw [show n + 1 - c = (n - c) + 1 by omega, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
      Polynomial.C_1]
    ring
  rw [hy_succ]
  change Polynomial.X * Ring.choose y n =
    Polynomial.C ((c : ℕ) : ℝ) * Ring.choose (y + 1) (n + 1) +
      Polynomial.C ((n + 1 - c : ℕ) : ℝ) * Ring.choose y (n + 1)
  have h1 := ringChoose_succ_left_mul y n
  have h2 := mul_ringChoose_succ y n
  have hlin : ((n + 1 : ℕ) : Polynomial ℝ) * Polynomial.X =
      Polynomial.C ((c : ℕ) : ℝ) * (y + 1) +
        Polynomial.C ((n + 1 - c : ℕ) : ℝ) * (y - (n : Polynomial ℝ)) := by
    dsimp only [y]
    have hcoef1 : ((c : ℕ) : ℝ) + ((n + 1 - c : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show c + (n + 1 - c) = n + 1 by omega)
    have hcoef0 : ((c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) + 1) +
        ((n + 1 - c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) - (n : ℝ)) = 0 := by
      rw [Nat.cast_sub hc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    calc
      ((n + 1 : ℕ) : Polynomial ℝ) * Polynomial.X
          = Polynomial.C (((c : ℕ) : ℝ) + ((n + 1 - c : ℕ) : ℝ)) * Polynomial.X +
              Polynomial.C (((c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) + 1) +
                ((n + 1 - c : ℕ) : ℝ) * (((n - c : ℕ) : ℝ) - (n : ℝ))) := by
            rw [hcoef1, hcoef0, ← Polynomial.C_eq_natCast, map_zero, add_zero]
      _ = _ := by
            simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1,
              Polynomial.C_eq_natCast]
            ring
  apply nsmul_right_injective (Nat.succ_ne_zero n)
  dsimp only
  calc
    (n + 1) • (Polynomial.X * Ring.choose y n)
        = (((n + 1 : ℕ) : Polynomial ℝ) * Polynomial.X) * Ring.choose y n := by
          rw [nsmul_eq_mul, mul_assoc]
    _ = Polynomial.C ((c : ℕ) : ℝ) * ((y + 1) * Ring.choose y n) +
          Polynomial.C ((n + 1 - c : ℕ) : ℝ) * ((y - (n : Polynomial ℝ)) * Ring.choose y n) := by
          rw [hlin]; ring
    _ = (n + 1) • (Polynomial.C ((c : ℕ) : ℝ) * Ring.choose (y + 1) (n + 1) +
          Polynomial.C ((n + 1 - c : ℕ) : ℝ) * Ring.choose y (n + 1)) := by
          rw [← h1, ← h2, nsmul_eq_mul]; ring

private lemma X_add_one_mul_ringChoose_shift {n c : ℕ} (hc : c ≤ n) :
    (Polynomial.X + 1) * Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) n =
      Polynomial.C ((c + 1 : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ)) (n + 1) +
        Polynomial.C ((n - c : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1) := by
  let y : Polynomial ℝ := Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)
  have hy_succ : Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ) = y + 1 := by
    dsimp only [y]
    rw [show n + 1 - c = (n - c) + 1 by omega, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
      Polynomial.C_1]
    ring
  have hX := X_mul_ringChoose_shift hc
  rw [hy_succ] at hX ⊢
  change (Polynomial.X + 1) * Ring.choose y n = _
  calc
    (Polynomial.X + 1) * Ring.choose y n
        = Polynomial.X * Ring.choose y n + Ring.choose y n := by ring
    _ = Polynomial.C ((c : ℕ) : ℝ) * Ring.choose (y + 1) (n + 1) +
          (Polynomial.C ((n - c : ℕ) : ℝ) + 1) * Ring.choose y (n + 1) + Ring.choose y n := by
          rw [hX, show n + 1 - c = (n - c) + 1 by omega, Nat.cast_add, Nat.cast_one,
            Polynomial.C_add, Polynomial.C_1]
    _ = _ := by
          rw [Nat.cast_add, Nat.cast_one, Polynomial.C_add, Polynomial.C_1, Ring.choose_succ_succ]
          ring

private lemma sum_reindex_eulerian {n : ℕ} (e : ℕ → ℕ) (he : e (n + 1) = 0) (a b : ℕ → ℕ) :
    (∑ c ∈ Finset.range (n + 1),
      Polynomial.C ((e c : ℕ) : ℝ) *
        (Polynomial.C ((a c : ℕ) : ℝ) *
            Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ)) (n + 1) +
          Polynomial.C ((b c : ℕ) : ℝ) *
            Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1))) =
    (∑ c ∈ Finset.range (n + 1),
      Polynomial.C (((a (c + 1) * e (c + 1) + b c * e c : ℕ) : ℝ)) *
        Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1)) +
      Polynomial.C (((a 0 * e 0 : ℕ) : ℝ)) *
        Ring.choose (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) (n + 1) := by
  simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' _ n, Nat.sub_zero]
  have hpad :
      (∑ c ∈ Finset.range n,
        Polynomial.C ((e (c + 1) : ℕ) : ℝ) * Polynomial.C ((a (c + 1) : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - (c + 1) : ℕ) : ℝ)) (n + 1)) =
      ∑ c ∈ Finset.range (n + 1),
        Polynomial.C ((e (c + 1) : ℕ) : ℝ) * Polynomial.C ((a (c + 1) : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1) := by
    rw [Finset.sum_range_succ, he]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
  rw [hpad, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_mul, Polynomial.C_add, Polynomial.C_mul]; ring
  · simp only [Nat.cast_mul, Polynomial.C_mul]; ring

/-- Simplicial-basis expansion of `(X + 1) ^ (m - 1) * X ^ (k - m)` into nonnegative multiples
`eulerianMixedCoeff m k c` of `Ring.choose (X + C (k - 1 - c)) (k - 1)` for `1 ≤ m ≤ k`. -/
theorem poly_shift_pow_eq_sum_choose {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    (Polynomial.X + 1 : Polynomial ℝ) ^ (m - 1) * Polynomial.X ^ (k - m) =
      ∑ c ∈ Finset.range k,
        Polynomial.C ((eulerianMixedCoeff m k c : ℕ) : ℝ) *
          Ring.choose (Polynomial.X + Polynomial.C ((k - 1 - c : ℕ) : ℝ)) (k - 1) := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain rfl : m = 1 := by omega
      simp
    | succ n =>
      have hn1 : n + 1 - 1 = n := rfl
      have hn2 : n + 1 + 1 - 1 = n + 1 := rfl
      rcases le_or_gt m (n + 1) with hle | hgt
      · rw [show n + 2 - m = (n + 1 - m) + 1 by omega, pow_succ, ← mul_assoc, ih hm hle,
          Finset.sum_mul]
        simp_rw [hn1, hn2]
        have hstep :
            (∑ c ∈ Finset.range (n + 1),
              Polynomial.C ((eulerianMixedCoeff m (n + 1) c : ℕ) : ℝ) *
                Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) n * Polynomial.X) =
            ∑ c ∈ Finset.range (n + 1),
              Polynomial.C ((eulerianMixedCoeff m (n + 1) c : ℕ) : ℝ) *
                (Polynomial.C ((c : ℕ) : ℝ) *
                    Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ)) (n + 1) +
                  Polynomial.C ((n + 1 - c : ℕ) : ℝ) *
                    Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1)) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [mul_assoc, mul_comm (Ring.choose _ n) Polynomial.X,
              X_mul_ringChoose_shift (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
        rw [hstep, sum_reindex_eulerian _ (eulerianMixedCoeff_eq_zero_of_le (by omega) le_rfl),
          Finset.sum_range_succ' _ (n + 1)]
        have he0 : eulerianMixedCoeff m (n + 2) 0 = 0 := by
          rw [eulerianMixedCoeff_def]; dsimp only
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
        change _ = (∑ c ∈ Finset.range (n + 1),
            Polynomial.C ((eulerianMixedCoeff m (n + 2) (c + 1) : ℕ) : ℝ) *
              Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - (c + 1) : ℕ) : ℝ)) (n + 1)) +
            Polynomial.C ((eulerianMixedCoeff m (n + 2) 0 : ℕ) : ℝ) *
              Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - 0 : ℕ) : ℝ)) (n + 1)
        rw [he0]
        simp only [Nat.cast_zero, map_zero, zero_mul, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have he_succ : eulerianMixedCoeff m (n + 2) (c + 1) =
            (c + 1) * eulerianMixedCoeff m (n + 1) (c + 1) +
              (n + 1 - c) * eulerianMixedCoeff m (n + 1) c := by
          rw [eulerianMixedCoeff_def]; dsimp only
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
        rw [he_succ, Nat.succ_sub_succ_eq_sub]
      · obtain rfl : m = n + 2 := by omega
        simp only [Nat.sub_self, pow_zero, mul_one]
        rw [show n + 2 - 1 = (n + 1 - 1) + 1 by omega, pow_succ]
        have ih_diag := ih (m := n + 1) (by omega) le_rfl
        simp only [Nat.sub_self, pow_zero, mul_one, hn1] at ih_diag
        rw [hn1, ih_diag, Finset.sum_mul]
        have hstep :
            (∑ c ∈ Finset.range (n + 1),
              Polynomial.C ((eulerianMixedCoeff (n + 1) (n + 1) c : ℕ) : ℝ) *
                Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) n *
                  (Polynomial.X + 1)) =
            ∑ c ∈ Finset.range (n + 1),
              Polynomial.C ((eulerianMixedCoeff (n + 1) (n + 1) c : ℕ) : ℝ) *
                (Polynomial.C ((c + 1 : ℕ) : ℝ) *
                    Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - c : ℕ) : ℝ)) (n + 1) +
                  Polynomial.C ((n - c : ℕ) : ℝ) *
                    Ring.choose (Polynomial.X + Polynomial.C ((n - c : ℕ) : ℝ)) (n + 1)) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [mul_assoc, mul_comm (Ring.choose _ n) (Polynomial.X + 1),
              X_add_one_mul_ringChoose_shift (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))]
        rw [hstep, sum_reindex_eulerian _ (eulerianMixedCoeff_eq_zero_of_le (by omega) le_rfl),
          Finset.sum_range_succ' _ (n + 1)]
        have hnot_le : ¬ (n + 2 ≤ n + 1) := by omega
        have he0 : eulerianMixedCoeff (n + 2) (n + 2) 0 = eulerianMixedCoeff (n + 1) (n + 1) 0 := by
          rw [eulerianMixedCoeff_def]; dsimp only
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)
        change _ = (∑ c ∈ Finset.range (n + 1),
            Polynomial.C ((eulerianMixedCoeff (n + 2) (n + 2) (c + 1) : ℕ) : ℝ) *
              Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - (c + 1) : ℕ) : ℝ)) (n + 1)) +
            Polynomial.C ((eulerianMixedCoeff (n + 2) (n + 2) 0 : ℕ) : ℝ) *
              Ring.choose (Polynomial.X + Polynomial.C ((n + 1 - 0 : ℕ) : ℝ)) (n + 1)
        rw [he0, zero_add, one_mul, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have he_succ : eulerianMixedCoeff (n + 2) (n + 2) (c + 1) =
            (c + 2) * eulerianMixedCoeff (n + 1) (n + 1) (c + 1) +
              (n - c) * eulerianMixedCoeff (n + 1) (n + 1) c := by
          rw [eulerianMixedCoeff_def]; dsimp only
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)
        rw [he_succ, Nat.succ_sub_succ_eq_sub]

/-! ### Bridge from `varphiPoly` and `psiPoly` to `elemSymRange` sums -/

private lemma prod_elemSymRange_eq_sum_Icc (s l : ℕ) (hl : l < s) (a₁ b₁ a₂ b₂ : ℤ)
    (y : Polynomial ℝ) :
    (∑ u ∈ Finset.range (s - 1 - l + 1), ∑ v ∈ Finset.range (l + 1),
      ((elemSymRange ((s - 1 - l - u : ℕ) : ℤ) a₁ b₁ : Polynomial ℝ) *
          (y + Polynomial.X) ^ (s - 1 - l - (s - 1 - l - u))) *
        ((elemSymRange ((l - v : ℕ) : ℤ) a₂ b₂ : Polynomial ℝ) * y ^ (l - (l - v)))) =
      ∑ k ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 k,
        Polynomial.C ((elemSymRange ((s : ℤ) - l - m) a₁ b₁ : ℝ) *
          (elemSymRange ((l : ℤ) - ((k : ℤ) - m)) a₂ b₂ : ℝ)) *
        ((y + Polynomial.X) ^ (m - 1) * y ^ (k - m)) := by
  have hsub1 : Finset.range (s - 1 - l + 1) ⊆ Finset.range s := Finset.range_mono (by omega)
  have hsub2 : Finset.range (l + 1) ⊆ Finset.range s := Finset.range_mono (by omega)
  have hext1 :
      (∑ u ∈ Finset.range (s - 1 - l + 1), ∑ v ∈ Finset.range (l + 1),
        ((elemSymRange ((s - 1 - l - u : ℕ) : ℤ) a₁ b₁ : Polynomial ℝ) *
            (y + Polynomial.X) ^ (s - 1 - l - (s - 1 - l - u))) *
          ((elemSymRange ((l - v : ℕ) : ℤ) a₂ b₂ : Polynomial ℝ) * y ^ (l - (l - v)))) =
      ∑ u ∈ Finset.range s, ∑ v ∈ Finset.range s,
        Polynomial.C ((elemSymRange ((s : ℤ) - 1 - l - u) a₁ b₁ : ℝ) *
          (elemSymRange ((l : ℤ) - v) a₂ b₂ : ℝ)) * ((y + Polynomial.X) ^ u * y ^ v) := by
    trans ∑ u ∈ Finset.range (s - 1 - l + 1), ∑ v ∈ Finset.range s,
        Polynomial.C ((elemSymRange ((s : ℤ) - 1 - l - u) a₁ b₁ : ℝ) *
          (elemSymRange ((l : ℤ) - v) a₂ b₂ : ℝ)) * ((y + Polynomial.X) ^ u * y ^ v)
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      refine (Finset.sum_congr rfl fun v hv ↦ ?_).trans (Finset.sum_subset hsub2 fun v _ hvn ↦ ?_)
      · rw [Finset.mem_range] at hv
        rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega), ← Polynomial.C_eq_intCast,
          ← Polynomial.C_eq_intCast, Polynomial.C_mul,
          show (((s - 1 - l - u : ℕ) : ℤ)) = (s : ℤ) - 1 - l - u by omega,
          show (((l - v : ℕ) : ℤ)) = (l : ℤ) - v by omega]
        ring
      · rw [Finset.mem_range] at hvn
        have hneg : (l : ℤ) - (v : ℤ) < 0 := by omega
        rw [elemSymRange_neg hneg, Int.cast_zero, mul_zero, map_zero, zero_mul]
    · refine Finset.sum_subset hsub1 fun u _ hun ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Finset.mem_range] at hun
      have hneg : (s : ℤ) - 1 - (l : ℤ) - (u : ℤ) < 0 := by omega
      rw [elemSymRange_neg hneg, Int.cast_zero, zero_mul, map_zero, zero_mul]
  rw [hext1, ← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2 + 1, p.1 + 1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp hne
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hne ⊢
    have huv : u + v ≤ s - 1 := by
      by_contra hgt
      have hor : (s : ℤ) - 1 - l - u < 0 ∨ (l : ℤ) - v < 0 := by omega
      rcases hor with h1 | h2
      · rw [elemSymRange_neg h1] at hne; simp at hne
      · rw [elemSymRange_neg h2] at hne; simp at hne
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]; dsimp only
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨u₁, v₁⟩ _ _ ⟨u₂, v₂⟩ _ _ heq
    dsimp only at heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hk_eq, hm_eq⟩
    replace hm_eq : u₁ + 1 = u₂ + 1 := eq_of_heq hm_eq
    ext <;> omega
  · rintro ⟨k, m⟩ hkm hne
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hkm
    dsimp only at hkm hne
    rcases hkm with ⟨⟨hk1, hks⟩, ⟨hm1, hmk⟩⟩
    refine ⟨(m - 1, k - m), ?_, ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨by omega, by omega⟩
    · intro hzero; apply hne
      have h1 : (s : ℤ) - 1 - l - ((m - 1 : ℕ) : ℤ) = (s : ℤ) - l - m := by omega
      have h2 : (l : ℤ) - ((k - m : ℕ) : ℤ) = (l : ℤ) - ((k : ℤ) - m) := by omega
      simpa [h1, h2] using hzero
    · have hf_eq : (m - 1) + (k - m) + 1 = k := by omega
      have hs_eq : (m - 1) + 1 = m := by omega
      exact Sigma.ext hf_eq (heq_of_eq hs_eq)
  · rintro ⟨u, v⟩ _ _; dsimp only
    rw [show (s : ℤ) - 1 - l - u = (s : ℤ) - l - ((u + 1 : ℕ) : ℤ) by omega,
      show (l : ℤ) - v = (l : ℤ) - (((u + v + 1 : ℕ) : ℤ) - ((u + 1 : ℕ) : ℤ)) by omega,
      Nat.add_sub_cancel, Nat.add_sub_add_right, add_comm u v, Nat.add_sub_cancel]

private lemma ringChoose_eval_elemSym_eulerian {s r l i : ℕ} (hrs : r ≤ s) (hl : l < s)
    (hi : i ≤ s - r) (a₁ b₁ a₂ b₂ : ℤ) (hb₁a₁ : b₁ - a₁ + 1 = ((s - 1 - l : ℕ) : ℤ))
    (hb₂a₂ : b₂ - a₂ + 1 = (l : ℤ)) :
    Polynomial.C ((((s - 1 - l).factorial * l.factorial : ℕ) : ℝ)) *
      Ring.choose
        (Polynomial.C (b₁ : ℝ) + Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
        (s - 1 - l) *
      Ring.choose
        (Polynomial.C (b₂ : ℝ) + Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X) l =
    ∑ k ∈ Finset.Icc 1 s,
      (∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
        Polynomial.C
          (((eulerianMixedCoeff m k c : ℕ) : ℝ) *
            (elemSymRange ((s : ℤ) - l - m) a₁ b₁ : ℝ) *
            (elemSymRange ((l : ℤ) - ((k : ℤ) - m)) a₂ b₂ : ℝ) *
            (if c ≤ s - r then ((Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℕ) : ℝ)
             else 0))) *
      Polynomial.X ^ (k - 1) := by
  let y : Polynomial ℝ := Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X
  have hy1 : Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X = y + Polynomial.X := by
    dsimp only [y]; rw [Polynomial.C_add, Polynomial.C_1]; ring
  have hf1 := factorial_mul_choose_eq_sum_elemSymRange (R := Polynomial ℝ) hb₁a₁ (y + Polynomial.X)
  have hf2 := factorial_mul_choose_eq_sum_elemSymRange (R := Polynomial ℝ) hb₂a₂ y
  rw [add_comm (y + Polynomial.X), ← Polynomial.C_eq_intCast] at hf1
  rw [add_comm y, ← Polynomial.C_eq_intCast] at hf2
  have hlhs_prod :
      Polynomial.C ((((s - 1 - l).factorial * l.factorial : ℕ) : ℝ)) *
        Ring.choose
          (Polynomial.C (b₁ : ℝ) + Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
          (s - 1 - l) *
        Ring.choose
          (Polynomial.C (b₂ : ℝ) + Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X) l =
      (((s - 1 - l).factorial : Polynomial ℝ) *
          Ring.choose (Polynomial.C (b₁ : ℝ) + (y + Polynomial.X)) (s - 1 - l)) *
        ((l.factorial : Polynomial ℝ) * Ring.choose (Polynomial.C (b₂ : ℝ) + y) l) := by
    rw [hy1, Nat.cast_mul, Polynomial.C_mul, Polynomial.C_eq_natCast, Polynomial.C_eq_natCast]
    dsimp only [y]; ring
  rw [hlhs_prod, hf1, hf2, ← Finset.sum_flip, ← Finset.sum_flip (n := l), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [prod_elemSymRange_eq_sum_Icc s l hl a₁ b₁ a₂ b₂ y]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hy_pow : (y + Polynomial.X) ^ (m - 1) * y ^ (k - m) =
      Polynomial.C ((((s - r - i : ℕ) : ℝ) + 1) ^ (m - 1) * ((s - r - i : ℕ) : ℝ) ^ (k - m)) *
        Polynomial.X ^ (k - 1) := by
    dsimp only [y]
    have hsub_sri : ((s - r - i : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub hi, Nat.cast_sub hrs]
    rw [show Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X + Polynomial.X =
        Polynomial.C (((s - r - i : ℕ) : ℝ) + 1) * Polynomial.X by
          rw [hsub_sri, Polynomial.C_add, Polynomial.C_1]; ring,
      ← hsub_sri, mul_pow, mul_pow]
    calc
      (Polynomial.C (((s - r - i : ℕ) : ℝ) + 1) ^ (m - 1) * Polynomial.X ^ (m - 1)) *
          (Polynomial.C (((s - r - i : ℕ) : ℝ)) ^ (k - m) * Polynomial.X ^ (k - m))
          = (Polynomial.C ((((s - r - i : ℕ) : ℝ) + 1) ^ (m - 1)) *
              Polynomial.C (((s - r - i : ℕ) : ℝ) ^ (k - m))) *
              (Polynomial.X ^ (m - 1) * Polynomial.X ^ (k - m)) := by
            rw [← Polynomial.C_pow, ← Polynomial.C_pow]; ring
      _ = _ := by rw [← Polynomial.C_mul, ← pow_add, show (m - 1) + (k - m) = k - 1 by omega]
  have heval_euler :=
    congrArg (Polynomial.evalRingHom ((s - r - i : ℕ) : ℝ))
      (poly_shift_pow_eq_sum_choose hm.1 hm.2)
  simp only [map_mul, map_pow, map_add, map_one, map_sum, Ring.map_choose,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] at heval_euler
  rw [hy_pow, ← mul_assoc, ← Polynomial.C_mul, heval_euler, Finset.mul_sum, map_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  have hch : Ring.choose (((s - r - i : ℕ) : ℝ) + ((k - 1 - c : ℕ) : ℝ)) (k - 1) =
      if c ≤ s - r then ((Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℕ) : ℝ) else 0 := by
    by_cases hcsr : c ≤ s - r
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h)]
      by_cases hci : c + i ≤ s - r
      · rw [show ((s - r - i : ℕ) : ℝ) + ((k - 1 - c : ℕ) : ℝ) =
            ((k - 1 + (s - r - c) - i : ℕ) : ℝ) by
              exact_mod_cast (show (s - r - i) + (k - 1 - c) = k - 1 + (s - r - c) - i by omega),
          Ring.choose_natCast]
      · rw [← Nat.cast_add, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
          Nat.choose_eq_zero_of_lt (by omega)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcsr), ← Nat.cast_add, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [hch]; congr 2; ring

private lemma bridge_poly_eq_sum_elemSymRange {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (a₁ b₁ : ℕ → ℕ → ℤ) (b₁R : ℕ → ℕ → ℝ)
    (hb₁a₁ : ∀ i l, l < s → b₁ i l - a₁ i l + 1 = ((s - 1 - l : ℕ) : ℤ))
    (hb₁_cast : ∀ i l, ((b₁ i l : ℤ) : ℝ) = b₁R i l) :
    (∑ i ∈ Finset.range (s - r + 1),
      (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
        ∑ l ∈ Finset.range s,
          Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose
              (Polynomial.C (b₁R i l) +
                Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X) (s - 1 - l) *
            Ring.choose
              (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
                Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X) l) =
      ∑ k ∈ Finset.Icc 1 s,
        Polynomial.C
          (∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
            ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
                eulerianMixedCoeff m k c : ℕ) : ℝ) *
              ((if c ≤ s - r then
                  ∑ i ∈ Finset.range (s - r - c + 1),
                    (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
                      elemSymRange ((s : ℤ) - l - m) (a₁ i l) (b₁ i l) *
                      elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
                      (Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℤ)
                else 0 : ℤ) : ℝ)) *
          Polynomial.X ^ (k - 1) := by
  have hs : 1 ≤ s := hr.trans hrs
  have hterm : ∀ i ∈ Finset.range (s - r + 1),
      (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) *
        (∑ l ∈ Finset.range s,
          Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) *
            Ring.choose (Polynomial.C (b₁R i l) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X) (s - 1 - l) *
            Ring.choose (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
              Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X) l) =
      ∑ k ∈ Finset.Icc 1 s,
        (∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
          Polynomial.C (((((n - 2 - l).factorial / (s - 1 - l).factorial) *
              eulerianMixedCoeff m k c : ℕ) : ℝ) *
            ((-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
              (elemSymRange ((s : ℤ) - l - m) (a₁ i l) (b₁ i l) : ℝ) *
              (elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) : ℝ) *
              (if c ≤ s - r then ((Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℕ) : ℝ)
               else 0)))) * Polynomial.X ^ (k - 1) := by
    intro i hi
    have hi_le : i ≤ s - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show (-1 : Polynomial ℝ) ^ i * Polynomial.C ((Nat.choose s i : ℕ) : ℝ) =
        Polynomial.C ((-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ)) by
          rw [Polynomial.C_mul, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow],
      Finset.mul_sum]
    refine (Finset.sum_congr rfl fun l hl ↦ ?_).trans (Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm))
    rw [Finset.mem_range] at hl
    have hdvd : (s - 1 - l).factorial ∣ (n - 2 - l).factorial :=
      Nat.factorial_dvd_factorial (Nat.sub_le_sub_right (by omega) l)
    have hfac_eq : (n - 2 - l).factorial * l.factorial =
        ((n - 2 - l).factorial / (s - 1 - l).factorial) * ((s - 1 - l).factorial * l.factorial) :=
      by rw [← mul_assoc, Nat.div_mul_cancel hdvd]
    have hb₂_c : (((s : ℤ) - 1 - i : ℤ) : ℝ) = (s : ℝ) - 1 - (i : ℝ) := by push_cast; ring
    have hexp := ringChoose_eval_elemSym_eulerian hrs
      (lt_of_le_of_lt (Nat.le_sub_one_of_lt hl) (Nat.sub_lt hs Nat.one_pos)) hi_le (a₁ i l)
      (b₁ i l) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) (hb₁a₁ i l hl) (by omega)
    rw [hb₁_cast i l, hb₂_c] at hexp
    let r1 := Ring.choose
      (Polynomial.C (b₁R i l) + Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ) + 1) * Polynomial.X)
      (s - 1 - l)
    let r2 := Ring.choose
      (Polynomial.C ((s : ℝ) - 1 - (i : ℝ)) +
        Polynomial.C ((s : ℝ) - (r : ℝ) - (i : ℝ)) * Polynomial.X) l
    have hsplit_fac : Polynomial.C ((-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ)) *
          (Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) * r1 * r2) =
        Polynomial.C ((-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ) *
          (((n - 2 - l).factorial / (s - 1 - l).factorial : ℕ) : ℝ)) *
          (Polynomial.C (((s - 1 - l).factorial * l.factorial : ℕ) : ℝ) * r1 * r2) := by
      rw [hfac_eq, Nat.cast_mul]; simp only [Polynomial.C_mul]; ring
    change Polynomial.C ((-1 : ℝ) ^ i * ((Nat.choose s i : ℕ) : ℝ)) *
      (Polynomial.C (((n - 2 - l).factorial * l.factorial : ℕ) : ℝ) * r1 * r2) = _
    rw [hsplit_fac, hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Polynomial.C_mul, Nat.cast_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [← Finset.sum_mul, map_sum]; congr 1
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc; rw [← map_sum, ← Finset.mul_sum]
  congr 1; congr 1
  by_cases hcsr : c ≤ s - r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h)]
    rcases eq_or_lt_of_le hk.1 with hkeq | hkgt
    · obtain rfl : c = 0 := by omega
      rw [Nat.sub_zero]; push_cast
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · have hsub_range : Finset.range (s - r - c + 1) ⊆ Finset.range (s - r + 1) :=
        Finset.range_mono (by omega)
      push_cast
      refine (Finset.sum_subset hsub_range ?_).symm.trans ?_
      · intro i _ hi_not
        rw [Finset.mem_range] at hi_not
        have hlt_ch : k - 1 + (s - r - c) - i < k - 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h), Nat.choose_eq_zero_of_lt hlt_ch,
          Nat.cast_zero, mul_zero]
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcsr h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcsr), Int.cast_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcsr), mul_zero]

/-- Monomial-basis expansion of `varphiPoly r s n` in powers `X ^ (k - 1)` for `1 ≤ k ≤ s`,
expressing each coefficient as an `ℕ`-weighted sum of the alternating `elemSymRange` expressions
enumerated by refined naturally ordered chain forests. -/
theorem varphiPoly_eq_sum_elemSymRange {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    varphiPoly r s n =
      ∑ k ∈ Finset.Icc 1 s,
        Polynomial.C
          (∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
            ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
                eulerianMixedCoeff m k c : ℕ) : ℝ) *
              ((if c ≤ s - r then
                  ∑ i ∈ Finset.range (s - r - c + 1),
                    (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
                      elemSymRange ((s : ℤ) - l - m) (-(i : ℤ) + 1) ((s : ℤ) - 1 - l - i) *
                      elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
                      (Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℤ)
                else 0 : ℤ) : ℝ)) *
          Polynomial.X ^ (k - 1) := by
  rw [varphiPoly_def]
  exact bridge_poly_eq_sum_elemSymRange hr hrs hsn
    (fun i _ ↦ -(i : ℤ) + 1) (fun i l ↦ (s : ℤ) - 1 - l - i)
    (fun i l ↦ (s : ℝ) - 1 - (l : ℝ) - (i : ℝ))
    (fun _ _ _ ↦ by omega) (fun _ _ ↦ by push_cast; ring)

/-- Monomial-basis expansion of `psiPoly r s n` in powers `X ^ (k - 1)` for `1 ≤ k ≤ s`,
expressing each coefficient as an `ℕ`-weighted sum of the alternating `elemSymRange` expressions
for stressed-hyperplane relaxations. -/
theorem psiPoly_eq_sum_elemSymRange {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    psiPoly r s n =
      ∑ k ∈ Finset.Icc 1 s,
        Polynomial.C
          (∑ l ∈ Finset.range s, ∑ m ∈ Finset.Icc 1 k, ∑ c ∈ Finset.range k,
            ((((n - 2 - l).factorial / (s - 1 - l).factorial) *
                eulerianMixedCoeff m k c : ℕ) : ℝ) *
              ((if c ≤ s - r then
                  ∑ i ∈ Finset.range (s - r - c + 1),
                    (-1 : ℤ) ^ i * (Nat.choose s i : ℤ) *
                      elemSymRange ((s : ℤ) - l - m) (-(i : ℤ)) ((s : ℤ) - 2 - l - i) *
                      elemSymRange ((l : ℤ) - ((k : ℤ) - m)) ((s : ℤ) - l - i) ((s : ℤ) - 1 - i) *
                      (Nat.choose (k - 1 + (s - r - c) - i) (k - 1) : ℤ)
                else 0 : ℤ) : ℝ)) *
          Polynomial.X ^ (k - 1) := by
  rw [psiPoly_def]
  exact bridge_poly_eq_sum_elemSymRange hr hrs hsn
    (fun i _ ↦ -(i : ℤ)) (fun i l ↦ (s : ℤ) - 2 - l - i)
    (fun i l ↦ (s : ℝ) - 2 - (l : ℝ) - (i : ℝ))
    (fun _ _ _ ↦ by omega) (fun _ _ ↦ by push_cast; ring)

end Papers.arxiv_2311_01640
