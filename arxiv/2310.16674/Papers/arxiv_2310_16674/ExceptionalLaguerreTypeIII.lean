module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16674.ExceptionalLaguerre

/-!
# Type-III $X_m$-Laguerre Identities and Liaw Conversions (`arxiv-2310.16674`)

Completes the Liaw--Littlejohn--Milson--Stewart type-II identity `liawLaguerreII_eq_xLaguerreII`
and establishes monicity, degree, Miki--Tsujimoto operator representation, two-term bracket
identity, and the type-III Liaw conversion for
`xLaguerreIII` in Section II.2 of `arXiv:2310.16674`.

## Main declarations

* `Papers.arxiv_2310_16674.liawLaguerreII_eq_xLaguerreII`
* `Papers.arxiv_2310_16674.monic_xLaguerreIII`, `natDegree_xLaguerreIII`,
  `xLaguerreIII_eq_miki_operator`, `xLaguerreIII_bracket_identity`, `xLaguerreIII_eq_liaw`
* `Papers.arxiv_2310_16674.liawLaguerreIII`, `liawLaguerreIII_def`,
  `liawLaguerreIII_zero_eq`, `liawLaguerreIII_eq_xLaguerreIII`

## Source correspondence

* `main.tex`, Section II.2 (`\label{eq:l3}`, lines 180--238).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2310_16674

section XLaguerreTypeIII

variable (K : Type*) [Field K] [CharZero K]

private lemma leadingCoeff_monicLaguerre_comp_neg_X (α : K) (m : ℕ) :
    ((monicLaguerre K α m).comp (-X)).natDegree = m ∧
      ((monicLaguerre K α m).comp (-X)).leadingCoeff = (-1 : K) ^ m := by
  have hnd : ((monicLaguerre K α m).comp (-X)).natDegree = m := by
    rw [natDegree_comp, natDegree_monicLaguerre, natDegree_neg, natDegree_X, mul_one]
  have hlc : ((monicLaguerre K α m).comp (-X)).leadingCoeff = (-1 : K) ^ m := by
    rw [comp_neg_X_leadingCoeff_eq, natDegree_monicLaguerre,
      (monic_monicLaguerre K α m).leadingCoeff, mul_one]
  exact ⟨hnd, hlc⟩

private lemma monicLaguerre_neg_nat_add (k s : ℕ) :
    monicLaguerre K (-(s : K)) (k + s) = X ^ s * monicLaguerre K (s : K) k := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
    have ih1 := ih k
    have ih2 := ih (k + 1)
    rw [show k + 1 + s = k + s + 1 by omega] at ih2
    have hA4 := monicLaguerre_sub_one_eq_add K (-(s : K)) (k + s + 1)
    rw [show k + s + 1 - 1 = k + s from rfl] at hA4
    have hA7 := X_mul_monicLaguerre_add_one K (s : K) k
    have hexp : -(((s + 1 : ℕ) : K)) = -(s : K) - 1 := by push_cast; ring
    have hs1 : ((s + 1 : ℕ) : K) = (s : K) + 1 := by push_cast; ring
    have hks : ((k + s + 1 : ℕ) : K) = (k : K) + (s : K) + 1 := by push_cast; ring
    rw [show k + (s + 1) = k + s + 1 by omega, hexp, hA4, ih1, ih2, hs1, pow_succ, mul_assoc,
      hA7, hks]
    ring

private lemma liawLaguerreII_eq_zero_of_pole {α : K} {m n : ℕ} (h : m ≤ n)
    (hpole : α + 1 + (n : K) - 2 * (m : K) = 0) :
    liawLaguerreII K α m n = 0 := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [liawLaguerreII_def, ite_eq_left rfl, show (m : K) - α - 1 = 0 by linear_combination -hpole,
      map_zero, zero_mul]
  · set r := n - m
    have hr1 : 1 ≤ r := by omega
    have hα1 : -α - 1 = (r : K) - (m : K) := by
      rw [show n = m + r by omega, Nat.cast_add] at hpole; linear_combination -hpole
    have hα2 : -α - 2 = (r : K) - (m : K) - 1 := by linear_combination hα1
    have hα3 : α + 2 = (m : K) - (r : K) + 1 := by linear_combination -hα1
    have hα4 : α + 1 = (m : K) - (r : K) := by linear_combination -hα1
    have hma : (m : K) - α - 1 = (r : K) := by linear_combination hα1
    rw [liawLaguerreII_def, ite_eq_right hlt.ne', ite_eq_left (by omega : m + 1 ≤ n),
      show n - m = r from rfl, hα1, hα2, hα3, hα4, hma,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K ((r : K) - (m : K)) m,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K ((m : K) - (r : K) + 1) (r - 1),
      genLaguerre_eq_div_factorial_mul_monicLaguerre K ((r : K) - (m : K) - 1) m,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K ((m : K) - (r : K)) r]
    have hpoly : X * monicLaguerre K ((r : K) - (m : K)) m *
          monicLaguerre K ((m : K) - (r : K) + 1) (r - 1) =
        monicLaguerre K ((r : K) - (m : K) - 1) m *
          monicLaguerre K ((m : K) - (r : K)) r := by
      rcases le_or_gt r m with hrm | hmr
      · set s := m - r
        have hm_eq : m = r + s := by omega
        have hm_eq' : m = (r - 1) + (s + 1) := by omega
        have hs1 : (r : K) - (m : K) = -(s : K) := by rw [hm_eq, Nat.cast_add]; ring
        have hs2 : (r : K) - (m : K) - 1 = -(((s + 1 : ℕ) : K)) := by rw [hs1]; push_cast; ring
        have hs3 : (m : K) - (r : K) + 1 = ((s + 1 : ℕ) : K) := by
          rw [hm_eq, Nat.cast_add]; push_cast; ring
        have hs4 : (m : K) - (r : K) = (s : K) := by rw [hm_eq, Nat.cast_add]; ring
        have e1 : monicLaguerre K ((r : K) - (m : K)) m = X ^ s * monicLaguerre K (s : K) r := by
          rw [hs1, hm_eq, monicLaguerre_neg_nat_add K r s]
        have e2 : monicLaguerre K ((r : K) - (m : K) - 1) m =
            X ^ (s + 1) * monicLaguerre K ((s + 1 : ℕ) : K) (r - 1) := by
          rw [hs2]; nth_rw 1 [hm_eq']; exact monicLaguerre_neg_nat_add K (r - 1) (s + 1)
        rw [e1, e2, hs3, hs4, pow_succ]; ring
      · set s := r - m
        have hr_eq : r = m + s := by omega
        have hr_eq' : r - 1 = m + (s - 1) := by omega
        have hs_pos : 1 ≤ s := by omega
        have hs1 : (m : K) - (r : K) = -(s : K) := by rw [hr_eq, Nat.cast_add]; ring
        have hs2 : (m : K) - (r : K) + 1 = -(((s - 1 : ℕ) : K)) := by
          rw [hs1, Nat.cast_sub hs_pos]; ring
        have hs3 : (r : K) - (m : K) = (s : K) := by rw [hr_eq, Nat.cast_add]; ring
        have hs4 : (r : K) - (m : K) - 1 = ((s - 1 : ℕ) : K) := by
          rw [hs3, Nat.cast_sub hs_pos]; ring
        have e1 : monicLaguerre K ((m : K) - (r : K)) r = X ^ s * monicLaguerre K (s : K) m := by
          rw [hs1, hr_eq, monicLaguerre_neg_nat_add K m s]
        have e2 : monicLaguerre K ((m : K) - (r : K) + 1) (r - 1) =
            X ^ (s - 1) * monicLaguerre K ((s - 1 : ℕ) : K) m := by
          rw [hs2, hr_eq', monicLaguerre_neg_nat_add K m (s - 1)]
        have hpow_s : X * X ^ (s - 1) = (X : K[X]) ^ s := by
          nth_rw 2 [show s = (s - 1) + 1 by omega]; rw [pow_succ]; ring
        have hs4'' : ((s - 1 : ℕ) : K) = (s : K) - 1 := by rw [Nat.cast_sub hs_pos, Nat.cast_one]
        rw [e1, e2, hs4, hs3, hs4'']
        linear_combination monicLaguerre K (s : K) m * monicLaguerre K ((s : K) - 1) m * hpow_s
    have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hr1_ne : ((r - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (r - 1).factorial_ne_zero
    have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (r ! : K) = (r : K) * ((r - 1)! : K) := by
      have hsub : r = (r - 1) + 1 := by omega
      nth_rw 1 [hsub]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have hr_pow : (-1 : K) ^ r = -((-1 : K) ^ (r - 1)) := by
      nth_rw 1 [show r = (r - 1) + 1 by omega]; rw [pow_succ]; ring
    have hcoeff : ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (r - 1) / ((r - 1)! : K)) +
        (r : K) * ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ r / (r ! : K)) = 0 := by
      rw [hfac, hr_pow]; field_simp [hm_ne, hr1_ne, hr_ne]; ring
    rw [show X * (C ((-1 : K) ^ m / (m ! : K)) * monicLaguerre K ((r : K) - (m : K)) m) *
        (C ((-1 : K) ^ (r - 1) / ((r - 1)! : K)) *
          monicLaguerre K ((m : K) - (r : K) + 1) (r - 1)) +
      C (r : K) * (C ((-1 : K) ^ m / (m ! : K)) * monicLaguerre K ((r : K) - (m : K) - 1) m) *
        (C ((-1 : K) ^ r / (r ! : K)) * monicLaguerre K ((m : K) - (r : K)) r) =
      C (((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (r - 1) / ((r - 1)! : K))) *
          (X * monicLaguerre K ((r : K) - (m : K)) m *
            monicLaguerre K ((m : K) - (r : K) + 1) (r - 1)) +
        C ((r : K) * ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ r / (r ! : K))) *
          (monicLaguerre K ((r : K) - (m : K) - 1) m *
            monicLaguerre K ((m : K) - (r : K)) r) by simp only [map_mul]; ring,
      hpoly, ← add_mul, ← map_add, hcoeff, map_zero, zero_mul]

/-- Normalization conversion between `liawLaguerreII` and `xLaguerreII`: for `m ≤ n`,
`liawLaguerreII K α m n = C ((-1 : K) ^ ((n : ℤ) - 1) * (α + 1 + (n : K) - 2 * (m : K))`
`/ ((m ! : K) * ((n - m)! : K))) * xLaguerreII K (α + 1) m (n - m)`. -/
theorem liawLaguerreII_eq_xLaguerreII (α : K) {m n : ℕ} (h : m ≤ n) :
    liawLaguerreII K α m n =
      C ((-1 : K) ^ ((n : ℤ) - 1) * (α + 1 + (n : K) - 2 * (m : K)) /
          ((m ! : K) * ((n - m)! : K))) *
        xLaguerreII K (α + 1) m (n - m) := by
  by_cases hpole : α + 1 + (n : K) - 2 * (m : K) = 0
  · rw [liawLaguerreII_eq_zero_of_pole K h hpole, hpole, mul_zero, zero_div, map_zero, zero_mul]
  · have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hk_ne : ((n - m)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
    have hzpow : (-1 : K) ^ ((n : ℤ) - 1) = -((-1 : K) ^ n) := by
      rw [zpow_sub₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast, zpow_one, div_neg, div_one,
        neg_eq_neg_one_mul]
    have hinv : (α + 1 + (n : K) - 2 * (m : K)) *
        ((α + 1) + ((n - m : ℕ) : K) - (m : K))⁻¹ = 1 := by
      rw [Nat.cast_sub h, show α + 1 + ((n : K) - (m : K)) - (m : K) =
        α + 1 + (n : K) - 2 * (m : K) by ring]
      exact mul_inv_cancel₀ hpole
    have hpref : ((-1 : K) ^ ((n : ℤ) - 1) * (α + 1 + (n : K) - 2 * (m : K)) /
          ((m ! : K) * ((n - m)! : K))) * ((α + 1) + ((n - m : ℕ) : K) - (m : K))⁻¹ =
        -((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K)) := by
      rw [hzpow, show (-((-1 : K) ^ n) * (α + 1 + (n : K) - 2 * (m : K)) /
            ((m ! : K) * ((n - m)! : K))) * ((α + 1) + ((n - m : ℕ) : K) - (m : K))⁻¹ =
          (-((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K))) *
            ((α + 1 + (n : K) - 2 * (m : K)) * ((α + 1) + ((n - m : ℕ) : K) - (m : K))⁻¹) by
          ring, hinv, mul_one]
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [liawLaguerreII_def, ite_eq_left rfl, Nat.sub_self, xLaguerreII_def,
        genLaguerre_eq_div_factorial_mul_monicLaguerre K (-α - 2) m]
      simp only [Nat.cast_zero, Nat.zero_sub, monicLaguerre_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one]
      have hR0 : C (0 : K) * X * monicLaguerre K (-(α + 1)) m -
          C ((m : K) - (α + 1)) * monicLaguerre K (-(α + 1) - 1) m =
          C (-((m : K) - (α + 1))) * monicLaguerre K (-α - 2) m := by
        rw [show -(α + 1) - 1 = -α - 2 by ring, map_zero, zero_mul, zero_mul, zero_sub, map_neg,
          neg_mul]
      have hp0 : (-1 : K) ^ ((m : ℤ) - 1) * (α + 1 + (m : K) - 2 * (m : K)) / (m ! : K) *
          (α + 1 + 0 - (m : K))⁻¹ = -((-1 : K) ^ m) / (m ! : K) := by
        have hp' := hpref
        simp only [Nat.sub_self, Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hp'
        exact hp'
      have hc0 : ((m : K) - α - 1) * ((-1 : K) ^ m / (m ! : K)) =
          ((-1 : K) ^ ((m : ℤ) - 1) * (α + 1 + (m : K) - 2 * (m : K)) / (m ! : K)) *
            (α + 1 + 0 - (m : K))⁻¹ * -((m : K) - (α + 1)) := by rw [hp0]; ring
      rw [hR0, ← mul_assoc (C ((m : K) - α - 1)), ← map_mul, hc0]; simp only [map_mul]; ring
    · rw [liawLaguerreII_def, ite_eq_right hlt.ne', ite_eq_left (by omega : m + 1 ≤ n),
        xLaguerreII_def, genLaguerre_eq_div_factorial_mul_monicLaguerre K (-α - 1) m,
        genLaguerre_eq_div_factorial_mul_monicLaguerre K (α + 2) (n - m - 1),
        genLaguerre_eq_div_factorial_mul_monicLaguerre K (-α - 2) m,
        genLaguerre_eq_div_factorial_mul_monicLaguerre K (α + 1) (n - m)]
      have hk1_ne : ((n - m - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m - 1).factorial_ne_zero
      have hnm_ne : ((n - m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((n - m)! : K) = ((n - m : ℕ) : K) * ((n - m - 1)! : K) := by
        have hsub : n - m = (n - m - 1) + 1 := by omega
        nth_rw 1 [hsub]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
      have hc1 : -((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K)) * ((n - m : ℕ) : K) =
          ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) := by
        have hpow_1 : -((-1 : K) ^ n) = (-1 : K) ^ m * (-1 : K) ^ (n - m - 1) := by
          have hn_add : n = (m + (n - m - 1)) + 1 := by omega
          nth_rw 1 [hn_add]; rw [pow_succ, pow_add]; ring
        rw [hpow_1, hfac]; field_simp [hm_ne, hk1_ne, hnm_ne]
      have hc2 : -((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K)) * ((m : K) - (α + 1)) =
          -(((m : K) - α - 1) * ((-1 : K) ^ m / (m ! : K)) *
            ((-1 : K) ^ (n - m) / ((n - m)! : K))) := by
        have hpow_2 : (-1 : K) ^ n = (-1 : K) ^ m * (-1 : K) ^ (n - m) := by
          have hn_add : n = m + (n - m) := by omega
          nth_rw 1 [hn_add]; rw [pow_add]
        rw [hpow_2]; field_simp [hm_ne, hk_ne]; ring
      let P : K[X] := X * monicLaguerre K (-α - 1) m * monicLaguerre K (α + 2) (n - m - 1)
      let Q : K[X] := monicLaguerre K (-α - 2) m * monicLaguerre K (α + 1) (n - m)
      have hmul : C ((-1 : K) ^ ((n : ℤ) - 1) * (α + 1 + (n : K) - 2 * (m : K)) /
            ((m ! : K) * ((n - m)! : K))) * C ((α + 1 + ((n - m : ℕ) : K) - (m : K))⁻¹) =
          C (-((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K))) := by rw [← map_mul, hpref]
      have h_eq1 : monicLaguerre K (-(α + 1)) m = monicLaguerre K (-α - 1) m := by
        rw [show -(α + 1) = -α - 1 by ring]
      have h_eq2 : monicLaguerre K (-(α + 1) - 1) m = monicLaguerre K (-α - 2) m := by
        rw [show -(α + 1) - 1 = -α - 2 by ring]
      have h_eq3 : monicLaguerre K (α + 1 + 1) (n - m - 1) =
          monicLaguerre K (α + 2) (n - m - 1) := by rw [show α + 1 + 1 = α + 2 by ring]
      rw [show X * (C ((-1 : K) ^ m / (m ! : K)) * monicLaguerre K (-α - 1) m) *
            (C ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) *
              monicLaguerre K (α + 2) (n - m - 1)) +
          C ((m : K) - α - 1) * (C ((-1 : K) ^ m / (m ! : K)) * monicLaguerre K (-α - 2) m) *
            (C ((-1 : K) ^ (n - m) / ((n - m)! : K)) * monicLaguerre K (α + 1) (n - m)) =
          C (((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K))) * P +
          C (((m : K) - α - 1) * ((-1 : K) ^ m / (m ! : K)) *
            ((-1 : K) ^ (n - m) / ((n - m)! : K))) * Q by dsimp [P, Q]; simp only [map_mul]; ring]
      rw [h_eq1, h_eq2, h_eq3, ← mul_assoc _ (C ((α + 1 + ((n - m : ℕ) : K) - (m : K))⁻¹)), hmul]
      rw [show C (-((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K))) *
          (C ((n - m : ℕ) : K) * X * monicLaguerre K (-α - 1) m *
              monicLaguerre K (α + 2) (n - m - 1) -
            C ((m : K) - (α + 1)) * monicLaguerre K (-α - 2) m *
              monicLaguerre K (α + 1) (n - m)) =
          C (-((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K)) * ((n - m : ℕ) : K)) * P -
          C (-((-1 : K) ^ n) / ((m ! : K) * ((n - m)! : K)) * ((m : K) - (α + 1))) * Q by
        dsimp [P, Q]; simp only [map_mul]; ring, hc1, hc2, map_neg]; ring

private lemma xLaguerreIII_leadingCoeff_degree (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    (xLaguerreIII K α m n).natDegree = n ∧
      (xLaguerreIII K α m n).leadingCoeff = 1 := by
  rw [xLaguerreIII_of_ge K α h]
  have hm := leadingCoeff_monicLaguerre_comp_neg_X K (-α) m
  have hm1 := leadingCoeff_monicLaguerre_comp_neg_X K (-α + 1) (m - 1)
  let A : K[X] := (monicLaguerre K (-α) m).comp (-X) * monicLaguerre K (α - 1) (n - m)
  let B : K[X] := C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) *
    monicLaguerre K α (n - m - 1)
  have hcomp_ne : (monicLaguerre K (-α) m).comp (-X) ≠ 0 := by
    rw [Ne, comp_neg_X_eq_zero_iff]; exact monicLaguerre_ne_zero K (-α) m
  have hA_ne : A ≠ 0 := mul_ne_zero hcomp_ne (monicLaguerre_ne_zero K (α - 1) (n - m))
  have hA_nd : A.natDegree = n := by
    dsimp [A]; rw [natDegree_mul hcomp_ne (monicLaguerre_ne_zero K (α - 1) (n - m)), hm.1,
      natDegree_monicLaguerre]; omega
  have hA_deg : A.degree = (n : WithBot ℕ) := by rw [degree_eq_natDegree hA_ne, hA_nd]
  have hA_lc : A.leadingCoeff = (-1 : K) ^ m := by
    dsimp [A]; rw [leadingCoeff_mul, hm.2, (monic_monicLaguerre K (α - 1) (n - m)).leadingCoeff,
      mul_one]
  have hB_deg : (-B).degree < A.degree := by
    rw [degree_neg, hA_deg]; dsimp [B]
    have hd1 : ((monicLaguerre K (-α + 1) (m - 1)).comp (-X)).degree ≤
        ((m - 1 : ℕ) : WithBot ℕ) :=
      degree_le_natDegree.trans_eq (by rw [hm1.1])
    have hX1 : (C (m : K) * X).degree ≤ (1 : WithBot ℕ) := by
      simpa only [zero_add] using degree_mul_le_of_le (degree_C_le (a := (m : K)))
        (by rw [degree_X])
    have h1 : (C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X)).degree ≤
        ((1 + (m - 1) : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_; push_cast; exact add_le_add hX1 hd1
    have hdeg_le : (C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) *
        monicLaguerre K α (n - m - 1)).degree ≤
        ((1 + (m - 1) + (n - m - 1) : ℕ) : WithBot ℕ) := by
      refine (degree_mul_le _ _).trans ?_; rw [degree_monicLaguerre]; push_cast
      exact add_le_add h1 le_rfl
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, map_zero, zero_mul, degree_zero]; exact WithBot.bot_lt_coe n
    · refine lt_of_le_of_lt hdeg_le ?_
      exact_mod_cast (by omega : 1 + (m - 1) + (n - m - 1) < n)
  have hsub_lc : (A - B).leadingCoeff = (-1 : K) ^ m := by
    rw [sub_eq_add_neg, add_comm, leadingCoeff_add_of_degree_lt hB_deg, hA_lc]
  have hsub_deg : (A - B).degree = (n : WithBot ℕ) := by
    rw [sub_eq_add_neg, add_comm, degree_add_eq_right_of_degree_lt hB_deg, hA_deg]
  have hnd : (C ((-1 : K) ^ m) * (A - B)).natDegree = n := by
    rw [natDegree_C_mul (pow_ne_zero m (by norm_num))]
    exact natDegree_eq_of_degree_eq_some hsub_deg
  have hlc : (C ((-1 : K) ^ m) * (A - B)).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C, hsub_lc, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact ⟨hnd, hlc⟩

/-- `xLaguerreIII K α m n` is unconditionally monic for all `n = 0 ∨ m + 1 ≤ n`. -/
theorem monic_xLaguerreIII (α : K) {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) :
    (xLaguerreIII K α m n).Monic := by
  rcases hn with rfl | hn
  · simp
  · rw [Monic, (xLaguerreIII_leadingCoeff_degree K α hn).2]

/-- For every `n = 0 ∨ m + 1 ≤ n`, `(xLaguerreIII K α m n).natDegree = n`. -/
theorem natDegree_xLaguerreIII (α : K) {m n : ℕ} (hn : n = 0 ∨ m + 1 ≤ n) :
    (xLaguerreIII K α m n).natDegree = n := by
  rcases hn with rfl | hn
  · simp
  · exact (xLaguerreIII_leadingCoeff_degree K α hn).1

/-- Miki--Tsujimoto differential-operator representation of `xLaguerreIII K α m n` for `m + 1 ≤ n`:
`(-1)^{m+1} (L_m^{(-α)}(-X) (X\partial_X + α - X) L_{n-m-1}^{(α)}(X)`
`- X (\partial_X L_m^{(-α)}(-X)) L_{n-m-1}^{(α)}(X))`. -/
theorem xLaguerreIII_eq_miki_operator (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    xLaguerreIII K α m n =
      C ((-1 : K) ^ (m + 1)) *
        ((monicLaguerre K (-α) m).comp (-X) *
            (X * derivative (monicLaguerre K α (n - m - 1)) +
              (C α - X) * monicLaguerre K α (n - m - 1)) -
          X * derivative ((monicLaguerre K (-α) m).comp (-X)) *
            monicLaguerre K α (n - m - 1)) := by
  rw [xLaguerreIII_of_ge K α h, X_mul_derivative_add_sub_mul_monicLaguerre,
    show n - m - 1 + 1 = n - m by omega, derivative_comp, derivative_neg, derivative_X,
    derivative_monicLaguerre, mul_comp, C_comp, show (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) by
      rw [pow_succ]; ring, map_neg]
  ring

/-- Bracket simplification identity for `xLaguerreIII`: for `m + 1 ≤ n`,
`\widehat{L}_{n-m}^{(α-1)}(X) + (α - X) \widehat{L}_{n-m-1}^{(α)}(X)`
`= -(n - m - 1) X \widehat{L}_{n-m-2}^{(α+1)}(X)`. -/
theorem xLaguerreIII_bracket_identity (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    monicLaguerre K (α - 1) (n - m) + (C α - X) * monicLaguerre K α (n - m - 1) =
      -C ((n - m - 1 : ℕ) : K) * X * monicLaguerre K (α + 1) (n - m - 2) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, map_zero, zero_mul,
      neg_zero]
    rw [monicLaguerre_one, monicLaguerre_zero, mul_one]; simp only [map_sub, map_add, map_one]; ring
  · set r := n - m - 2
    have h1 : n - m = r + 2 := by omega
    have h2 : n - m - 1 = r + 1 := by omega
    have hA4 := monicLaguerre_sub_one_eq_add K α (r + 2)
    rw [show r + 2 - 1 = r + 1 from rfl] at hA4
    have hA6 := monicLaguerre_three_term K α (r + 1)
    rw [show r + 1 - 1 = r from rfl, show r + 1 + 1 = r + 2 from rfl] at hA6
    have hA7 := X_mul_monicLaguerre_add_one K α r
    have hc : C ((r + 1 : ℕ) : K) * (X * monicLaguerre K (α + 1) r) =
        C (((r + 1 : ℕ) : K) * (((r + 1 : ℕ) : K) + α)) * monicLaguerre K α r +
          C ((r + 1 : ℕ) : K) * monicLaguerre K α (r + 1) := by
      rw [hA7, mul_add, ← mul_assoc, ← map_mul]; congr 2; congr 1; push_cast; ring
    have hcoeff : -C ((r + 2 : ℕ) : K) + (C (2 * ((r + 1 : ℕ) : K) + α + 1) - X) -
        C ((r + 1 : ℕ) : K) - (C α - X) = 0 := by
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul, map_ofNat, map_one]
      ring
    rw [h2, h1]
    change monicLaguerre K (α - 1) (r + 2) + (C α - X) * monicLaguerre K α (r + 1) =
      -C ((r + 1 : ℕ) : K) * X * monicLaguerre K (α + 1) r
    linear_combination hA4 + hA6 + hc - monicLaguerre K α (r + 1) * hcoeff

/-- Shifted-index Laguerre expansion of `xLaguerreIII K α m n` for `m + 1 ≤ n`:
`(-1)^{m+1} ((n - m - 1) X \widehat{L}_m^{(-α)}(-X) \widehat{L}_{n-m-2}^{(α+1)}(X)`
`+ \widehat{L}_{m+1}^{(-α-1)}(-X) \widehat{L}_{n-m-1}^{(α)}(X))`. -/
theorem xLaguerreIII_eq_liaw (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    xLaguerreIII K α m n =
      C ((-1 : K) ^ (m + 1)) *
        (C ((n - m - 1 : ℕ) : K) * X * (monicLaguerre K (-α) m).comp (-X) *
            monicLaguerre K (α + 1) (n - m - 2) +
          (monicLaguerre K (-α - 1) (m + 1)).comp (-X) * monicLaguerre K α (n - m - 1)) := by
  have hshift : (monicLaguerre K (-α - 1) (m + 1)).comp (-X) =
      (C α - X) * (monicLaguerre K (-α) m).comp (-X) +
        C (m : K) * X * (monicLaguerre K (-α + 1) (m - 1)).comp (-X) := by
    have hA5 := congrArg (·.comp (-X)) (X_mul_derivative_add_sub_mul_monicLaguerre K (-α) m)
    rw [add_comp, mul_comp, mul_comp, sub_comp, C_comp, X_comp, neg_comp, derivative_monicLaguerre,
      mul_comp, C_comp, map_neg] at hA5
    linear_combination hA5
  have hbr := xLaguerreIII_bracket_identity K α h
  rw [xLaguerreIII_of_ge K α h, show (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) by rw [pow_succ]; ring,
    map_neg, hshift]
  linear_combination C ((-1 : K) ^ m) * (monicLaguerre K (-α) m).comp (-X) * hbr

/-- Liaw--Littlejohn--Milson--Stewart type-III Laguerre exceptional orthogonal polynomial
`L_{m,n}^{\mathrm{III},α}` defined directly in terms of standard generalized Laguerre polynomials
`genLaguerre`: `1` at `n = 0`, `0` on `1 ≤ n ≤ m`,
`(m + 1) L_{m+1}^{(-α-2)}(-X)` at `n = m + 1`, and
`X L_m^{(-α-1)}(-X) L_{n-m-2}^{(α+2)}(X) + (m + 1) L_{m+1}^{(-α-2)}(-X) L_{n-m-1}^{(α+1)}(X)`
for `n ≥ m + 2`. -/
noncomputable def liawLaguerreIII (α : K) (m n : ℕ) : K[X] :=
  if n = 0 then 1
  else if n = m + 1 then
    C ((m + 1 : ℕ) : K) * (genLaguerre K (-α - 2) (m + 1)).comp (-X)
  else if m + 2 ≤ n then
    X * (genLaguerre K (-α - 1) m).comp (-X) * genLaguerre K (α + 2) (n - m - 2) +
      C ((m + 1 : ℕ) : K) * (genLaguerre K (-α - 2) (m + 1)).comp (-X) *
        genLaguerre K (α + 1) (n - m - 1)
  else 0

/-- Definitional expansion of `liawLaguerreIII`. -/
theorem liawLaguerreIII_def (α : K) (m n : ℕ) :
    liawLaguerreIII K α m n =
      if n = 0 then 1
      else if n = m + 1 then
        C ((m + 1 : ℕ) : K) * (genLaguerre K (-α - 2) (m + 1)).comp (-X)
      else if m + 2 ≤ n then
        X * (genLaguerre K (-α - 1) m).comp (-X) * genLaguerre K (α + 2) (n - m - 2) +
          C ((m + 1 : ℕ) : K) * (genLaguerre K (-α - 2) (m + 1)).comp (-X) *
            genLaguerre K (α + 1) (n - m - 1)
      else 0 :=
  rfl

/-- Degree-zero agreement between `liawLaguerreIII` and `xLaguerreIII`:
`liawLaguerreIII K α m 0 = xLaguerreIII K (α + 1) m 0`. -/
theorem liawLaguerreIII_zero_eq (α : K) (m : ℕ) :
    liawLaguerreIII K α m 0 = xLaguerreIII K (α + 1) m 0 := by
  simp [liawLaguerreIII_def]

/-- Normalization conversion between `liawLaguerreIII` and `xLaguerreIII`: for `m + 1 ≤ n`,
`liawLaguerreIII K α m n = C ((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K)))`
`* xLaguerreIII K (α + 1) m n`. -/
theorem liawLaguerreIII_eq_xLaguerreIII (α : K) {m n : ℕ} (h : m + 1 ≤ n) :
    liawLaguerreIII K α m n =
      C ((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) *
        xLaguerreIII K (α + 1) m n := by
  have hn0 : n ≠ 0 := by omega
  have hm_ne : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hk_ne : ((n - m - 1)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m - 1).factorial_ne_zero
  have hfac_m : ((m + 1)! : K) = ((m + 1 : ℕ) : K) * (m ! : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [liawLaguerreIII_def, ite_eq_right hn0, ite_eq_left rfl,
      xLaguerreIII_eq_liaw K (α + 1) h, genLaguerre_eq_div_factorial_mul_monicLaguerre]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, Nat.cast_zero, map_zero, zero_mul,
      zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, monicLaguerre_zero,
      mul_comp, C_comp, show -(α + 1) - 1 = -α - 2 by ring]
    rw [← mul_assoc _ (C _), ← mul_assoc _ (C _), ← map_mul, ← map_mul]
    congr 1; congr 1; rw [hfac_m]; field_simp [hm_ne, hm1_ne]
  · have hnm1 : n ≠ m + 1 := by omega
    have hk2_ne : ((n - m - 2)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m - 2).factorial_ne_zero
    have hnm_ne : ((n - m - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_k : ((n - m - 1)! : K) = ((n - m - 1 : ℕ) : K) * ((n - m - 2)! : K) := by
      have hsub : n - m - 1 = (n - m - 2) + 1 := by omega
      nth_rw 1 [hsub]; rw [Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have h1 : ((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 2) / ((n - m - 2)! : K)) =
        ((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) *
          ((-1 : K) ^ (m + 1) * ((n - m - 1 : ℕ) : K)) := by
      have hpow_1 : (-1 : K) ^ (n - m - 1) * (-1 : K) ^ (m + 1) =
          (-1 : K) ^ m * (-1 : K) ^ (n - m - 2) := by
        rw [← pow_add, ← pow_add, show n - m - 1 + (m + 1) = (m + (n - m - 2)) + 2 by omega,
          pow_add, neg_one_sq, mul_one]
      rw [hfac_k]; field_simp [hm_ne, hk2_ne, hnm_ne]
      rw [mul_comm ((-1 : K) ^ (n - m - 1)), ← hpow_1]; ring
    have h2 : ((m + 1 : ℕ) : K) * ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
          ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) =
        ((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) * (-1 : K) ^ (m + 1) := by
      rw [hfac_m]; field_simp [hm_ne, hm1_ne, hk_ne]
    rw [liawLaguerreIII_def, ite_eq_right hn0, ite_eq_right hnm1,
      ite_eq_left (by omega : m + 2 ≤ n), xLaguerreIII_eq_liaw K (α + 1) h,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (-α - 1) m,
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (α + 2) (n - m - 2),
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (-α - 2) (m + 1),
      genLaguerre_eq_div_factorial_mul_monicLaguerre K (α + 1) (n - m - 1),
      mul_comp, C_comp, mul_comp, C_comp]
    let T1 : K[X] := X * (monicLaguerre K (-α - 1) m).comp (-X) *
      monicLaguerre K (α + 2) (n - m - 2)
    let T2 : K[X] := (monicLaguerre K (-α - 2) (m + 1)).comp (-X) *
      monicLaguerre K (α + 1) (n - m - 1)
    have h_e1 : monicLaguerre K (-(α + 1)) m = monicLaguerre K (-α - 1) m := by
      rw [show -(α + 1) = -α - 1 by ring]
    have h_e2 : monicLaguerre K (-(α + 1) - 1) (m + 1) = monicLaguerre K (-α - 2) (m + 1) := by
      rw [show -(α + 1) - 1 = -α - 2 by ring]
    have h_e3 : monicLaguerre K (α + 1 + 1) (n - m - 2) = monicLaguerre K (α + 2) (n - m - 2) := by
      rw [show α + 1 + 1 = α + 2 by ring]
    rw [show X * (C ((-1 : K) ^ m / (m ! : K)) * (monicLaguerre K (-α - 1) m).comp (-X)) *
          (C ((-1 : K) ^ (n - m - 2) / ((n - m - 2)! : K)) *
            monicLaguerre K (α + 2) (n - m - 2)) +
        C ((m + 1 : ℕ) : K) * (C ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
            (monicLaguerre K (-α - 2) (m + 1)).comp (-X)) *
          (C ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K)) *
            monicLaguerre K (α + 1) (n - m - 1)) =
        C (((-1 : K) ^ m / (m ! : K)) * ((-1 : K) ^ (n - m - 2) / ((n - m - 2)! : K))) * T1 +
        C (((m + 1 : ℕ) : K) * ((-1 : K) ^ (m + 1) / ((m + 1)! : K)) *
          ((-1 : K) ^ (n - m - 1) / ((n - m - 1)! : K))) * T2 by
      dsimp [T1, T2]; simp only [map_mul]; ring]
    rw [h_e1, h_e2, h_e3, show C ((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) *
        (C ((-1 : K) ^ (m + 1)) *
          (C ((n - m - 1 : ℕ) : K) * X * (monicLaguerre K (-α - 1) m).comp (-X) *
              monicLaguerre K (α + 2) (n - m - 2) +
            (monicLaguerre K (-α - 2) (m + 1)).comp (-X) *
              monicLaguerre K (α + 1) (n - m - 1))) =
        C (((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) *
          ((-1 : K) ^ (m + 1) * ((n - m - 1 : ℕ) : K))) * T1 +
        C (((-1 : K) ^ (n - m - 1) / ((m ! : K) * ((n - m - 1)! : K))) *
          (-1 : K) ^ (m + 1)) * T2 by dsimp [T1, T2]; simp only [map_mul]; ring, h1, h2]

end XLaguerreTypeIII

end Papers.arxiv_2310_16674
