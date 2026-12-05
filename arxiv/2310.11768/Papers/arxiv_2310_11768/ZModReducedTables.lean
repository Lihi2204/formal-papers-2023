module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.ZModReduced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Reduced Weierstrass Classification Tables over $\mathbb{Z}_n$

This module formalizes all computational entries in Tables  and
from `main-25July.tex` (`arXiv:2310.11768v2`).

## Source correspondence (`main-25July.tex`, `arXiv:2310.11768v2`)

- Table  (`1962-1992`): `numReducedCurves_zmod_5` through
  `numReducedCurves_zmod_59` and `numReducedCurves_nsred_table`.
- Table  (`1994-2023`): `numReducedClasses_zmod_mul_of_coprime`,
  `numReducedClasses_zmod_5` through `numReducedClasses_zmod_59`, and
  `numReducedClasses_icred_table`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section Tables

/-- Binary CRT multiplicativity for $C_R(\mathbb{Z}_{a b})$ when `a.Coprime b`. -/
theorem numReducedClasses_zmod_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hab : Nat.Coprime a b) :
    numReducedClasses (ZMod (a * b)) = numReducedClasses (ZMod a) * numReducedClasses (ZMod b) := by
  have : ∀ i : Fin 2, NeZero (![a, b] i) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have h := numReducedClasses_zmod_prod ![a, b] fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
  rwa [Fin.prod_univ_two, Fin.prod_univ_two] at h

private lemma nr_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) {k : ℕ} (hk : p ^ 2 - p = k) :
    numReducedCurves (ZMod p) = k :=
  (numReducedCurves_zmod_prime_eq_sub hp hp3).trans hk

private lemma nr_prime_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) {k : ℕ}
    (hk : p ^ 2 * (p ^ 2 - p) = k) : numReducedCurves (ZMod (p ^ 2)) = k := by
  simpa using (numReducedCurves_zmod_prime_pow_eq_sub (m := 2) hp hp3 (by decide)).trans hk

private lemma cr_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) {k : ℕ}
    (hk : 2 * p + (if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else
      if p % 12 = 7 then 4 else 0) = k) : numReducedClasses (ZMod p) = k := by
  have h := numReducedClasses_zmod_prime_pow (m := 1) hp hp3 (by decide)
  rw [pow_one] at h; exact h.trans hk

private lemma cr_prime_sq (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) {k : ℕ}
    (hk : 2 * p ^ 2 + (if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else
      if p % 12 = 7 then 4 else 0) = k) : numReducedClasses (ZMod (p ^ 2)) = k :=
  (numReducedClasses_zmod_prime_pow (m := 2) hp hp3 (by decide)).trans hk

/-- Value $N_R(\mathbb{Z}_5) = 20$. -/
theorem numReducedCurves_zmod_5 : numReducedCurves (ZMod 5) = 20 :=
  nr_prime 5 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_7) = 42$. -/
theorem numReducedCurves_zmod_7 : numReducedCurves (ZMod 7) = 42 :=
  nr_prime 7 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{11}) = 110$. -/
theorem numReducedCurves_zmod_11 : numReducedCurves (ZMod 11) = 110 :=
  nr_prime 11 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{13}) = 156$. -/
theorem numReducedCurves_zmod_13 : numReducedCurves (ZMod 13) = 156 :=
  nr_prime 13 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{17}) = 272$. -/
theorem numReducedCurves_zmod_17 : numReducedCurves (ZMod 17) = 272 :=
  nr_prime 17 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{19}) = 342$. -/
theorem numReducedCurves_zmod_19 : numReducedCurves (ZMod 19) = 342 :=
  nr_prime 19 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{23}) = 506$. -/
theorem numReducedCurves_zmod_23 : numReducedCurves (ZMod 23) = 506 :=
  nr_prime 23 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{25}) = 500$. -/
theorem numReducedCurves_zmod_25 : numReducedCurves (ZMod 25) = 500 := by
  simpa using nr_prime_sq 5 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{29}) = 812$. -/
theorem numReducedCurves_zmod_29 : numReducedCurves (ZMod 29) = 812 :=
  nr_prime 29 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{31}) = 930$. -/
theorem numReducedCurves_zmod_31 : numReducedCurves (ZMod 31) = 930 :=
  nr_prime 31 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{35}) = 840$. -/
theorem numReducedCurves_zmod_35 : numReducedCurves (ZMod 35) = 840 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, numReducedCurves_zmod_mul_of_coprime (by decide),
    numReducedCurves_zmod_5, numReducedCurves_zmod_7]

/-- Value $N_R(\mathbb{Z}_{37}) = 1332$. -/
theorem numReducedCurves_zmod_37 : numReducedCurves (ZMod 37) = 1332 :=
  nr_prime 37 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{41}) = 1640$. -/
theorem numReducedCurves_zmod_41 : numReducedCurves (ZMod 41) = 1640 :=
  nr_prime 41 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{43}) = 1806$. -/
theorem numReducedCurves_zmod_43 : numReducedCurves (ZMod 43) = 1806 :=
  nr_prime 43 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{47}) = 2162$. -/
theorem numReducedCurves_zmod_47 : numReducedCurves (ZMod 47) = 2162 :=
  nr_prime 47 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{49}) = 2058$. -/
theorem numReducedCurves_zmod_49 : numReducedCurves (ZMod 49) = 2058 := by
  simpa using nr_prime_sq 7 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{53}) = 2756$. -/
theorem numReducedCurves_zmod_53 : numReducedCurves (ZMod 53) = 2756 :=
  nr_prime 53 (by norm_num) (by decide) (by norm_num)

/-- Value $N_R(\mathbb{Z}_{55}) = 2200$. -/
theorem numReducedCurves_zmod_55 : numReducedCurves (ZMod 55) = 2200 := by
  rw [show (55 : ℕ) = 5 * 11 by rfl, numReducedCurves_zmod_mul_of_coprime (by decide),
    numReducedCurves_zmod_5, numReducedCurves_zmod_11]

/-- Value $N_R(\mathbb{Z}_{59}) = 3422$. -/
theorem numReducedCurves_zmod_59 : numReducedCurves (ZMod 59) = 3422 :=
  nr_prime 59 (by norm_num) (by decide) (by norm_num)

/-- Combined verification of all 19 entries `(n, N_R(ZMod n))` in the reduced curve count table. -/
theorem numReducedCurves_nsred_table :
    ([(5, 20), (7, 42), (11, 110), (13, 156), (17, 272), (19, 342), (23, 506), (25, 500),
      (29, 812), (31, 930), (35, 840), (37, 1332), (41, 1640), (43, 1806), (47, 2162),
      (49, 2058), (53, 2756), (55, 2200), (59, 3422)] : List (ℕ × ℕ)).Forall
        fun p => numReducedCurves (ZMod p.1) = p.2 := by
  simp [numReducedCurves_zmod_5, numReducedCurves_zmod_7, numReducedCurves_zmod_11,
    numReducedCurves_zmod_13, numReducedCurves_zmod_17, numReducedCurves_zmod_19,
    numReducedCurves_zmod_23, numReducedCurves_zmod_25, numReducedCurves_zmod_29,
    numReducedCurves_zmod_31, numReducedCurves_zmod_35, numReducedCurves_zmod_37,
    numReducedCurves_zmod_41, numReducedCurves_zmod_43, numReducedCurves_zmod_47,
    numReducedCurves_zmod_49, numReducedCurves_zmod_53, numReducedCurves_zmod_55,
    numReducedCurves_zmod_59]

/-- Value $C_R(\mathbb{Z}_5) = 12$. -/
theorem numReducedClasses_zmod_5 : numReducedClasses (ZMod 5) = 12 :=
  cr_prime 5 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_7) = 18$. -/
theorem numReducedClasses_zmod_7 : numReducedClasses (ZMod 7) = 18 :=
  cr_prime 7 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{11}) = 22$. -/
theorem numReducedClasses_zmod_11 : numReducedClasses (ZMod 11) = 22 :=
  cr_prime 11 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{13}) = 32$. -/
theorem numReducedClasses_zmod_13 : numReducedClasses (ZMod 13) = 32 :=
  cr_prime 13 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{17}) = 36$. -/
theorem numReducedClasses_zmod_17 : numReducedClasses (ZMod 17) = 36 :=
  cr_prime 17 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{19}) = 42$. -/
theorem numReducedClasses_zmod_19 : numReducedClasses (ZMod 19) = 42 :=
  cr_prime 19 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{23}) = 46$. -/
theorem numReducedClasses_zmod_23 : numReducedClasses (ZMod 23) = 46 :=
  cr_prime 23 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{25}) = 52$. -/
theorem numReducedClasses_zmod_25 : numReducedClasses (ZMod 25) = 52 := by
  simpa using cr_prime_sq 5 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{29}) = 60$. -/
theorem numReducedClasses_zmod_29 : numReducedClasses (ZMod 29) = 60 :=
  cr_prime 29 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{31}) = 66$. -/
theorem numReducedClasses_zmod_31 : numReducedClasses (ZMod 31) = 66 :=
  cr_prime 31 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{35}) = 216$. -/
theorem numReducedClasses_zmod_35 : numReducedClasses (ZMod 35) = 216 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, numReducedClasses_zmod_mul_of_coprime (by decide),
    numReducedClasses_zmod_5, numReducedClasses_zmod_7]

/-- Value $C_R(\mathbb{Z}_{37}) = 80$. -/
theorem numReducedClasses_zmod_37 : numReducedClasses (ZMod 37) = 80 :=
  cr_prime 37 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{41}) = 84$. -/
theorem numReducedClasses_zmod_41 : numReducedClasses (ZMod 41) = 84 :=
  cr_prime 41 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{43}) = 90$. -/
theorem numReducedClasses_zmod_43 : numReducedClasses (ZMod 43) = 90 :=
  cr_prime 43 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{47}) = 94$. -/
theorem numReducedClasses_zmod_47 : numReducedClasses (ZMod 47) = 94 :=
  cr_prime 47 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{49}) = 102$. -/
theorem numReducedClasses_zmod_49 : numReducedClasses (ZMod 49) = 102 := by
  simpa using cr_prime_sq 7 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{53}) = 108$. -/
theorem numReducedClasses_zmod_53 : numReducedClasses (ZMod 53) = 108 :=
  cr_prime 53 (by norm_num) (by decide) (by norm_num)

/-- Value $C_R(\mathbb{Z}_{55}) = 264$. -/
theorem numReducedClasses_zmod_55 : numReducedClasses (ZMod 55) = 264 := by
  rw [show (55 : ℕ) = 5 * 11 by rfl, numReducedClasses_zmod_mul_of_coprime (by decide),
    numReducedClasses_zmod_5, numReducedClasses_zmod_11]

/-- Value $C_R(\mathbb{Z}_{59}) = 118$. -/
theorem numReducedClasses_zmod_59 : numReducedClasses (ZMod 59) = 118 :=
  cr_prime 59 (by norm_num) (by decide) (by norm_num)

/-- Combined verification of all 19 entries `(n, C_R(ZMod n))` in the reduced class table. -/
theorem numReducedClasses_icred_table :
    ([(5, 12), (7, 18), (11, 22), (13, 32), (17, 36), (19, 42), (23, 46), (25, 52),
      (29, 60), (31, 66), (35, 216), (37, 80), (41, 84), (43, 90), (47, 94),
      (49, 102), (53, 108), (55, 264), (59, 118)] : List (ℕ × ℕ)).Forall
        fun p => numReducedClasses (ZMod p.1) = p.2 := by
  simp [numReducedClasses_zmod_5, numReducedClasses_zmod_7, numReducedClasses_zmod_11,
    numReducedClasses_zmod_13, numReducedClasses_zmod_17, numReducedClasses_zmod_19,
    numReducedClasses_zmod_23, numReducedClasses_zmod_25, numReducedClasses_zmod_29,
    numReducedClasses_zmod_31, numReducedClasses_zmod_35, numReducedClasses_zmod_37,
    numReducedClasses_zmod_41, numReducedClasses_zmod_43, numReducedClasses_zmod_47,
    numReducedClasses_zmod_49, numReducedClasses_zmod_53, numReducedClasses_zmod_55,
    numReducedClasses_zmod_59]

end Tables

end Papers.arxiv_2310_11768
