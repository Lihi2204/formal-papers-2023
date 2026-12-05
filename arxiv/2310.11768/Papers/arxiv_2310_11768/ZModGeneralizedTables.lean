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

public import Papers.arxiv_2310_11768.ZModGeneralized
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Generalized Classification Tables and $\mathbb{Z}_5$ Class Leaders

This module formalizes all computational entries in the generalized Weierstrass curve count
table ($2 \le n \le 20$), the generalized isomorphism class count table ($2 \le n \le 20$), and
the explicit $\mathbb{Z}_5$ classification table of $12$ class leaders (ellipticity, pairwise
non-isomorphism, curve orbit sizes, automorphism group orders, and affine point counts) from
`main-25July.tex` (`arXiv:2310.11768v2`).

## Source correspondence (`main-25July.tex`, `arXiv:2310.11768v2`)

- Table  (`2169-2199`): `numGeneralizedCurves_zmod_2` through
  `numGeneralizedCurves_zmod_20` and `numGeneralizedCurves_nsgen_table`.
- Table  (`2201-2230`): `numGeneralizedClasses_zmod_2` through
  `numGeneralizedClasses_zmod_20` and `numGeneralizedClasses_icgen_table`.
- Table  (`2304-2326`): `icz4Leaders`, `icz4Table`,
  `icz4Leaders_isElliptic`, `icz4Leaders_pairwise_nonisomorphic`,
  `icz4Table_verified`, and `icz4Leaders_bijective_quotient`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section NSgenTable

private lemma ng_prime (p : ℕ) (hp : p.Prime) {k : ℕ} (hk : p ^ 5 - p ^ 4 = k) :
    numGeneralizedCurves (ZMod p) = k :=
  (numGeneralizedCurves_zmod_prime hp).trans hk

private lemma ng_prime_pow (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) {k : ℕ}
    (hk : p ^ (5 * m) - p ^ (5 * m - 1) = k) :
    numGeneralizedCurves (ZMod (p ^ m)) = k :=
  (numGeneralizedCurves_zmod_prime_pow_eq_sub hp hm).trans hk

/-- Value $N_G(\mathbb{Z}_2) = 16$. -/
theorem numGeneralizedCurves_zmod_2 : numGeneralizedCurves (ZMod 2) = 16 :=
  ng_prime 2 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_3) = 162$. -/
theorem numGeneralizedCurves_zmod_3 : numGeneralizedCurves (ZMod 3) = 162 :=
  ng_prime 3 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_4) = 512$. -/
theorem numGeneralizedCurves_zmod_4 : numGeneralizedCurves (ZMod 4) = 512 := by
  simpa using ng_prime_pow 2 2 (by norm_num) (by decide) (by norm_num)

/-- Value $N_G(\mathbb{Z}_5) = 2500$. -/
theorem numGeneralizedCurves_zmod_5 : numGeneralizedCurves (ZMod 5) = 2500 :=
  ng_prime 5 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_6) = 2592$. -/
theorem numGeneralizedCurves_zmod_6 : numGeneralizedCurves (ZMod 6) = 2592 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_2, numGeneralizedCurves_zmod_3]

/-- Value $N_G(\mathbb{Z}_7) = 14406$. -/
theorem numGeneralizedCurves_zmod_7 : numGeneralizedCurves (ZMod 7) = 14406 :=
  ng_prime 7 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_8) = 16384$. -/
theorem numGeneralizedCurves_zmod_8 : numGeneralizedCurves (ZMod 8) = 16384 := by
  simpa using ng_prime_pow 2 3 (by norm_num) (by decide) (by norm_num)

/-- Value $N_G(\mathbb{Z}_9) = 39366$. -/
theorem numGeneralizedCurves_zmod_9 : numGeneralizedCurves (ZMod 9) = 39366 := by
  simpa using ng_prime_pow 3 2 (by norm_num) (by decide) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{10}) = 40000$. -/
theorem numGeneralizedCurves_zmod_10 : numGeneralizedCurves (ZMod 10) = 40000 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_2, numGeneralizedCurves_zmod_5]

/-- Value $N_G(\mathbb{Z}_{11}) = 146410$. -/
theorem numGeneralizedCurves_zmod_11 : numGeneralizedCurves (ZMod 11) = 146410 :=
  ng_prime 11 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{12}) = 82944$. -/
theorem numGeneralizedCurves_zmod_12 : numGeneralizedCurves (ZMod 12) = 82944 := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_4, numGeneralizedCurves_zmod_3]

/-- Value $N_G(\mathbb{Z}_{13}) = 342732$. -/
theorem numGeneralizedCurves_zmod_13 : numGeneralizedCurves (ZMod 13) = 342732 :=
  ng_prime 13 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{14}) = 230496$. -/
theorem numGeneralizedCurves_zmod_14 : numGeneralizedCurves (ZMod 14) = 230496 := by
  rw [show (14 : ℕ) = 2 * 7 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_2, numGeneralizedCurves_zmod_7]

/-- Value $N_G(\mathbb{Z}_{15}) = 405000$. -/
theorem numGeneralizedCurves_zmod_15 : numGeneralizedCurves (ZMod 15) = 405000 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_3, numGeneralizedCurves_zmod_5]

/-- Value $N_G(\mathbb{Z}_{16}) = 524288$. -/
theorem numGeneralizedCurves_zmod_16 : numGeneralizedCurves (ZMod 16) = 524288 := by
  simpa using ng_prime_pow 2 4 (by norm_num) (by decide) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{17}) = 1336336$. -/
theorem numGeneralizedCurves_zmod_17 : numGeneralizedCurves (ZMod 17) = 1336336 :=
  ng_prime 17 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{18}) = 629856$. -/
theorem numGeneralizedCurves_zmod_18 : numGeneralizedCurves (ZMod 18) = 629856 := by
  rw [show (18 : ℕ) = 2 * 9 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_2, numGeneralizedCurves_zmod_9]

/-- Value $N_G(\mathbb{Z}_{19}) = 2345778$. -/
theorem numGeneralizedCurves_zmod_19 : numGeneralizedCurves (ZMod 19) = 2345778 :=
  ng_prime 19 (by norm_num) (by norm_num)

/-- Value $N_G(\mathbb{Z}_{20}) = 1280000$. -/
theorem numGeneralizedCurves_zmod_20 : numGeneralizedCurves (ZMod 20) = 1280000 := by
  rw [show (20 : ℕ) = 4 * 5 by rfl, numGeneralizedCurves_zmod_mul_of_coprime (by decide),
    numGeneralizedCurves_zmod_4, numGeneralizedCurves_zmod_5]

/-- Combined verification of all 19 entries `(n, N_G(ZMod n))` for `2 ≤ n ≤ 20`. -/
theorem numGeneralizedCurves_nsgen_table :
    ([(2, 16), (3, 162), (4, 512), (5, 2500), (6, 2592), (7, 14406), (8, 16384),
      (9, 39366), (10, 40000), (11, 146410), (12, 82944), (13, 342732), (14, 230496),
      (15, 405000), (16, 524288), (17, 1336336), (18, 629856), (19, 2345778),
      (20, 1280000)] : List (ℕ × ℕ)).Forall
        fun p => numGeneralizedCurves (ZMod p.1) = p.2 := by
  simp [numGeneralizedCurves_zmod_2, numGeneralizedCurves_zmod_3, numGeneralizedCurves_zmod_4,
    numGeneralizedCurves_zmod_5, numGeneralizedCurves_zmod_6, numGeneralizedCurves_zmod_7,
    numGeneralizedCurves_zmod_8, numGeneralizedCurves_zmod_9, numGeneralizedCurves_zmod_10,
    numGeneralizedCurves_zmod_11, numGeneralizedCurves_zmod_12, numGeneralizedCurves_zmod_13,
    numGeneralizedCurves_zmod_14, numGeneralizedCurves_zmod_15, numGeneralizedCurves_zmod_16,
    numGeneralizedCurves_zmod_17, numGeneralizedCurves_zmod_18, numGeneralizedCurves_zmod_19,
    numGeneralizedCurves_zmod_20]

end NSgenTable

section ICgenTable

private lemma cg_prime (p : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p 6) {k : ℕ}
    (hk : 2 * p + (if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else
      if p % 12 = 7 then 4 else 0) = k) :
    numGeneralizedClasses (ZMod p) = k := by
  have h := numGeneralizedClasses_zmod_prime_pow_of_coprime_six (m := 1) hp hcop (by decide)
  rw [pow_one] at h
  exact h.trans hk

/-- Value $C_G(\mathbb{Z}_2) = 5$. -/
theorem numGeneralizedClasses_zmod_2 : numGeneralizedClasses (ZMod 2) = 5 :=
  numGeneralizedClasses_zmod_two

/-- Value $C_G(\mathbb{Z}_3) = 8$. -/
theorem numGeneralizedClasses_zmod_3 : numGeneralizedClasses (ZMod 3) = 8 :=
  numGeneralizedClasses_zmod_three

/-- Value $C_G(\mathbb{Z}_4) = 8$. -/
theorem numGeneralizedClasses_zmod_4 : numGeneralizedClasses (ZMod 4) = 8 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, numGeneralizedClasses_zmod_two_pow (by decide)]
  norm_num

/-- Value $C_G(\mathbb{Z}_5) = 12$. -/
theorem numGeneralizedClasses_zmod_5 : numGeneralizedClasses (ZMod 5) = 12 :=
  cg_prime 5 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_6) = 40$. -/
theorem numGeneralizedClasses_zmod_6 : numGeneralizedClasses (ZMod 6) = 40 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_2, numGeneralizedClasses_zmod_3]

/-- Value $C_G(\mathbb{Z}_7) = 18$. -/
theorem numGeneralizedClasses_zmod_7 : numGeneralizedClasses (ZMod 7) = 18 :=
  cg_prime 7 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_8) = 16$. -/
theorem numGeneralizedClasses_zmod_8 : numGeneralizedClasses (ZMod 8) = 16 := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, numGeneralizedClasses_zmod_two_pow (by decide)]
  norm_num

/-- Value $C_G(\mathbb{Z}_9) = 18$. -/
theorem numGeneralizedClasses_zmod_9 : numGeneralizedClasses (ZMod 9) = 18 := by
  rw [show (9 : ℕ) = 3 ^ 2 by rfl, numGeneralizedClasses_zmod_three_pow (by decide)]
  norm_num

/-- Value $C_G(\mathbb{Z}_{10}) = 60$. -/
theorem numGeneralizedClasses_zmod_10 : numGeneralizedClasses (ZMod 10) = 60 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_2, numGeneralizedClasses_zmod_5]

/-- Value $C_G(\mathbb{Z}_{11}) = 22$. -/
theorem numGeneralizedClasses_zmod_11 : numGeneralizedClasses (ZMod 11) = 22 :=
  cg_prime 11 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_{12}) = 64$. -/
theorem numGeneralizedClasses_zmod_12 : numGeneralizedClasses (ZMod 12) = 64 := by
  rw [show (12 : ℕ) = 4 * 3 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_4, numGeneralizedClasses_zmod_3]

/-- Value $C_G(\mathbb{Z}_{13}) = 32$. -/
theorem numGeneralizedClasses_zmod_13 : numGeneralizedClasses (ZMod 13) = 32 :=
  cg_prime 13 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_{14}) = 90$. -/
theorem numGeneralizedClasses_zmod_14 : numGeneralizedClasses (ZMod 14) = 90 := by
  rw [show (14 : ℕ) = 2 * 7 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_2, numGeneralizedClasses_zmod_7]

/-- Value $C_G(\mathbb{Z}_{15}) = 96$. -/
theorem numGeneralizedClasses_zmod_15 : numGeneralizedClasses (ZMod 15) = 96 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_3, numGeneralizedClasses_zmod_5]

/-- Value $C_G(\mathbb{Z}_{16}) = 32$. -/
theorem numGeneralizedClasses_zmod_16 : numGeneralizedClasses (ZMod 16) = 32 := by
  rw [show (16 : ℕ) = 2 ^ 4 by rfl, numGeneralizedClasses_zmod_two_pow (by decide)]
  norm_num

/-- Value $C_G(\mathbb{Z}_{17}) = 36$. -/
theorem numGeneralizedClasses_zmod_17 : numGeneralizedClasses (ZMod 17) = 36 :=
  cg_prime 17 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_{18}) = 90$. -/
theorem numGeneralizedClasses_zmod_18 : numGeneralizedClasses (ZMod 18) = 90 := by
  rw [show (18 : ℕ) = 2 * 9 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_2, numGeneralizedClasses_zmod_9]

/-- Value $C_G(\mathbb{Z}_{19}) = 42$. -/
theorem numGeneralizedClasses_zmod_19 : numGeneralizedClasses (ZMod 19) = 42 :=
  cg_prime 19 (by norm_num) (by decide) (by norm_num)

/-- Value $C_G(\mathbb{Z}_{20}) = 96$. -/
theorem numGeneralizedClasses_zmod_20 : numGeneralizedClasses (ZMod 20) = 96 := by
  rw [show (20 : ℕ) = 4 * 5 by rfl, numGeneralizedClasses_zmod_mul_of_coprime (by decide),
    numGeneralizedClasses_zmod_4, numGeneralizedClasses_zmod_5]

/-- Combined verification of all 19 entries `(n, C_G(ZMod n))` for `2 ≤ n ≤ 20`. -/
theorem numGeneralizedClasses_icgen_table :
    ([(2, 5), (3, 8), (4, 8), (5, 12), (6, 40), (7, 18), (8, 16), (9, 18), (10, 60),
      (11, 22), (12, 64), (13, 32), (14, 90), (15, 96), (16, 32), (17, 36), (18, 90),
      (19, 42), (20, 96)] : List (ℕ × ℕ)).Forall
        fun p => numGeneralizedClasses (ZMod p.1) = p.2 := by
  simp [numGeneralizedClasses_zmod_2, numGeneralizedClasses_zmod_3, numGeneralizedClasses_zmod_4,
    numGeneralizedClasses_zmod_5, numGeneralizedClasses_zmod_6, numGeneralizedClasses_zmod_7,
    numGeneralizedClasses_zmod_8, numGeneralizedClasses_zmod_9, numGeneralizedClasses_zmod_10,
    numGeneralizedClasses_zmod_11, numGeneralizedClasses_zmod_12, numGeneralizedClasses_zmod_13,
    numGeneralizedClasses_zmod_14, numGeneralizedClasses_zmod_15, numGeneralizedClasses_zmod_16,
    numGeneralizedClasses_zmod_17, numGeneralizedClasses_zmod_18, numGeneralizedClasses_zmod_19,
    numGeneralizedClasses_zmod_20]

end ICgenTable

section ICz4Table

/-- The 12 short-form class leaders `(a, b)` over `ZMod 5`. -/
def icz4Leaders : List (ZMod 5 × ZMod 5) :=
  [(0, 1), (1, 0), (1, 1), (1, 2), (0, 2), (2, 0),
   (2, 1), (3, 0), (3, 2), (4, 0), (4, 1), (4, 2)]

/-- Definitional unfolding of `icz4Leaders`. -/
theorem icz4Leaders_def :
    icz4Leaders = [(0, 1), (1, 0), (1, 1), (1, 2), (0, 2), (2, 0),
      (2, 1), (3, 0), (3, 2), (4, 0), (4, 1), (4, 2)] := by
  rfl

/-- Full tabulated data `(a, b, numIsomReducedCurves, autOrder, numAffinePoints)` over `ZMod 5`. -/
def icz4Table : List (ZMod 5 × ZMod 5 × ℕ × ℕ × ℕ) :=
  [(0, 1, 2, 2, 5), (1, 0, 1, 4, 3), (1, 1, 2, 2, 8), (1, 2, 2, 2, 3),
   (0, 2, 2, 2, 5), (2, 0, 1, 4, 1), (2, 1, 2, 2, 6), (3, 0, 1, 4, 9),
   (3, 2, 2, 2, 4), (4, 0, 1, 4, 7), (4, 1, 2, 2, 7), (4, 2, 2, 2, 2)]

/-- Definitional unfolding of `icz4Table`. -/
theorem icz4Table_def :
    icz4Table =
      [(0, 1, 2, 2, 5), (1, 0, 1, 4, 3), (1, 1, 2, 2, 8), (1, 2, 2, 2, 3),
       (0, 2, 2, 2, 5), (2, 0, 1, 4, 1), (2, 1, 2, 2, 6), (3, 0, 1, 4, 9),
       (3, 2, 2, 2, 4), (4, 0, 1, 4, 7), (4, 1, 2, 2, 7), (4, 2, 2, 2, 2)] := by
  rfl

private lemma zmod5_isUnit_two : IsUnit (2 : ZMod 5) :=
  (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)

private lemma zmod5_isUnit_three : IsUnit (3 : ZMod 5) :=
  (ZMod.isUnit_iff_coprime 3 5).mpr (by decide)

private lemma zmod5_shortCurve_isElliptic_iff (a b : ZMod 5) :
    (shortCurve a b).IsElliptic ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [shortCurve_isElliptic_iff_isUnit_of_isUnit_two zmod5_isUnit_two, isUnit_iff_ne_zero]

private lemma zmod5_shortCurve_not_rel_iff (a₁ b₁ a₂ b₂ : ZMod 5)
    (h₁ : (shortCurve a₁ b₁).IsElliptic) (h₂ : (shortCurve a₂ b₂).IsElliptic) :
    ¬ (generalizedSetoid (ZMod 5)).r ⟨shortCurve a₁ b₁, h₁⟩ ⟨shortCurve a₂ b₂, h₂⟩ ↔
      ∀ v : ZMod 5, v ≠ 0 → ¬ (v ^ 4 * a₁ = a₂ ∧ v ^ 6 * b₁ = b₂) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [generalizedSetoid_iff]
  dsimp only
  rw [exists_variableChange_iff_exists_scaleHom zmod5_isUnit_two zmod5_isUnit_three]
  simp only [VariableChange.scaleHom_smul_shortCurve]
  have heq : ∀ x₁ y₁ x₂ y₂ : ZMod 5,
      shortCurve x₁ y₁ = shortCurve x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := fun x₁ y₁ x₂ y₂ =>
    ⟨fun h => ⟨by simpa [shortCurve_a₄] using congrArg WeierstrassCurve.a₄ h,
               by simpa [shortCurve_a₆] using congrArg WeierstrassCurve.a₆ h⟩,
     fun ⟨hx, hy⟩ => by rw [hx, hy]⟩
  simp_rw [heq]
  constructor
  · intro h v hv ⟨h4, h6⟩
    exact h ⟨(Units.mk0 v hv)⁻¹, by simpa using h4, by simpa using h6⟩
  · rintro h ⟨u, h4, h6⟩
    exact h (u⁻¹ : (ZMod 5)ˣ) (Units.ne_zero u⁻¹) ⟨h4, h6⟩

private lemma zmod5_natCard_autGroup (a b : ZMod 5) (hell : (shortCurve a b).IsElliptic) :
    Nat.card (shortCurve a b).autGroup = if b = 0 then 4 else 2 := by
  split_ifs with hb
  · subst hb
    have h := natCard_autGroup_shortCurve_zero_right_zmod_prime_pow (p := 5) (m := 1)
      (by norm_num) (by decide) (by decide) (by simpa using hell)
    simpa using h
  · by_cases ha : a = 0
    · subst ha
      have h := natCard_autGroup_shortCurve_zero_left_zmod_prime_pow (p := 5) (m := 1)
        (by norm_num) (by decide) (by decide) (by simpa using hell)
      simpa using h
    · have h := natCard_autGroup_shortCurve_ne_zero_zmod_prime_pow (p := 5) (m := 1)
        (by norm_num) (by decide) (by decide) (by simpa using hell) ha hb
      simpa using h

private lemma zmod5_numIsomReducedCurves (a b : ZMod 5) (hell : (shortCurve a b).IsElliptic) :
    numIsomReducedCurves (shortCurve a b) = if b = 0 then 1 else 2 := by
  let _ := hell
  have h := (numIsomReducedCurves_zmod_eq (by decide : Nat.Coprime 5 6) (shortCurve a b)).2
  rw [zmod5_natCard_autGroup a b hell, show Nat.totient 5 = 4 by decide] at h
  by_cases hb : b = 0
  · rw [ite_eq_left_iff.mpr (fun h0 => absurd hb h0)] at h ⊢
    exact h.trans (by decide)
  · rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hb)] at h ⊢
    exact h.trans (by decide)

private lemma zmod5_affine_point_count (a b : ZMod 5) :
    Nat.card { P : ZMod 5 × ZMod 5 // (shortCurve a b).toAffine.Equation P.1 P.2 } =
      (Finset.univ.filter fun P : ZMod 5 × ZMod 5 => P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b).card := by
  let e : { P : ZMod 5 × ZMod 5 // (shortCurve a b).toAffine.Equation P.1 P.2 } ≃
      { P : ZMod 5 × ZMod 5 // P.2 ^ 2 = P.1 ^ 3 + a * P.1 + b } :=
    Equiv.subtypeEquivRight fun P => shortCurve_equation_iff a b P.1 P.2
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- All 12 class leaders in `icz4Leaders` define elliptic curves over `ZMod 5`. -/
theorem icz4Leaders_isElliptic :
    icz4Leaders.Forall fun p => (shortCurve p.1 p.2).IsElliptic := by
  have hdec : icz4Leaders.Forall fun p => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0 := by
    rw [icz4Leaders_def]
    decide
  rw [List.forall_iff_forall_mem] at hdec ⊢
  intro p hp
  exact (zmod5_shortCurve_isElliptic_iff p.1 p.2).mpr (hdec p hp)

/-- All 12 class leaders in `icz4Leaders` are pairwise non-isomorphic under
`generalizedSetoid (ZMod 5)`. -/
theorem icz4Leaders_pairwise_nonisomorphic :
    icz4Leaders.Pairwise fun p₁ p₂ =>
      ∀ (h₁ : (shortCurve p₁.1 p₁.2).IsElliptic) (h₂ : (shortCurve p₂.1 p₂.2).IsElliptic),
        ¬ (generalizedSetoid (ZMod 5)).r ⟨shortCurve p₁.1 p₁.2, h₁⟩ ⟨shortCurve p₂.1 p₂.2, h₂⟩ := by
  have hdec : icz4Leaders.Pairwise fun p₁ p₂ =>
      ∀ v : ZMod 5, v ≠ 0 → ¬ (v ^ 4 * p₁.1 = p₂.1 ∧ v ^ 6 * p₁.2 = p₂.2) := by
    rw [icz4Leaders_def]
    decide
  exact hdec.imp fun {p₁ p₂} h h₁ h₂ =>
    (zmod5_shortCurve_not_rel_iff p₁.1 p₁.2 p₂.1 p₂.2 h₁ h₂).mpr h

/-- Indexed pairwise non-isomorphism of the 12 class leaders over `ZMod 5`. -/
theorem icz4Leaders_fin_pairwise_nonisomorphic :
    ∀ i j : Fin 12, i ≠ j →
      let p₁ := icz4Leaders[i]'(by rw [icz4Leaders_def]; exact i.isLt)
      let p₂ := icz4Leaders[j]'(by rw [icz4Leaders_def]; exact j.isLt)
      ∀ (h₁ : (shortCurve p₁.1 p₁.2).IsElliptic) (h₂ : (shortCurve p₂.1 p₂.2).IsElliptic),
        ¬ (generalizedSetoid (ZMod 5)).r
          ⟨shortCurve p₁.1 p₁.2, h₁⟩ ⟨shortCurve p₂.1 p₂.2, h₂⟩ := by
  intro i j hij p₁ p₂ h₁ h₂
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp icz4Leaders_pairwise_nonisomorphic) i.1 j.1
      (by rw [icz4Leaders_def]; exact i.isLt) (by rw [icz4Leaders_def]; exact j.isLt) hlt h₁ h₂
  · intro hrel
    exact (List.pairwise_iff_getElem.mp icz4Leaders_pairwise_nonisomorphic) j.1 i.1
      (by rw [icz4Leaders_def]; exact j.isLt) (by rw [icz4Leaders_def]; exact i.isLt)
      hlt h₂ h₁ ((generalizedSetoid (ZMod 5)).symm hrel)

/-- Every row `(a, b, nr, aut, pts)` in `icz4Table` satisfies ellipticity,
`numIsomReducedCurves (shortCurve a b) = nr`, `Nat.card (shortCurve a b).autGroup = aut`, and
affine point count
`Nat.card { P : ZMod 5 × ZMod 5 // (shortCurve a b).toAffine.Equation P.1 P.2 } = pts`. -/
theorem icz4Table_verified :
    icz4Table.Forall fun row =>
      let W := shortCurve row.1 row.2.1
      W.IsElliptic ∧
        numIsomReducedCurves W = row.2.2.1 ∧
        Nat.card W.autGroup = row.2.2.2.1 ∧
        Nat.card { P : ZMod 5 × ZMod 5 // W.toAffine.Equation P.1 P.2 } = row.2.2.2.2 := by
  have hdec : icz4Table.Forall fun row =>
      4 * row.1 ^ 3 + 27 * row.2.1 ^ 2 ≠ 0 ∧
      (if row.2.1 = 0 then 1 else 2) = row.2.2.1 ∧
      (if row.2.1 = 0 then 4 else 2) = row.2.2.2.1 ∧
      (Finset.univ.filter fun P : ZMod 5 × ZMod 5 =>
        P.2 ^ 2 = P.1 ^ 3 + row.1 * P.1 + row.2.1).card = row.2.2.2.2 := by
    rw [icz4Table_def]
    decide
  rw [List.forall_iff_forall_mem] at hdec ⊢
  intro row hrow
  obtain ⟨hell0, hnr, haut, hpts⟩ := hdec row hrow
  have hell : (shortCurve row.1 row.2.1).IsElliptic :=
    (zmod5_shortCurve_isElliptic_iff row.1 row.2.1).mpr hell0
  exact ⟨hell,
    (zmod5_numIsomReducedCurves row.1 row.2.1 hell).trans hnr,
    (zmod5_natCard_autGroup row.1 row.2.1 hell).trans haut,
    (zmod5_affine_point_count row.1 row.2.1).trans hpts⟩

/-- The 12 class leaders in `icz4Leaders` form a complete set of representatives for all
generalized Weierstrass isomorphism classes over `ZMod 5`. -/
theorem icz4Leaders_bijective_quotient :
    Function.Bijective fun i : Fin 12 =>
      let p := icz4Leaders[i]'(by rw [icz4Leaders_def]; exact i.isLt)
      let hell : (shortCurve p.1 p.2).IsElliptic :=
        (List.forall_iff_forall_mem.mp icz4Leaders_isElliptic) p (List.getElem_mem _)
      Quotient.mk (generalizedSetoid (ZMod 5)) ⟨shortCurve p.1 p.2, hell⟩ := by
  have hinj : Function.Injective fun i : Fin 12 =>
      let p := icz4Leaders[i]'(by rw [icz4Leaders_def]; exact i.isLt)
      let hell : (shortCurve p.1 p.2).IsElliptic :=
        (List.forall_iff_forall_mem.mp icz4Leaders_isElliptic) p (List.getElem_mem _)
      Quotient.mk (generalizedSetoid (ZMod 5)) ⟨shortCurve p.1 p.2, hell⟩ := by
    intro i j hij
    by_contra hne
    exact icz4Leaders_fin_pairwise_nonisomorphic i j hne _ _ (Quotient.exact hij)
  classical
  have := finite_weierstrassCurve (R := ZMod 5)
  have := Quotient.finite (generalizedSetoid (ZMod 5))
  let _ : Fintype (Quotient (generalizedSetoid (ZMod 5))) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 12) = Fintype.card (Quotient (generalizedSetoid (ZMod 5))) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← numGeneralizedClasses_def,
      numGeneralizedClasses_zmod_5]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

end ICz4Table

end Papers.arxiv_2310_11768
