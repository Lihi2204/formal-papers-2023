module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.SuperCDGA
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2311_02604.Defs

/-!
# Identities in Transposed Poisson Superalgebras

This module formalizes Section 5 (`\label{Theorem 2}`, equations `(\ref{identity 1})` through
`(\ref{identity 6})`) of Viktor Abramov and Olga Liivapuu, *Transposed Poisson superalgebra*
(`arXiv:2311.02604v1`), under standard Lean axioms, together with characteristic-free `2`-scaled
forms, arbitrary-`h` / arbitrary-`y` extensions via parity projections, and a non-abelian
non-vacuity witness on `SemiFreeAlgebra ℂ Unit Bool`.

## Main declarations

- `Papers.arxiv_2311_02604.two_nsmul_identity_one`,
  `Papers.arxiv_2311_02604.identity_one`
- `Papers.arxiv_2311_02604.identity_two_relation_one`,
  `Papers.arxiv_2311_02604.identity_two_super_jacobi`,
  `Papers.arxiv_2311_02604.identity_two_relation_two`,
  `Papers.arxiv_2311_02604.identity_two_relation_five`,
  `Papers.arxiv_2311_02604.identity_two_of_mem`,
  `Papers.arxiv_2311_02604.identity_two`
- `Papers.arxiv_2311_02604.identity_three_of_mem`,
  `Papers.arxiv_2311_02604.identity_three`
- `Papers.arxiv_2311_02604.two_nsmul_identity_four_of_identity_one`,
  `Papers.arxiv_2311_02604.identity_four`
- `Papers.arxiv_2311_02604.identity_five`
- `Papers.arxiv_2311_02604.two_nsmul_identity_six`,
  `Papers.arxiv_2311_02604.identity_six`
- `Papers.arxiv_2311_02604.semiFreePDeriv`,
  `Papers.arxiv_2311_02604.semiFreePDerivLieSuperalgebra`,
  `Papers.arxiv_2311_02604.isTransposedPoissonSuperalgebra_semiFreePDeriv`,
  `Papers.arxiv_2311_02604.semiFreePDeriv_identities_nontrivial`,
  `Papers.arxiv_2311_02604.identity_one_line298_counterexample`,
  `Papers.arxiv_2311_02604.identity_two_relation_four_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2311.02604v1`, Section 5, lines 275–362):
  - `\label{identity 1}` (line 282): `two_nsmul_identity_one`, `identity_one`.
  - `\label{identity 2}` (line 283) and proof lines 307–347:
    `identity_two_relation_one`,
    `identity_two_super_jacobi`,
    `identity_two_relation_two` (`\label{relation 2}` and cyclic shift `\label{relation 3}`),
    `identity_two_relation_five`, `identity_two_of_mem`, `identity_two`
    (holds over any `CommRing R` without `Invertible (2 : R)`).
  - `\label{identity 3}` (line 284): `identity_three_of_mem`, `identity_three`
    (holds over any `CommRing R` without `Invertible (2 : R)`).
  - `\label{identity 4}` (line 285): `two_nsmul_identity_four_of_identity_one`, `identity_four`.
  - `\label{identity 5}` (line 287): `identity_five`
    (holds over any `CommRing R` without `Invertible (2 : R)`).
  - `\label{identity 6}` (line 289): `two_nsmul_identity_six`, `identity_six`.

## Formalization Notes

None in Section 5 theorem statements. Two intermediate proof-text typos in `main.tex` are
refuted on `SemiFreeAlgebra ℂ Unit Bool` while the true identities hold:
- `main.tex:298`: prints `[x, y \cdot x]` in place of `[x, y \cdot z]`
  (`identity_one_line298_counterexample`).
- `main.tex:338-339`: copy-pastes the nested brackets of
  `(\ref{relation 3})` instead of cyclically shifting `(x, y, z) ↦ (z, x, y)`
  (`identity_two_relation_four_counterexample`; repaired by `identity_two_relation_two` and
  `identity_two_relation_five`).
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra

/-! ### Private Algebraic Helpers -/

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma eq_zero_of_two_nsmul (R : Type*) {M : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] {x : M} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
    exact hx
  calc
    x = ⅟(2 : R) • ((2 : R) • x) := (invOf_smul_smul (2 : R) x).symm
    _ = 0 := by rw [h2, smul_zero]

private lemma units_smul_mul_right {G : Type*} [NonUnitalNonAssocRing G] (u : ℤˣ) (a b : G) :
    a * (u • b) = u • (a * b) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma nsmul_units_smul {M : Type*} [AddCommGroup M] (n : ℕ) (u : ℤˣ) (x : M) :
    n • (u • x) = u • (n • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_units_smul_left {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    {𝒜 : ZMod 2 → Submodule R G} [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜]
    (u : ℤˣ) (a b : G) :
    LieSuperalgebra.bracket 𝒜 (u • a) b = u • LieSuperalgebra.bracket 𝒜 a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_units_smul_right {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    {𝒜 : ZMod 2 → Submodule R G} [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜]
    (u : ℤˣ) (a b : G) :
    LieSuperalgebra.bracket 𝒜 a (u • b) = u • LieSuperalgebra.bracket 𝒜 a b := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Left-Nested Graded Jacobi Helper -/

section LieSuperJacobi

private lemma bracket_jacobi_left_cyclic {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    {𝒜 : ZMod 2 → Submodule R G} [DirectSum.Decomposition 𝒜] [LieSuperalgebra R 𝒜]
    {ia ib ic : ZMod 2} {a b c : G}
    (ha : a ∈ 𝒜 ia) (hb : b ∈ 𝒜 ib) (hc : c ∈ 𝒜 ic) :
    koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b) c +
      koszulSign ia ib • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 b c) a +
      koszulSign ib ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 c a) b = 0 := by
  have hcyc := LieSuperalgebra.bracket_jacobi_cyclic 𝒜 ha hb hc
  have hterm : ∀ {ip iq ir : ZMod 2} {p q r : G}, p ∈ 𝒜 ip → q ∈ 𝒜 iq → r ∈ 𝒜 ir →
      koszulSign ip ir • LieSuperalgebra.bracket 𝒜 p (LieSuperalgebra.bracket 𝒜 q r) =
        -(koszulSign ip iq • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 q r) p) := by
    intro ip iq ir p q r hp hq hr
    have hs : koszulSign ip ir * koszulSign ip (iq + ir) = koszulSign ip iq := by
      rcases eq_zero_or_eq_one ip with rfl | rfl <;>
        rcases eq_zero_or_eq_one iq with rfl | rfl <;>
        rcases eq_zero_or_eq_one ir with rfl | rfl <;>
        simp [zmod2_one_add_one]
    rw [LieSuperalgebra.bracket_skew hp (LieSuperalgebra.bracket_mem_grading hq hr),
      smul_neg, smul_smul, hs]
  rw [hterm ha hb hc, hterm hb hc ha, hterm hc ha hb] at hcyc
  have hneg := congrArg Neg.neg hcyc
  rw [neg_zero, koszulSign_comm ic ia] at hneg
  simp only [neg_add, neg_neg] at hneg
  calc
    koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b) c +
        koszulSign ia ib • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 b c) a +
        koszulSign ib ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 c a) b
      = koszulSign ia ib • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 b c) a +
          koszulSign ib ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 c a) b +
          koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b) c := by
        abel
    _ = 0 := hneg

/-- Left-nested graded Jacobi identity applied to a homogeneous triple `(x, y, h * z)`. -/
theorem identity_two_super_jacobi {R G : Type*} [CommRing R] [NonUnitalRing G] [Module R G]
    (𝒜 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [LieSuperalgebra R 𝒜] {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix (ih + iz) •
        LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z) +
      koszulSign ix iy •
        LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y (h * z)) x +
      koszulSign iy (ih + iz) •
        LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 (h * z) x) y = 0 :=
  bracket_jacobi_left_cyclic hx hy (SetLike.mul_mem_graded hh hz)

end LieSuperJacobi

/-! ### Graded Identities in Transposed Poisson Superalgebras -/

section Identities

variable {R G : Type*} [CommRing R] [NonUnitalRing G] [Module R G]
  [IsScalarTower R G G] [SMulCommClass R G G]
  (𝒜 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
  [IsNonUnitalSuperCommutative 𝒜] [LieSuperalgebra R 𝒜]
  [hP : IsTransposedPoissonSuperalgebra R 𝒜]

/-! #### Cyclic Product-Bracket Identity -/

private lemma identity_one_step {ia ib ic : ZMod 2} {a b c : G}
    (ha : a ∈ 𝒜 ia) (hb : b ∈ 𝒜 ib) (hc : c ∈ 𝒜 ic) :
    koszulSign ia ic • ((2 : ℕ) • (a * LieSuperalgebra.bracket 𝒜 b c)) =
      koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (a * b) c -
        koszulSign ib ic • LieSuperalgebra.bracket 𝒜 (c * a) b := by
  have hs : koszulSign ia ic * koszulSign ib ia * koszulSign ia ic * koszulSign ib (ic + ia) =
      koszulSign ib ic := by
    rcases eq_zero_or_eq_one ia with rfl | rfl <;>
      rcases eq_zero_or_eq_one ib with rfl | rfl <;>
      rcases eq_zero_or_eq_one ic with rfl | rfl <;>
      simp [zmod2_one_add_one]
  rw [hP.transposed_compat c hb ha, smul_add, smul_smul,
    IsNonUnitalSuperCommutative.mul_comm_koszul ha hc, bracket_units_smul_right,
    LieSuperalgebra.bracket_skew hb (SetLike.mul_mem_graded hc ha),
    smul_neg, smul_neg, smul_smul, smul_smul, hs, sub_eq_add_neg]

/-- Characteristic-free `2`-scaled graded cyclic product-bracket identity for homogeneous elements
of a transposed Poisson superalgebra. -/
theorem two_nsmul_identity_one {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    (2 : ℕ) •
      (koszulSign ix iz • (x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (y * LieSuperalgebra.bracket 𝒜 z x) +
        koszulSign iy iz • (z * LieSuperalgebra.bracket 𝒜 x y)) = 0 := by
  have h1 := identity_one_step 𝒜 hx hy hz
  have h2 := identity_one_step 𝒜 hy hz hx
  have h3 := identity_one_step 𝒜 hz hx hy
  rw [koszulSign_comm iy ix, koszulSign_comm iz ix] at h2
  rw [koszulSign_comm iz iy] at h3
  simp only [smul_add, nsmul_units_smul]
  rw [h1, h2, h3]
  abel

/-- Graded cyclic product-bracket identity for homogeneous elements of a transposed Poisson
superalgebra over a ring with invertible `2`. -/
theorem identity_one [Invertible (2 : R)] {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • (x * LieSuperalgebra.bracket 𝒜 y z) +
      koszulSign ix iy • (y * LieSuperalgebra.bracket 𝒜 z x) +
      koszulSign iy iz • (z * LieSuperalgebra.bracket 𝒜 x y) = 0 :=
  eq_zero_of_two_nsmul R (two_nsmul_identity_one 𝒜 hx hy hz)

/-! #### Cyclic Bracket-Product and Product-Bracket Identities -/

/-- First compatibility-Jacobi sum relation for homogeneous elements `(h, x, y, z)`. -/
theorem identity_two_relation_one {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
        koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
        koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y) +
      ((koszulSign ix iz * koszulSign (ix + iy) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z) +
        (koszulSign ix iy * koszulSign (iy + iz) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y z) (h * x) +
        (koszulSign iy iz * koszulSign (iz + ix) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 z x) (h * y)) = 0 := by
  have c1 := congrArg (koszulSign ix iz • ·)
    (hP.transposed_compat z (LieSuperalgebra.bracket_mem_grading hx hy) hh)
  have c2 := congrArg (koszulSign ix iy • ·)
    (hP.transposed_compat x (LieSuperalgebra.bracket_mem_grading hy hz) hh)
  have c3 := congrArg (koszulSign iy iz • ·)
    (hP.transposed_compat y (LieSuperalgebra.bracket_mem_grading hz hx) hh)
  simp only [smul_add, smul_smul, ← nsmul_units_smul] at c1 c2 c3
  have hsum := congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd c1 c2) c3
  have hlhs :
      (2 : ℕ) •
        (koszulSign ix iz •
            (h * LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) z) +
          koszulSign ix iy •
            (h * LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y z) x) +
          koszulSign iy iz •
            (h * LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 z x) y)) = 0 := by
    rw [← units_smul_mul_right, ← units_smul_mul_right, ← units_smul_mul_right, ← mul_add,
      ← mul_add, bracket_jacobi_left_cyclic hx hy hz, mul_zero, smul_zero]
  simp only [smul_add] at hlhs
  rw [hlhs] at hsum
  calc
    (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
        koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
        koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y) +
      ((koszulSign ix iz * koszulSign (ix + iy) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z) +
        (koszulSign ix iy * koszulSign (iy + iz) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y z) (h * x) +
        (koszulSign iy iz * koszulSign (iz + ix) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 z x) (h * y))
      = (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
          (koszulSign ix iz * koszulSign (ix + iy) ih) •
            LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z)) +
        (koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
          (koszulSign ix iy * koszulSign (iy + iz) ih) •
            LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y z) (h * x)) +
        (koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y +
          (koszulSign iy iz * koszulSign (iz + ix) ih) •
            LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 z x) (h * y)) := by abel
    _ = 0 := hsum.symm

/-- Second compatibility-Jacobi elimination relation for homogeneous elements `(h, x, y, z)`. -/
theorem identity_two_relation_two {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign iy ih • LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z) +
      koszulSign (iy + iz + ih) ix •
        ((2 : ℕ) • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x -
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 (h * y) z) x) +
      (koszulSign iy iz * koszulSign (iz + ih) ix) •
        LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 (h * z) x) y = 0 := by
  have hyhz : LieSuperalgebra.bracket 𝒜 y (h * z) =
      koszulSign iy ih •
        ((2 : ℕ) • (h * LieSuperalgebra.bracket 𝒜 y z) -
          LieSuperalgebra.bracket 𝒜 (h * y) z) := by
    have hsub := eq_sub_of_add_eq' (hP.transposed_compat z hy hh).symm
    calc
      LieSuperalgebra.bracket 𝒜 y (h * z)
        = (koszulSign iy ih * koszulSign iy ih) • LieSuperalgebra.bracket 𝒜 y (h * z) := by
          rw [koszulSign_mul_self, one_smul]
      _ = koszulSign iy ih • (koszulSign iy ih • LieSuperalgebra.bracket 𝒜 y (h * z)) := by
          rw [smul_smul]
      _ = _ := by rw [hsub]
  have hs1 : (koszulSign ix iz * koszulSign (ix + iy) ih) * koszulSign ix (ih + iz) =
      koszulSign iy ih := by
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one ix with rfl | rfl <;>
      rcases eq_zero_or_eq_one iy with rfl | rfl <;>
      rcases eq_zero_or_eq_one iz with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hs2 :
      (koszulSign ix iz * koszulSign (ix + iy) ih) * (koszulSign ix iy * koszulSign iy ih) =
        koszulSign (iy + iz + ih) ix := by
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one ix with rfl | rfl <;>
      rcases eq_zero_or_eq_one iy with rfl | rfl <;>
      rcases eq_zero_or_eq_one iz with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hs3 : (koszulSign ix iz * koszulSign (ix + iy) ih) * koszulSign iy (ih + iz) =
      koszulSign iy iz * koszulSign (iz + ih) ix := by
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one ix with rfl | rfl <;>
      rcases eq_zero_or_eq_one iy with rfl | rfl <;>
      rcases eq_zero_or_eq_one iz with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hjac := congrArg ((koszulSign ix iz * koszulSign (ix + iy) ih) • ·)
    (identity_two_super_jacobi 𝒜 hh hx hy hz)
  rw [hyhz, bracket_units_smul_left, map_sub, map_nsmul] at hjac
  simp only [smul_add, smul_zero, smul_smul] at hjac
  rwa [hs1, hs2, hs3] at hjac

/-- Combined cyclic sum of the compatibility-Jacobi elimination relations, cancelling the nested
bracket terms and producing twice the graded cyclic bracket-product sum. -/
theorem identity_two_relation_five {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    ((koszulSign ix iz * koszulSign (ix + iy) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 x y) (h * z) +
        (koszulSign ix iy * koszulSign (iy + iz) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 y z) (h * x) +
        (koszulSign iy iz * koszulSign (iz + ix) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 z x) (h * y)) +
      (2 : ℕ) •
        (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
          koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
          koszulSign iy iz •
            LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y) = 0 := by
  have r2 := congrArg (koszulSign ix (iz + ih) • ·) (identity_two_relation_two 𝒜 hh hx hy hz)
  have r3 := congrArg (koszulSign iy (ix + ih) • ·) (identity_two_relation_two 𝒜 hh hy hz hx)
  have r4 := congrArg (koszulSign iz (iy + ih) • ·) (identity_two_relation_two 𝒜 hh hz hx hy)
  have hcancel1 : ∀ a b c : ZMod 2,
      koszulSign a (c + ih) * koszulSign b ih = koszulSign a c * koszulSign (a + b) ih := by
    intro a b c
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rcases eq_zero_or_eq_one c with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hcancel2 : ∀ a b c : ZMod 2,
      koszulSign a (c + ih) * koszulSign (b + c + ih) a = koszulSign a b := by
    intro a b c
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rcases eq_zero_or_eq_one c with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hcancel3 : ∀ a b c : ZMod 2,
      koszulSign a (c + ih) * (koszulSign b c * koszulSign (c + ih) a) = koszulSign b c := by
    intro a b c
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one a with rfl | rfl <;>
      rcases eq_zero_or_eq_one b with rfl | rfl <;>
      rcases eq_zero_or_eq_one c with rfl | rfl <;>
      simp [zmod2_one_add_one]
  simp only [smul_add, smul_sub, smul_zero, smul_smul, ← nsmul_units_smul] at r2 r3 r4
  rw [hcancel1 ix iy iz, hcancel2 ix iy iz, hcancel3 ix iy iz] at r2
  rw [hcancel1 iy iz ix, hcancel2 iy iz ix, hcancel3 iy iz ix] at r3
  rw [hcancel1 iz ix iy, hcancel2 iz ix iy, hcancel3 iz ix iy] at r4
  rw [koszulSign_comm iy ix, koszulSign_comm iz ix] at r3
  rw [koszulSign_comm iz iy, koszulSign_comm iz ix] at r4
  have hsum := congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd r2 r3) r4
  rw [add_zero, add_zero] at hsum
  simp only [smul_add, nsmul_units_smul] at hsum ⊢
  rw [← hsum]
  abel

/-- Characteristic-free graded cyclic bracket-product identity for a homogeneous element
`h ∈ 𝒜 ih`. -/
theorem identity_two_of_mem {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
      koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
      koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y = 0 := by
  have r1 := identity_two_relation_one 𝒜 hh hx hy hz
  have r5 := identity_two_relation_five 𝒜 hh hx hy hz
  have hdiff := congrArg₂ HSub.hSub r5 r1
  rw [sub_zero, two_nsmul] at hdiff
  calc
    koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
        koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
        koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y
      = _ := by abel
    _ = 0 := hdiff

/-- Characteristic-free graded cyclic bracket-product identity for an arbitrary element `h : G`
and homogeneous `x, y, z` over any commutative ring `R`. -/
theorem identity_two (h : G) {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
      koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
      koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y = 0 := by
  have h0 := identity_two_of_mem 𝒜 (proj_mem 𝒜 0 h) hx hy hz
  have h1 := identity_two_of_mem 𝒜 (proj_mem 𝒜 1 h) hx hy hz
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 h]
  simp only [add_mul, map_add, LinearMap.add_apply, smul_add]
  have hsum := congrArg₂ HAdd.hAdd h0 h1
  rw [add_zero] at hsum
  rw [← hsum]
  abel

/-- Characteristic-free graded cyclic product-bracket identity for a homogeneous element
`h ∈ 𝒜 ih`. -/
theorem identity_three_of_mem {ih ix iy iz : ZMod 2} {h x y z : G}
    (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * x) (LieSuperalgebra.bracket 𝒜 y z) +
      koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * y) (LieSuperalgebra.bracket 𝒜 z x) +
      koszulSign iy iz •
        LieSuperalgebra.bracket 𝒜 (h * z) (LieSuperalgebra.bracket 𝒜 x y) = 0 := by
  have r1 := identity_two_relation_one 𝒜 hh hx hy hz
  rw [identity_two_of_mem 𝒜 hh hx hy hz, zero_add] at r1
  have hflip : ∀ {ia ib ic : ZMod 2} {a b c : G}, a ∈ 𝒜 ia → b ∈ 𝒜 ib → c ∈ 𝒜 ic →
      (koszulSign ia ic * koszulSign (ia + ib) ih) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b) (h * c) =
        -(koszulSign ib ic •
          LieSuperalgebra.bracket 𝒜 (h * c) (LieSuperalgebra.bracket 𝒜 a b)) := by
    intro ia ib ic a b c ha hb hc
    have hs : (koszulSign ia ic * koszulSign (ia + ib) ih) * koszulSign (ia + ib) (ih + ic) =
        koszulSign ib ic := by
      rcases eq_zero_or_eq_one ih with rfl | rfl <;>
        rcases eq_zero_or_eq_one ia with rfl | rfl <;>
        rcases eq_zero_or_eq_one ib with rfl | rfl <;>
        rcases eq_zero_or_eq_one ic with rfl | rfl <;>
        simp [zmod2_one_add_one]
    rw [LieSuperalgebra.bracket_skew (LieSuperalgebra.bracket_mem_grading ha hb)
        (SetLike.mul_mem_graded hh hc),
      smul_neg, smul_smul, hs]
  have f1 := hflip hx hy hz
  have f2 := hflip hy hz hx
  have f3 := hflip hz hx hy
  rw [koszulSign_comm iy ix] at f2
  rw [koszulSign_comm iz iy] at f3
  rw [f1, f2, f3] at r1
  have hneg := congrArg Neg.neg r1
  rw [neg_zero, koszulSign_comm iz ix] at hneg
  simp only [neg_add, neg_neg] at hneg
  rw [← hneg]
  abel

/-- Characteristic-free graded cyclic product-bracket identity for an arbitrary element `h : G`
and homogeneous `x, y, z` over any commutative ring `R`. -/
theorem identity_three (h : G) {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * x) (LieSuperalgebra.bracket 𝒜 y z) +
      koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * y) (LieSuperalgebra.bracket 𝒜 z x) +
      koszulSign iy iz •
        LieSuperalgebra.bracket 𝒜 (h * z) (LieSuperalgebra.bracket 𝒜 x y) = 0 := by
  have h0 := identity_three_of_mem 𝒜 (proj_mem 𝒜 0 h) hx hy hz
  have h1 := identity_three_of_mem 𝒜 (proj_mem 𝒜 1 h) hx hy hz
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 h]
  simp only [add_mul, map_add, LinearMap.add_apply, smul_add]
  have hsum := congrArg₂ HAdd.hAdd h0 h1
  rw [add_zero] at hsum
  rw [← hsum]
  abel

/-! #### Cyclic Product-of-Brackets Identity -/

private lemma identity_four_step {ih ia ib ic : ZMod 2} {h a b c : G}
    (hh : h ∈ 𝒜 ih) (ha : a ∈ 𝒜 ia) (hb : b ∈ 𝒜 ib) (hc : c ∈ 𝒜 ic) :
    koszulSign ib ic •
        ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 h c * LieSuperalgebra.bracket 𝒜 a b)) =
      koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 a b) c +
        LieSuperalgebra.bracket 𝒜 h (koszulSign ia ic • (LieSuperalgebra.bracket 𝒜 a b * c)) := by
  have hs_lhs : (koszulSign (ia + ib) ih * koszulSign ia ic) * koszulSign (ia + ib) (ih + ic) =
      koszulSign ib ic := by
    rcases eq_zero_or_eq_one ih with rfl | rfl <;>
      rcases eq_zero_or_eq_one ia with rfl | rfl <;>
      rcases eq_zero_or_eq_one ib with rfl | rfl <;>
      rcases eq_zero_or_eq_one ic with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hcomp := congrArg ((koszulSign (ia + ib) ih * koszulSign ia ic) • ·)
    (hP.transposed_compat c hh (LieSuperalgebra.bracket_mem_grading ha hb))
  have hlhs :
      (koszulSign (ia + ib) ih * koszulSign ia ic) •
          ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 a b * LieSuperalgebra.bracket 𝒜 h c)) =
        koszulSign ib ic •
          ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 h c * LieSuperalgebra.bracket 𝒜 a b)) := by
    rw [IsNonUnitalSuperCommutative.mul_comm_koszul
        (LieSuperalgebra.bracket_mem_grading ha hb) (LieSuperalgebra.bracket_mem_grading hh hc),
      nsmul_units_smul, smul_smul, hs_lhs]
  have hrhs1 :
      (koszulSign (ia + ib) ih * koszulSign ia ic) •
          LieSuperalgebra.bracket 𝒜 (LieSuperalgebra.bracket 𝒜 a b * h) c =
        koszulSign ia ic • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 a b) c := by
    rw [IsNonUnitalSuperCommutative.mul_comm_koszul
        (LieSuperalgebra.bracket_mem_grading ha hb) hh,
      bracket_units_smul_left, smul_smul, mul_right_comm, koszulSign_mul_self, one_mul]
  have hrhs2 :
      (koszulSign (ia + ib) ih * koszulSign ia ic) •
          (koszulSign ih (ia + ib) •
            LieSuperalgebra.bracket 𝒜 h (LieSuperalgebra.bracket 𝒜 a b * c)) =
        LieSuperalgebra.bracket 𝒜 h (koszulSign ia ic • (LieSuperalgebra.bracket 𝒜 a b * c)) := by
    rw [smul_smul, koszulSign_comm ih (ia + ib), mul_right_comm, koszulSign_mul_self, one_mul,
      bracket_units_smul_right]
  simp only [smul_add] at hcomp
  rw [hlhs, hrhs1, hrhs2] at hcomp
  exact hcomp

private lemma two_nsmul_identity_four_of_mem_of_identity_one {ih ix iy iz : ZMod 2}
    {h x y z : G} (hh : h ∈ 𝒜 ih) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz)
    (h1 : koszulSign ix iz • (x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (y * LieSuperalgebra.bracket 𝒜 z x) +
        koszulSign iy iz • (z * LieSuperalgebra.bracket 𝒜 x y) = 0) :
    (2 : ℕ) •
      (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 h x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 h y * LieSuperalgebra.bracket 𝒜 z x) +
        koszulSign iy iz •
          (LieSuperalgebra.bracket 𝒜 h z * LieSuperalgebra.bracket 𝒜 x y)) = 0 := by
  have s1 := identity_four_step 𝒜 hh hx hy hz
  have s2 := identity_four_step 𝒜 hh hy hz hx
  have s3 := identity_four_step 𝒜 hh hz hx hy
  rw [koszulSign_comm iz ix, koszulSign_comm iy ix] at s2
  rw [koszulSign_comm iz iy] at s3
  have hsum := congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd s1 s2) s3
  have hrhs1 := identity_two_of_mem 𝒜 hh hx hy hz
  have hcomm : ∀ {ia ib ic : ZMod 2} {a b c : G}, a ∈ 𝒜 ia → b ∈ 𝒜 ib → c ∈ 𝒜 ic →
      koszulSign ia ic • (LieSuperalgebra.bracket 𝒜 a b * c) =
        koszulSign ib ic • (c * LieSuperalgebra.bracket 𝒜 a b) := by
    intro ia ib ic a b c ha hb hc
    rw [IsNonUnitalSuperCommutative.mul_comm_koszul
        (LieSuperalgebra.bracket_mem_grading ha hb) hc,
      smul_smul, koszulSign_add_left, ← mul_assoc, koszulSign_mul_self, one_mul]
  have hrhs2 :
      LieSuperalgebra.bracket 𝒜 h (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 x y * z)) +
        LieSuperalgebra.bracket 𝒜 h (koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 y z * x)) +
        LieSuperalgebra.bracket 𝒜 h (koszulSign iy iz • (LieSuperalgebra.bracket 𝒜 z x * y)) =
        0 := by
    have t1 := hcomm hx hy hz
    have t2 := hcomm hy hz hx
    have t3 := hcomm hz hx hy
    rw [koszulSign_comm iy ix, koszulSign_comm iz ix] at t2
    rw [koszulSign_comm iz iy] at t3
    rw [t1, t2, t3, ← map_add, ← map_add]
    have h1' : koszulSign iy iz • (z * LieSuperalgebra.bracket 𝒜 x y) +
        koszulSign ix iz • (x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (y * LieSuperalgebra.bracket 𝒜 z x) = 0 := by
      rw [← h1]
      abel
    rw [h1', map_zero]
  have hlhs :
      koszulSign iy iz •
          ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 h z * LieSuperalgebra.bracket 𝒜 x y)) +
        koszulSign ix iz •
          ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 h x * LieSuperalgebra.bracket 𝒜 y z)) +
        koszulSign ix iy •
          ((2 : ℕ) • (LieSuperalgebra.bracket 𝒜 h y * LieSuperalgebra.bracket 𝒜 z x)) =
        (2 : ℕ) •
          (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 h x * LieSuperalgebra.bracket 𝒜 y z) +
            koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 h y * LieSuperalgebra.bracket 𝒜 z x) +
            koszulSign iy iz •
              (LieSuperalgebra.bracket 𝒜 h z * LieSuperalgebra.bracket 𝒜 x y)) := by
    simp only [smul_add, nsmul_units_smul]
    abel
  rw [hlhs] at hsum
  rw [hsum]
  calc
    (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
        LieSuperalgebra.bracket 𝒜 h (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 x y * z)) +
        (koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
          LieSuperalgebra.bracket 𝒜 h (koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 y z * x)))) +
      (koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y +
        LieSuperalgebra.bracket 𝒜 h (koszulSign iy iz • (LieSuperalgebra.bracket 𝒜 z x * y)))
      = (koszulSign ix iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 x y) z +
          koszulSign ix iy • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 y z) x +
          koszulSign iy iz • LieSuperalgebra.bracket 𝒜 (h * LieSuperalgebra.bracket 𝒜 z x) y) +
        (LieSuperalgebra.bracket 𝒜 h (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 x y * z)) +
          LieSuperalgebra.bracket 𝒜 h (koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 y z * x)) +
          LieSuperalgebra.bracket 𝒜 h
            (koszulSign iy iz • (LieSuperalgebra.bracket 𝒜 z x * y))) := by
        abel
    _ = 0 := by rw [hrhs1, hrhs2, add_zero]

/-- Conditional `2`-scaled graded cyclic product-of-brackets identity for an arbitrary element
`h : G`, assuming the cyclic product-bracket identity holds on `(x, y, z)`. -/
theorem two_nsmul_identity_four_of_identity_one (h : G) {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz)
    (h1 : koszulSign ix iz • (x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (y * LieSuperalgebra.bracket 𝒜 z x) +
        koszulSign iy iz • (z * LieSuperalgebra.bracket 𝒜 x y) = 0) :
    (2 : ℕ) •
      (koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 h x * LieSuperalgebra.bracket 𝒜 y z) +
        koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 h y * LieSuperalgebra.bracket 𝒜 z x) +
        koszulSign iy iz • (LieSuperalgebra.bracket 𝒜 h z * LieSuperalgebra.bracket 𝒜 x y)) =
      0 := by
  have h0 := two_nsmul_identity_four_of_mem_of_identity_one 𝒜 (proj_mem 𝒜 0 h) hx hy hz h1
  have h1' := two_nsmul_identity_four_of_mem_of_identity_one 𝒜 (proj_mem 𝒜 1 h) hx hy hz h1
  conv_lhs => rw [← proj_zero_add_proj_one 𝒜 h]
  simp only [map_add, LinearMap.add_apply, add_mul, smul_add]
  have hsum := congrArg₂ HAdd.hAdd h0 h1'
  rw [add_zero] at hsum
  rw [← hsum]
  abel

/-- Graded cyclic product-of-brackets identity for an arbitrary element `h : G` and homogeneous
`x, y, z` over a commutative ring with invertible `2`. -/
theorem identity_four [Invertible (2 : R)] (h : G) {ix iy iz : ZMod 2} {x y z : G}
    (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) (hz : z ∈ 𝒜 iz) :
    koszulSign ix iz • (LieSuperalgebra.bracket 𝒜 h x * LieSuperalgebra.bracket 𝒜 y z) +
      koszulSign ix iy • (LieSuperalgebra.bracket 𝒜 h y * LieSuperalgebra.bracket 𝒜 z x) +
      koszulSign iy iz • (LieSuperalgebra.bracket 𝒜 h z * LieSuperalgebra.bracket 𝒜 x y) = 0 :=
  eq_zero_of_two_nsmul R
    (two_nsmul_identity_four_of_identity_one 𝒜 h hx hy hz (identity_one 𝒜 hx hy hz))

/-! #### Double-Product Bracket and Four-Factor Cyclic Identities -/

/-- Characteristic-free graded double-product bracket identity for homogeneous `u, v, x` and an
arbitrary element `y : G` over any commutative ring `R`. -/
theorem identity_five {iu iv ix : ZMod 2} {u v x : G} (y : G)
    (hu : u ∈ 𝒜 iu) (hv : v ∈ 𝒜 iv) (hx : x ∈ 𝒜 ix) :
    (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y) =
      koszulSign ix iv • LieSuperalgebra.bracket 𝒜 (u * x) (v * y) +
        koszulSign iu (ix + iv) • LieSuperalgebra.bracket 𝒜 (v * x) (u * y) := by
  refine add_right_cancel (b := (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y)) ?_
  have hs1 : koszulSign ix iv * koszulSign ix iu = koszulSign ix (iv + iu) := by
    rcases eq_zero_or_eq_one iu with rfl | rfl <;>
      rcases eq_zero_or_eq_one iv with rfl | rfl <;>
      rcases eq_zero_or_eq_one ix with rfl | rfl <;>
      simp [zmod2_one_add_one]
  have hs2 : koszulSign (iv + ix) iu = koszulSign iu (ix + iv) := by
    rw [koszulSign_comm, add_comm iv ix]
  have hstep1 :
      (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y) +
          (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y) =
        (2 : ℕ) • (u * LieSuperalgebra.bracket 𝒜 (v * x) y) +
          koszulSign ix iv • ((2 : ℕ) • (u * LieSuperalgebra.bracket 𝒜 x (v * y))) := by
    calc
      (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y) +
          (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y)
        = (2 : ℕ) • (u * ((2 : ℕ) • (v * LieSuperalgebra.bracket 𝒜 x y))) := by
          simp only [two_nsmul, mul_add, mul_assoc]
      _ = (2 : ℕ) • (u * (LieSuperalgebra.bracket 𝒜 (v * x) y +
            koszulSign ix iv • LieSuperalgebra.bracket 𝒜 x (v * y))) := by
          rw [hP.transposed_compat y hx hv]
      _ = (2 : ℕ) • (u * LieSuperalgebra.bracket 𝒜 (v * x) y) +
            koszulSign ix iv • ((2 : ℕ) • (u * LieSuperalgebra.bracket 𝒜 x (v * y))) := by
          rw [mul_add, smul_add, units_smul_mul_right, nsmul_units_smul]
  rw [hP.transposed_compat y (SetLike.mul_mem_graded hv hx) hu,
    hP.transposed_compat (v * y) hx hu, smul_add, smul_smul, hs1, hs2,
    ← mul_assoc u v x, ← mul_assoc u v y] at hstep1
  symm
  calc
    (koszulSign ix iv • LieSuperalgebra.bracket 𝒜 (u * x) (v * y) +
        koszulSign iu (ix + iv) • LieSuperalgebra.bracket 𝒜 (v * x) (u * y)) +
      (2 : ℕ) • (u * v * LieSuperalgebra.bracket 𝒜 x y)
      = (koszulSign ix iv • LieSuperalgebra.bracket 𝒜 (u * x) (v * y) +
          koszulSign iu (ix + iv) • LieSuperalgebra.bracket 𝒜 (v * x) (u * y)) +
        (LieSuperalgebra.bracket 𝒜 (u * v * x) y +
          koszulSign ix (iv + iu) • LieSuperalgebra.bracket 𝒜 x (u * v * y)) := by
        rw [add_comm iv iu, hP.transposed_compat y hx (SetLike.mul_mem_graded hu hv)]
    _ = _ := by rw [hstep1]; abel

/-- Characteristic-free `2`-scaled graded four-factor product-bracket cyclic identity for
homogeneous elements of a transposed Poisson superalgebra. -/
theorem two_nsmul_identity_six {iu iv ix iy : ZMod 2} {u v x y : G}
    (hu : u ∈ 𝒜 iu) (hv : v ∈ 𝒜 iv) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) :
    (2 : ℕ) •
      (koszulSign iu (iy + iv) • (x * LieSuperalgebra.bracket 𝒜 u (y * v)) +
        koszulSign iv (ix + iy) • (v * LieSuperalgebra.bracket 𝒜 (x * y) u) +
        koszulSign ix (iy + iv) • (y * LieSuperalgebra.bracket 𝒜 v x * u)) = 0 := by
  have h1 := congrArg (koszulSign iu (iy + iv) • ·) (hP.transposed_compat (y * v) hu hx)
  have h2 := congrArg (koszulSign iv (ix + iy) • ·)
    (hP.transposed_compat u (SetLike.mul_mem_graded hx hy) hv)
  have h5 := congrArg ((koszulSign ix (iy + iv) * koszulSign iu (iv + ix)) • ·)
    (identity_five 𝒜 x hy hu hv)
  simp only [smul_add, smul_smul, ← nsmul_units_smul] at h1 h2 h5
  have hs1 : koszulSign iu (iy + iv) * koszulSign iu ix = koszulSign iu (ix + iy + iv) := by
    rw [← koszulSign_add_right, add_comm (iy + iv) ix, add_assoc]
  have hs2 : koszulSign iv (ix + iy) * koszulSign (ix + iy) iv = 1 := by
    rw [koszulSign_comm (ix + iy) iv, koszulSign_mul_self]
  have hcancel12 :
      koszulSign iu (ix + iy + iv) • LieSuperalgebra.bracket 𝒜 u (x * (y * v)) +
        koszulSign iv (ix + iy) • LieSuperalgebra.bracket 𝒜 (v * (x * y)) u = 0 := by
    have hsu : koszulSign iu (ix + iy + iv) * koszulSign iu (ix + (iy + iv)) = 1 := by
      rw [← add_assoc, koszulSign_mul_self]
    have hsv : koszulSign iv (ix + iy) * koszulSign iv (ix + iy) = 1 := koszulSign_mul_self _ _
    rw [LieSuperalgebra.bracket_skew hu
        (SetLike.mul_mem_graded hx (SetLike.mul_mem_graded hy hv)),
      smul_neg, smul_smul, hsu, one_smul,
      IsNonUnitalSuperCommutative.mul_comm_koszul hv (SetLike.mul_mem_graded hx hy),
      bracket_units_smul_left, smul_smul, hsv, one_smul, mul_assoc x y v, neg_add_cancel]
  have hterm3 :
      (2 : ℕ) •
          ((koszulSign ix (iy + iv) * koszulSign iu (iv + ix)) •
            (y * u * LieSuperalgebra.bracket 𝒜 v x)) =
        (2 : ℕ) • (koszulSign ix (iy + iv) • (y * LieSuperalgebra.bracket 𝒜 v x * u)) := by
    have hs3 : (koszulSign ix (iy + iv) * koszulSign iu (iv + ix)) * koszulSign iu (iv + ix) =
        koszulSign ix (iy + iv) := by
      rw [mul_assoc, koszulSign_mul_self, mul_one]
    rw [mul_assoc y u, IsNonUnitalSuperCommutative.mul_comm_koszul hu
        (LieSuperalgebra.bracket_mem_grading hv hx),
      units_smul_mul_right, smul_smul, hs3, mul_assoc]
  have hswap1 :
      koszulSign iu (iy + iv) • LieSuperalgebra.bracket 𝒜 (x * u) (y * v) =
        -((koszulSign ix (iy + iv) * koszulSign iu (iv + ix)) * koszulSign iv iu) •
          LieSuperalgebra.bracket 𝒜 (y * v) (u * x) := by
    have hs : koszulSign iu (iy + iv) * koszulSign ix iu * koszulSign (iu + ix) (iy + iv) =
        koszulSign ix (iy + iv) * koszulSign iu (iv + ix) * koszulSign iv iu := by
      rcases eq_zero_or_eq_one iu with rfl | rfl <;>
        rcases eq_zero_or_eq_one iv with rfl | rfl <;>
        rcases eq_zero_or_eq_one ix with rfl | rfl <;>
        rcases eq_zero_or_eq_one iy with rfl | rfl <;>
        simp [zmod2_one_add_one]
    rw [IsNonUnitalSuperCommutative.mul_comm_koszul hx hu, bracket_units_smul_left,
      LieSuperalgebra.bracket_skew (SetLike.mul_mem_graded hu hx) (SetLike.mul_mem_graded hy hv),
      smul_neg, smul_neg, smul_smul, smul_smul, Units.neg_smul, neg_inj, hs]
  have hswap2 :
      LieSuperalgebra.bracket 𝒜 (x * y) (v * u) =
        -((koszulSign ix (iy + iv) * koszulSign iu (iv + ix)) * koszulSign iy (iv + iu)) •
          LieSuperalgebra.bracket 𝒜 (u * v) (y * x) := by
    have hs : koszulSign ix iy * koszulSign iv iu * koszulSign (iy + ix) (iu + iv) =
        koszulSign ix (iy + iv) * koszulSign iu (iv + ix) * koszulSign iy (iv + iu) := by
      rcases eq_zero_or_eq_one iu with rfl | rfl <;>
        rcases eq_zero_or_eq_one iv with rfl | rfl <;>
        rcases eq_zero_or_eq_one ix with rfl | rfl <;>
        rcases eq_zero_or_eq_one iy with rfl | rfl <;>
        simp [zmod2_one_add_one]
    rw [IsNonUnitalSuperCommutative.mul_comm_koszul hx hy,
      IsNonUnitalSuperCommutative.mul_comm_koszul hv hu, bracket_units_smul_left,
      bracket_units_smul_right,
      LieSuperalgebra.bracket_skew (SetLike.mul_mem_graded hy hx) (SetLike.mul_mem_graded hu hv),
      smul_neg, smul_neg, smul_smul, smul_smul, Units.neg_smul, neg_inj, hs]
  rw [hs1] at h1
  rw [hs2, one_smul] at h2
  rw [hterm3] at h5
  have hsum12 := congrArg₂ HAdd.hAdd h1 h2
  have hsum12' :
      (2 : ℕ) • (koszulSign iu (iy + iv) • (x * LieSuperalgebra.bracket 𝒜 u (y * v)) +
          koszulSign iv (ix + iy) • (v * LieSuperalgebra.bracket 𝒜 (x * y) u)) =
        koszulSign iu (iy + iv) • LieSuperalgebra.bracket 𝒜 (x * u) (y * v) +
          LieSuperalgebra.bracket 𝒜 (x * y) (v * u) := by
    calc
      (2 : ℕ) • (koszulSign iu (iy + iv) • (x * LieSuperalgebra.bracket 𝒜 u (y * v)) +
          koszulSign iv (ix + iy) • (v * LieSuperalgebra.bracket 𝒜 (x * y) u))
        = (2 : ℕ) • (koszulSign iu (iy + iv) • (x * LieSuperalgebra.bracket 𝒜 u (y * v))) +
          (2 : ℕ) • (koszulSign iv (ix + iy) • (v * LieSuperalgebra.bracket 𝒜 (x * y) u)) :=
          smul_add _ _ _
      _ = (koszulSign iu (iy + iv) • LieSuperalgebra.bracket 𝒜 (x * u) (y * v) +
            LieSuperalgebra.bracket 𝒜 (x * y) (v * u)) +
          (koszulSign iu (ix + iy + iv) • LieSuperalgebra.bracket 𝒜 u (x * (y * v)) +
            koszulSign iv (ix + iy) • LieSuperalgebra.bracket 𝒜 (v * (x * y)) u) := by
          rw [hsum12]; abel
      _ = _ := by rw [hcancel12, add_zero]
  rw [hswap1, hswap2] at hsum12'
  simp only [Units.neg_smul, smul_add] at hsum12'
  rw [smul_add, smul_add, hsum12', h5]
  abel

/-- Graded four-factor product-bracket cyclic identity for homogeneous elements of a transposed
Poisson superalgebra over a commutative ring with invertible `2`. -/
theorem identity_six [Invertible (2 : R)] {iu iv ix iy : ZMod 2} {u v x y : G}
    (hu : u ∈ 𝒜 iu) (hv : v ∈ 𝒜 iv) (hx : x ∈ 𝒜 ix) (hy : y ∈ 𝒜 iy) :
    koszulSign iu (iy + iv) • (x * LieSuperalgebra.bracket 𝒜 u (y * v)) +
      koszulSign iv (ix + iy) • (v * LieSuperalgebra.bracket 𝒜 (x * y) u) +
      koszulSign ix (iy + iv) • (y * LieSuperalgebra.bracket 𝒜 v x * u) = 0 :=
  eq_zero_of_two_nsmul R (two_nsmul_identity_six 𝒜 hu hv hx hy)

end Identities

/-! ### Non-Abelian Intended-Domain Non-Vacuity Witness on `SemiFreeAlgebra ℂ Unit Bool` -/

section NonVacuityWitness

private lemma mem_semiFreeGrading_induction {R ι₀ ι₁ : Type*} [CommRing R] {i : ZMod 2}
    (P : SemiFreeAlgebra R ι₀ ι₁ → Prop)
    (htmul : ∀ (p : MvPolynomial ι₀ R) (w : ExteriorAlgebra R (ι₁ →₀ R)),
      w ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R (ι₁ →₀ R)) i → P (p ⊗ₜ[R] w))
    (hadd : ∀ x y, P x → P y → P (x + y))
    {a : SemiFreeAlgebra R ι₀ ι₁} (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) : P a := by
  rw [semiFreeGrading_def] at ha
  obtain ⟨t, rfl⟩ := Submodule.toBaseChange_surjective' _ _ ha
  clear ha
  induction t using TensorProduct.inductionOn with
  | tmul p w =>
    rw [Submodule.coe_toBaseChange_tmul]
    exact htmul p w.1 w.2
  | add _ _ hx hy =>
    rw [map_add, Submodule.coe_add]
    exact hadd _ _ hx hy

/-- The canonical even partial-derivative endomorphism `∂ₓ ⊗ id` on
`SemiFreeAlgebra ℂ Unit Bool`. -/
noncomputable def semiFreePDeriv :
    SemiFreeAlgebra ℂ Unit Bool →ₗ[ℂ] SemiFreeAlgebra ℂ Unit Bool :=
  TensorProduct.map (MvPolynomial.pderiv ()).toLinearMap LinearMap.id

/-- Definitional unfolding of `semiFreePDeriv`. -/
theorem semiFreePDeriv_def :
    semiFreePDeriv =
      TensorProduct.map (MvPolynomial.pderiv (R := ℂ) ()).toLinearMap LinearMap.id := by rfl

@[simp, grind =]
theorem semiFreePDeriv_tmul (p : MvPolynomial Unit ℂ) (w : ExteriorAlgebra ℂ (Bool →₀ ℂ)) :
    semiFreePDeriv (p ⊗ₜ[ℂ] w) = (MvPolynomial.pderiv () p) ⊗ₜ[ℂ] w := by rfl

/-- `semiFreePDeriv` is an even superderivation of `(SemiFreeAlgebra ℂ Unit Bool,
semiFreeGrading ℂ Unit Bool)`. -/
theorem isEvenSuperderivation_semiFreePDeriv :
    IsEvenSuperderivation (semiFreeGrading ℂ Unit Bool) semiFreePDeriv := by
  rw [isEvenSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_, fun u v ↦ ?_⟩
  · rw [add_zero]
    exact mem_semiFreeGrading_induction (fun z ↦ semiFreePDeriv z ∈ semiFreeGrading ℂ Unit Bool k)
      (fun p w hw ↦ by
        rw [semiFreePDeriv_tmul]
        exact tmul_mem_semiFreeGrading ℂ Unit Bool _ hw)
      (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) hx
  · induction u using TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ => simp only [add_mul, map_add, hu₁, hu₂]; abel
    | tmul p₁ w₁ =>
      induction v using TensorProduct.inductionOn with
      | add _ _ hv₁ hv₂ => simp only [mul_add, map_add, hv₁, hv₂]; abel
      | tmul p₂ w₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, semiFreePDeriv_tmul, MvPolynomial.pderiv_mul,
          TensorProduct.add_tmul, semiFreePDeriv_tmul, semiFreePDeriv_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The `LieSuperalgebra` structure on `SemiFreeAlgebra ℂ Unit Bool` induced by
`semiFreePDeriv`. -/
@[instance_reducible]
noncomputable def semiFreePDerivLieSuperalgebra :
    LieSuperalgebra ℂ (semiFreeGrading ℂ Unit Bool) :=
  lieSuperalgebraOfEvenDerivation isEvenSuperderivation_semiFreePDeriv

/-- `SemiFreeAlgebra ℂ Unit Bool` equipped with `semiFreePDerivLieSuperalgebra` is a transposed
Poisson superalgebra over `ℂ`. -/
theorem isTransposedPoissonSuperalgebra_semiFreePDeriv :
    @IsTransposedPoissonSuperalgebra ℂ (SemiFreeAlgebra ℂ Unit Bool) _ _ _ _ _
      (semiFreeGrading ℂ Unit Bool) _ _ _ semiFreePDerivLieSuperalgebra :=
  isTransposedPoissonSuperalgebra_of_evenDerivation isEvenSuperderivation_semiFreePDeriv

/-- Local `LieSuperalgebra` instance for `SemiFreeAlgebra ℂ Unit Bool` in the non-vacuity
witness section. -/
noncomputable local instance instLieSuperalgebraSemiFreePDeriv :
    LieSuperalgebra ℂ (semiFreeGrading ℂ Unit Bool) :=
  semiFreePDerivLieSuperalgebra

local instance instIsTransposedPoissonSuperalgebraSemiFreePDeriv :
    IsTransposedPoissonSuperalgebra ℂ (semiFreeGrading ℂ Unit Bool) :=
  isTransposedPoissonSuperalgebra_semiFreePDeriv

private noncomputable def semiFreeTopOddFunctional :
    SemiFreeAlgebra ℂ Unit Bool →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map
      (MvPolynomial.aeval (fun _ : Unit ↦ (1 : ℂ))).toLinearMap
      ((exteriorAugmentation ℂ (Bool →₀ ℂ)).toLinearMap.comp
        ((CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Bool →₀ ℂ)))
            (Finsupp.lapply (R := ℂ) (M := ℂ) true)).comp
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Bool →₀ ℂ)))
            (Finsupp.lapply (R := ℂ) (M := ℂ) false)))))

private lemma semiFreeTopOddFunctional_tmul (p : MvPolynomial Unit ℂ) :
    semiFreeTopOddFunctional
        (p ⊗ₜ[ℂ] (ExteriorAlgebra.ι ℂ (Finsupp.single false (1 : ℂ)) *
          ExteriorAlgebra.ι ℂ (Finsupp.single true (1 : ℂ)))) =
      MvPolynomial.aeval (fun _ : Unit ↦ (1 : ℂ)) p := by
  dsimp only [semiFreeTopOddFunctional]
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (Bool →₀ ℂ)), Finsupp.lapply_apply,
    Finsupp.lapply_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : false ≠ true), one_smul, map_zero, mul_zero, sub_zero,
    CliffordAlgebra.contractLeft_ι (0 : QuadraticForm ℂ (Bool →₀ ℂ)), Finsupp.lapply_apply,
    Finsupp.single_eq_same, map_one, AlgHom.toLinearMap_apply, map_one]
  simp [TensorProduct.lid_tmul]

private lemma semiFreePDeriv_evenGen_unit :
    semiFreePDeriv (evenGen () : SemiFreeAlgebra ℂ Unit Bool) = 1 := by
  rw [evenGen_def, semiFreePDeriv_tmul, MvPolynomial.pderiv_X_self]; rfl

private lemma semiFreePDeriv_evenGen_unit_sq :
    semiFreePDeriv ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen ()) =
      (2 : ℂ) • evenGen () := by
  have hp :
      MvPolynomial.pderiv () ((MvPolynomial.X () : MvPolynomial Unit ℂ) * MvPolynomial.X ()) =
        (2 : ℂ) • MvPolynomial.X () := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one, ← two_smul ℂ]
  rw [evenGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, semiFreePDeriv_tmul, hp,
    TensorProduct.smul_tmul']

private lemma semiFreePDeriv_oddGen_bool (b : Bool) :
    semiFreePDeriv (oddGen b : SemiFreeAlgebra ℂ Unit Bool) = 0 := by
  rw [oddGen_def, semiFreePDeriv_tmul, MvPolynomial.pderiv_one, TensorProduct.zero_tmul]

private lemma semiFreeTopOddFunctional_x0_θ0_θ1 :
    semiFreeTopOddFunctional
        ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * oddGen false * oddGen true) = 1 := by
  have hprod :
      (evenGen () : SemiFreeAlgebra ℂ Unit Bool) * oddGen false * oddGen true =
        (MvPolynomial.X () : MvPolynomial Unit ℂ) ⊗ₜ[ℂ]
          (ExteriorAlgebra.ι ℂ (Finsupp.single false (1 : ℂ)) *
            ExteriorAlgebra.ι ℂ (Finsupp.single true (1 : ℂ))) := by
    simp only [evenGen_def, oddGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [hprod, semiFreeTopOddFunctional_tmul, MvPolynomial.aeval_X]

/-- Non-vacuity and non-abelianness witness: on `SemiFreeAlgebra ℂ Unit Bool` equipped with
`semiFreePDerivLieSuperalgebra`, both `*` and `LieSuperalgebra.bracket` are nonzero, the
individual summands of the graded identities are nonzero, and all six graded identities hold
explicitly on the even and odd generators. -/
theorem semiFreePDeriv_identities_nontrivial :
    let x0 : SemiFreeAlgebra ℂ Unit Bool := evenGen ()
    let θ0 : SemiFreeAlgebra ℂ Unit Bool := oddGen false
    let θ1 : SemiFreeAlgebra ℂ Unit Bool := oddGen true
    (x0 * x0 * θ0 * θ1 ≠ 0) ∧
      (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0 * θ0) (x0 * θ1) ≠ 0) ∧
      (koszulSign (0 : ZMod 2) 1 •
          (θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 (x0 * x0)) ≠ 0) ∧
      (koszulSign (0 : ZMod 2) 1 •
          ((x0 * x0) * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ0 θ1) +
        koszulSign 0 1 •
          (θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 (x0 * x0)) +
        koszulSign 1 1 •
          (θ1 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) θ0) = 0) ∧
      (koszulSign (0 : ZMod 2) 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
            ((x0 * x0) * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) x0 θ0) θ1 +
        koszulSign 0 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
            ((x0 * x0) * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ0 θ1) x0 +
        koszulSign 1 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
            ((x0 * x0) * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 x0) θ0 = 0) ∧
      (koszulSign (0 : ZMod 2) 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) ((x0 * x0) * x0)
            (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ0 θ1) +
        koszulSign 0 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) ((x0 * x0) * θ0)
            (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 x0) +
        koszulSign 1 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) ((x0 * x0) * θ1)
            (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) x0 θ0) = 0) ∧
      (koszulSign (0 : ZMod 2) 1 •
          (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) x0 *
            LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ0 θ1) +
        koszulSign 0 1 •
          (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) θ0 *
            LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 x0) +
        koszulSign 1 1 •
          (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) θ1 *
            LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) x0 θ0) = 0) ∧
      ((2 : ℕ) • (x0 * θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) x0 θ1) =
        koszulSign (0 : ZMod 2) 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) (θ0 * θ1) +
        koszulSign (0 : ZMod 2) (0 + 1) •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (θ0 * x0) (x0 * θ1)) ∧
      (koszulSign (1 : ZMod 2) (0 + 1) •
          (x0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ0 (x0 * θ1)) +
        koszulSign (1 : ZMod 2) (0 + 0) •
          (θ1 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) θ0) +
        koszulSign (0 : ZMod 2) (0 + 1) •
          (x0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 x0 * θ0) = 0) := by
  let x0 : SemiFreeAlgebra ℂ Unit Bool := evenGen ()
  let θ0 : SemiFreeAlgebra ℂ Unit Bool := oddGen false
  let θ1 : SemiFreeAlgebra ℂ Unit Bool := oddGen true
  have hx0 : x0 ∈ semiFreeGrading ℂ Unit Bool 0 := evenGen_mem_zero ()
  have hx0sq : x0 * x0 ∈ semiFreeGrading ℂ Unit Bool 0 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hx0 hx0
  have hθ0 : θ0 ∈ semiFreeGrading ℂ Unit Bool 1 := oddGen_mem_one false
  have hθ1 : θ1 ∈ semiFreeGrading ℂ Unit Bool 1 := oddGen_mem_one true
  have hbasis_ne : ∀ (n : ℕ),
      (MvPolynomial.X () ^ n : MvPolynomial Unit ℂ) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ (Finsupp.single false (1 : ℂ)) *
          ExteriorAlgebra.ι ℂ (Finsupp.single true (1 : ℂ))) ≠ 0 := by
    intro n hzero
    have heval := congrArg semiFreeTopOddFunctional hzero
    rw [semiFreeTopOddFunctional_tmul, map_zero, map_pow, MvPolynomial.aeval_X, one_pow] at heval
    exact one_ne_zero heval
  have hprod_eq : ∀ (n : ℕ),
      (MvPolynomial.X () ^ n : MvPolynomial Unit ℂ) ⊗ₜ[ℂ]
        (ExteriorAlgebra.ι ℂ (Finsupp.single false (1 : ℂ)) *
          ExteriorAlgebra.ι ℂ (Finsupp.single true (1 : ℂ))) =
      x0 ^ n * θ0 * θ1 := by
    intro n
    simp only [x0, θ0, θ1, evenGen_def, oddGen_def, mul_assoc]
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc (MvPolynomial.X () ⊗ₜ[ℂ] (1 : _)), ← ih,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hd_x0 : semiFreePDeriv x0 = 1 := by
    dsimp only [x0]
    rw [evenGen_def, semiFreePDeriv_tmul, MvPolynomial.pderiv_X_self]
    rfl
  have hd_sq : semiFreePDeriv (x0 * x0) = (2 : ℂ) • x0 := by
    have hp :
        MvPolynomial.pderiv () ((MvPolynomial.X () : MvPolynomial Unit ℂ) * MvPolynomial.X ()) =
          (2 : ℂ) • MvPolynomial.X () := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, mul_one, ← two_smul ℂ]
    dsimp only [x0]
    rw [evenGen_def, Algebra.TensorProduct.tmul_mul_tmul, one_mul, semiFreePDeriv_tmul, hp,
      TensorProduct.smul_tmul']
  have hd_θ0 : semiFreePDeriv θ0 = 0 := by
    dsimp only [θ0]
    rw [oddGen_def, semiFreePDeriv_tmul, MvPolynomial.pderiv_one, TensorProduct.zero_tmul]
  have hd_θ1 : semiFreePDeriv θ1 = 0 := by
    dsimp only [θ1]
    rw [oddGen_def, semiFreePDeriv_tmul, MvPolynomial.pderiv_one, TensorProduct.zero_tmul]
  have hbr_eval :
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0 * θ0) (x0 * θ1) =
        -(x0 * x0 * θ0 * θ1) := by
    rw [lieSuperalgebraOfEvenDerivation_bracket, derivationSuperbracket_apply,
      isEvenSuperderivation_semiFreePDeriv.leibniz (x0 * x0) θ0, hd_sq, hd_θ0, mul_zero,
      add_zero, isEvenSuperderivation_semiFreePDeriv.leibniz x0 θ1, hd_x0, hd_θ1, mul_zero,
      add_zero, one_mul, smul_mul_assoc, smul_mul_assoc]
    have hcomm : x0 * θ0 * (x0 * θ1) = x0 * x0 * θ0 * θ1 := by
      rw [mul_assoc x0 θ0, ← mul_assoc θ0 x0 θ1, ← mul_comm_of_mem_zero_left hx0 θ0,
        mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [hcomm, two_smul ℂ, sub_add_eq_sub_sub, sub_self, zero_sub]
  have hterm_id1 :
      koszulSign (0 : ZMod 2) 1 •
          (θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 (x0 * x0)) =
        (2 : ℂ) • (x0 * θ0 * θ1) := by
    have hcomm : θ0 * θ1 * x0 = x0 * θ0 * θ1 := by
      rw [mul_assoc, ← mul_comm_of_mem_zero_left hx0 θ1, ← mul_assoc,
        ← mul_comm_of_mem_zero_left hx0 θ0]
    rw [koszulSign_zero_left, one_smul, lieSuperalgebraOfEvenDerivation_bracket,
      derivationSuperbracket_apply, hd_sq, hd_θ1, zero_mul, sub_zero, mul_smul_comm,
      mul_smul_comm, ← mul_assoc θ0 θ1 x0, hcomm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := hprod_eq 2
    dsimp only [x0, θ0, θ1] at h2 ⊢
    rw [← pow_two (evenGen ()), ← h2]
    exact hbasis_ne 2
  · rw [hbr_eval, neg_ne_zero]
    have h2 := hprod_eq 2
    dsimp only [x0, θ0, θ1] at h2 ⊢
    rw [← pow_two (evenGen ()), ← h2]
    exact hbasis_ne 2
  · rw [hterm_id1]
    intro hzero
    have h1 := congrArg ((2 : ℂ)⁻¹ • ·) hzero
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_zero, ← pow_one x0,
      ← hprod_eq 1] at h1
    exact hbasis_ne 1 h1
  · exact identity_one (semiFreeGrading ℂ Unit Bool) hx0sq hθ0 hθ1
  · exact identity_two (semiFreeGrading ℂ Unit Bool) (x0 * x0) hx0 hθ0 hθ1
  · exact identity_three (semiFreeGrading ℂ Unit Bool) (x0 * x0) hx0 hθ0 hθ1
  · exact identity_four (semiFreeGrading ℂ Unit Bool) (x0 * x0) hx0 hθ0 hθ1
  · exact identity_five (semiFreeGrading ℂ Unit Bool) θ1 hx0 hθ0 hx0
  · exact identity_six (semiFreeGrading ℂ Unit Bool) hθ0 hθ1 hx0 hx0

/-- Counterexample refuting the printed intermediate equation at `main.tex:298` (`[x, y · x]`
instead of `[x, y · z]`) on `SemiFreeAlgebra ℂ Unit Bool` with `(x, y, z) = (x₀², θ₀, θ₁)`. -/
theorem identity_one_line298_counterexample :
    let x0 : SemiFreeAlgebra ℂ Unit Bool := evenGen ()
    let θ0 : SemiFreeAlgebra ℂ Unit Bool := oddGen false
    let θ1 : SemiFreeAlgebra ℂ Unit Bool := oddGen true
    koszulSign (0 : ZMod 2) 1 •
        ((2 : ℕ) • (θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) θ1 (x0 * x0))) ≠
      koszulSign (0 : ZMod 2) 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (θ0 * θ1) (x0 * x0) +
        (koszulSign (0 : ZMod 2) 1 * koszulSign 1 1) •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) (θ0 * (x0 * x0)) := by
  dsimp only
  have hx0 : (evenGen () : SemiFreeAlgebra ℂ Unit Bool) ∈ semiFreeGrading ℂ Unit Bool 0 :=
    evenGen_mem_zero ()
  have hx0sq :
      (evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen () ∈ semiFreeGrading ℂ Unit Bool 0 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hx0 hx0
  have hcomm : (oddGen false : SemiFreeAlgebra ℂ Unit Bool) * oddGen true * evenGen () =
      evenGen () * oddGen false * oddGen true := by
    rw [mul_assoc, ← mul_comm_of_mem_zero_left hx0 (oddGen true), ← mul_assoc,
      ← mul_comm_of_mem_zero_left hx0 (oddGen false)]
  have hbr1 :
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
          ((oddGen false : SemiFreeAlgebra ℂ Unit Bool) * oddGen true) (evenGen () * evenGen ()) =
        (2 : ℂ) • ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * oddGen false * oddGen true) := by
    rw [lieSuperalgebraOfEvenDerivation_bracket, derivationSuperbracket_apply,
      isEvenSuperderivation_semiFreePDeriv.leibniz (oddGen false) (oddGen true),
      semiFreePDeriv_oddGen_bool false, semiFreePDeriv_oddGen_bool true, zero_mul, mul_zero,
      add_zero, zero_mul, sub_zero, semiFreePDeriv_evenGen_unit_sq, mul_smul_comm, hcomm]
  have hbr2 :
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
          ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen ())
          (oddGen false * (evenGen () * evenGen ())) = 0 := by
    have hcomm2 :
        (evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen () * (oddGen false * evenGen ()) =
          evenGen () * (oddGen false * (evenGen () * evenGen ())) := by
      rw [← mul_assoc ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen ()) (oddGen false),
        mul_comm_of_mem_zero_left hx0sq (oddGen false),
        mul_assoc (oddGen false) ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen ()),
        mul_assoc (evenGen ()) (evenGen ()) (evenGen ()),
        ← mul_assoc (oddGen false) (evenGen ()) (evenGen () * evenGen ()),
        ← mul_comm_of_mem_zero_left hx0 (oddGen false), mul_assoc]
    rw [lieSuperalgebraOfEvenDerivation_bracket, derivationSuperbracket_apply,
      isEvenSuperderivation_semiFreePDeriv.leibniz (oddGen false) (evenGen () * evenGen ()),
      semiFreePDeriv_oddGen_bool false, zero_mul, zero_add, semiFreePDeriv_evenGen_unit_sq,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc, hcomm2, sub_self]
  have hlhs :
      koszulSign (0 : ZMod 2) 1 •
          ((2 : ℕ) • ((oddGen false : SemiFreeAlgebra ℂ Unit Bool) *
            LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (oddGen true)
              (evenGen () * evenGen ()))) =
        (4 : ℂ) • ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * oddGen false * oddGen true) := by
    rw [koszulSign_zero_left, one_smul, lieSuperalgebraOfEvenDerivation_bracket,
      derivationSuperbracket_apply, semiFreePDeriv_evenGen_unit_sq, semiFreePDeriv_oddGen_bool true,
      zero_mul, sub_zero, mul_smul_comm, mul_smul_comm, ← mul_assoc (oddGen false) (oddGen true),
      hcomm, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul]
    norm_num
  intro heq
  change koszulSign (0 : ZMod 2) 1 • ((2 : ℕ) •
      ((oddGen false : SemiFreeAlgebra ℂ Unit Bool) *
        LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (oddGen true)
          (evenGen () * evenGen ()))) = _ at heq
  rw [hlhs, hbr1, hbr2, koszulSign_zero_left, one_smul, smul_zero, add_zero] at heq
  have h42 := congrArg semiFreeTopOddFunctional heq
  simp only [map_smul, semiFreeTopOddFunctional_x0_θ0_θ1, smul_eq_mul, mul_one] at h42
  norm_num at h42

/-- Counterexample refuting the displayed `(\ref{relation 4})` (`main.tex:338-339`, whose nested
brackets copy-paste `(\ref{relation 3})`) on `SemiFreeAlgebra ℂ Unit Bool` with
`(h, x, y, z) = (θ₀, θ₁, x₀, x₀²)`. -/
theorem identity_two_relation_four_counterexample :
    let x0 : SemiFreeAlgebra ℂ Unit Bool := evenGen ()
    let θ0 : SemiFreeAlgebra ℂ Unit Bool := oddGen false
    let θ1 : SemiFreeAlgebra ℂ Unit Bool := oddGen true
    koszulSign (1 : ZMod 2) 1 •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
            (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) x0 (x0 * x0)) (θ0 * θ1) +
        koszulSign (1 + 0 + 1 : ZMod 2) 0 •
          ((2 : ℕ) •
              LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
                (θ0 * LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (x0 * x0) θ1) x0 -
            LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
              (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (θ0 * (x0 * x0)) θ1) x0) +
        (koszulSign (1 : ZMod 2) 0 * koszulSign (0 + 1) 0) •
          LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
            (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool) (θ0 * θ1) x0) (x0 * x0) ≠ 0 := by
  dsimp only
  have hx0 : (evenGen () : SemiFreeAlgebra ℂ Unit Bool) ∈ semiFreeGrading ℂ Unit Bool 0 :=
    evenGen_mem_zero ()
  have hx0sq :
      (evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen () ∈ semiFreeGrading ℂ Unit Bool 0 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hx0 hx0
  have hr3 := identity_two_relation_two (semiFreeGrading ℂ Unit Bool)
    (oddGen_mem_one (R := ℂ) (ι₀ := Unit) false) hx0 hx0sq (oddGen_mem_one true)
  simp only [koszulSign_zero_left, koszulSign_zero_right, one_mul, one_smul] at hr3
  have hbr_inner :
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
          (evenGen () : SemiFreeAlgebra ℂ Unit Bool) (evenGen () * evenGen ()) =
        evenGen () * evenGen () := by
    rw [lieSuperalgebraOfEvenDerivation_bracket, derivationSuperbracket_apply,
      semiFreePDeriv_evenGen_unit_sq, semiFreePDeriv_evenGen_unit, one_mul, mul_smul_comm,
      two_smul ℂ, add_sub_cancel_right]
  have hbr_outer :
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
          ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * evenGen ()) (oddGen false * oddGen true) =
        -(2 : ℂ) • ((evenGen () : SemiFreeAlgebra ℂ Unit Bool) * oddGen false * oddGen true) := by
    have hcomm : (evenGen () : SemiFreeAlgebra ℂ Unit Bool) * (oddGen false * oddGen true) =
        evenGen () * oddGen false * oddGen true := (mul_assoc _ _ _).symm
    rw [lieSuperalgebraOfEvenDerivation_bracket, derivationSuperbracket_apply,
      isEvenSuperderivation_semiFreePDeriv.leibniz (oddGen false) (oddGen true),
      semiFreePDeriv_oddGen_bool false, semiFreePDeriv_oddGen_bool true, zero_mul, mul_zero,
      add_zero, mul_zero, zero_sub, semiFreePDeriv_evenGen_unit_sq, smul_mul_assoc, neg_smul,
      hcomm]
  intro hrel4
  rw [koszulSign_one_one, koszulSign_zero_right, koszulSign_zero_right, koszulSign_zero_right,
    Units.neg_smul, one_mul, one_smul, one_smul, one_smul] at hrel4
  have hdiff := congrArg₂ HSub.hSub hr3 hrel4
  rw [sub_zero] at hdiff
  have hsimp : (2 : ℕ) •
      LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
        (LieSuperalgebra.bracket (semiFreeGrading ℂ Unit Bool)
          (evenGen () : SemiFreeAlgebra ℂ Unit Bool) (evenGen () * evenGen ()))
        (oddGen false * oddGen true) = 0 := by
    rw [two_nsmul]
    exact (by abel : _ = _).trans hdiff
  rw [hbr_inner, hbr_outer, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul] at hsimp
  have h4 := congrArg semiFreeTopOddFunctional hsimp
  simp only [map_smul, map_zero, semiFreeTopOddFunctional_x0_θ0_θ1, smul_eq_mul, mul_one] at h4
  norm_num at h4

end NonVacuityWitness

end Papers.arxiv_2311_02604
