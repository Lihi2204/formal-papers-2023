module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev, "Homologically trivial
   part of the Turaev-Viro invariant order 7", arXiv:2310.05802,
   https://arxiv.org/abs/2310.05802v1, DOI: https://doi.org/10.33048/semi.2022.19.058. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumInteger.Chebyshev
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Cubic Polynomial $\mathcal{T}(x)$, Order-7 Quantum-Integer Identities, and $TH_m$ Polynomials

This module formalizes under standard Lean axioms the algebraic, trigonometric, and cyclotomic
theory of the cubic polynomial $\mathcal{T}(x) = x^3 - 2x^2 - x + 1$, the order-7 quantum-integer
identities, and the Chebyshev polynomials governing the homologically trivial parts $TH_{(r+1)/2}$
of odd-order Turaev--Viro invariants $TV_r$ from Philipp G. Korablev,
*Homologically trivial part of the Turaev -- Viro invariant order 7* (`arXiv:2310.05802v1`,
Sections 3, 4, and 5).

## Main declarations

* **Section 3**: `korablevPoly`, `aeval_korablevPoly`, `monic_korablevPoly`,
  `natDegree_korablevPoly`, `irreducible_korablevPoly`, `irreducible_korablevPoly_rat`,
  `aeval_one_sub_inv_korablevPoly`, `korablevTau`, `korablevTau_korablevTau`,
  `korablevTau_korablevTau_korablevTau`, `gammaRoot1`, `gammaRoot2`, `gammaRoot3`,
  `gammaRoot1_bounds`, `gammaRoot2_bounds`, `gammaRoot3_bounds`,
  `aeval_korablevPoly_eq_zero_iff_real`, `aeval_korablevPoly_eq_zero_iff_complex`,
  `korablevTau_gammaRoot1`, `korablevTau_gammaRoot2`, `korablevTau_gammaRoot3`.
* **Section 4**: `isPrimitiveRoot_sq_seven_iff`, `aeval_quantumInteger_three_korablevPoly`,
  `fourteenthRoot`, `isPrimitiveRoot_fourteenthRoot_sq_iff`, `isPrimitiveRoot_fourteenthRoot_sq`,
  `quantumInteger_fourteenthRoot_three_eq_gammaRoot1`,
  `quantumInteger_fourteenthRoot_three_eq_gammaRoot2`,
  `quantumInteger_fourteenthRoot_three_eq_gammaRoot3`,
  `fourteenthRoot_pow_seven_eq_neg_one`, `isPrimitiveRoot_fourteenthRoot_fourteen`,
  `quantumInteger_four_of_pow_seven_eq_neg_one`, `quantumInteger_five_of_pow_seven_eq_neg_one`,
  `quantumInteger_six_of_pow_seven_eq_neg_one`, `quantumInteger_seven_of_pow_seven_eq_neg_one`,
  `quantumInteger_four_of_pow_seven_eq_one`, `quantumInteger_five_of_pow_seven_eq_one`,
  `quantumInteger_six_of_pow_seven_eq_one`, `quantumInteger_seven_of_pow_seven_eq_one`,
  `quantumInteger_seven_identities`, `quantumInteger_five_eq_div_seven`,
  `quantumInteger_two_eq_div_seven`.
* **Section 5**: `homologicallyTrivialPoly`, `monic_homologicallyTrivialPoly`,
  `natDegree_homologicallyTrivialPoly`, `aeval_quantumInteger_three_homologicallyTrivialPoly`,
  `injective_cos_root_homologicallyTrivialPoly`, `aeval_cos_homologicallyTrivialPoly`,
  `map_real_homologicallyTrivialPoly_eq_prod`, `map_complex_homologicallyTrivialPoly_eq_prod`,
  `aeval_homologicallyTrivialPoly_eq_zero_iff_real`,
  `aeval_homologicallyTrivialPoly_eq_zero_iff_complex`,
  `setOf_quantumInteger_three_eq_range_cos`,
  `homologicallyTrivialPoly_three` through `homologicallyTrivialPoly_eleven`.

## Source correspondence

* Section 3 (`lines 152–187`, ): `korablevPoly`, `korablevTau`,
  `aeval_one_sub_inv_korablevPoly`, `gammaRoot1`, `gammaRoot2`, `gammaRoot3`,
  `gammaRoot1_bounds`, `gammaRoot2_bounds`, `gammaRoot3_bounds`,
  `aeval_korablevPoly_eq_zero_iff_real`, `aeval_korablevPoly_eq_zero_iff_complex`,
  `korablevTau_gammaRoot1`, `korablevTau_gammaRoot2`, `korablevTau_gammaRoot3`.
* Section 4 (`lines 190–282`, , ,
  ): `isPrimitiveRoot_sq_seven_iff`, `fourteenthRoot`,
  `aeval_quantumInteger_three_korablevPoly`, `quantumInteger_seven_identities`,
  `quantumInteger_five_eq_div_seven`, `quantumInteger_fourteenthRoot_three_eq_gammaRoot1`,
  `quantumInteger_fourteenthRoot_three_eq_gammaRoot2`,
  `quantumInteger_fourteenthRoot_three_eq_gammaRoot3`.
* Section 5 (`lines 354–379`, ): `homologicallyTrivialPoly`,
  `aeval_quantumInteger_three_homologicallyTrivialPoly`,
  `map_complex_homologicallyTrivialPoly_eq_prod`, `setOf_quantumInteger_three_eq_range_cos`,
  `homologicallyTrivialPoly_three` through `homologicallyTrivialPoly_eleven`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

open scoped BigOperators
open Polynomial TauCeti

namespace Papers.arxiv_2310_05802

/-! ### 1. Shared polynomial and field helpers -/

private theorem eq_prod_X_sub_C_of_monic_of_eval_eq_zero {K : Type*} [Field K] {P : K[X]}
    {n : ℕ} (hP : P.Monic) (hd : P.natDegree = n) {r : Fin n → K} (hinj : Function.Injective r)
    (hroot : ∀ i : Fin n, P.eval (r i) = 0) : P = ∏ i : Fin n, (X - C (r i)) := by
  classical
  let Q : K[X] := ∏ i : Fin n, (X - C (r i))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)]; simp
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (P - Q).degree < P.degree :=
    degree_sub_lt_left (by rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ_monic.ne_zero,
      hd, hQ_deg]) hP.ne_zero (by rw [hP.leadingCoeff, hQ_monic.leadingCoeff])
  have hnat_lt : (P - Q).natDegree < n := hd ▸ natDegree_lt_natDegree hsub_ne hdeg_lt
  have hsub_roots : Finset.univ.image r ⊆ (P - Q).roots.toFinset := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def, eval_sub, hroot i,
      eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), sub_zero]
  have himg : (Finset.univ.image r).card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard1 : n ≤ (P - Q).roots.toFinset.card := himg ▸ Finset.card_le_card hsub_roots
  have hcard2 : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' (P - Q))
  omega

private theorem sub_inv_ne_zero_of_ne_pm_one {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqn1 : q ≠ -1) : q - q⁻¹ ≠ 0 :=
  fun hd ↦ (sq_eq_one_iff.mp (by field_simp [hq0] at hd; linear_combination hd)).elim hq1 hqn1

/-! ### 2. The cubic polynomial $\mathcal{T}(x) = x^3 - 2x^2 - x + 1$ and the Möbius map $\tau$ -/

/-- Korablev's cubic polynomial $\mathcal{T}(X) = X^3 - 2X^2 - X + 1 \in \mathbb{Z}[X]$ whose roots
parametrize the $\gamma$-invariant $TH_4$. -/
noncomputable def korablevPoly : ℤ[X] := X ^ 3 - 2 * X ^ 2 - X + 1

/-- Unfolding identity for `korablevPoly`. -/
theorem korablevPoly_def : korablevPoly = X ^ 3 - 2 * X ^ 2 - X + 1 := by rfl

/-- Evaluating `korablevPoly` in any commutative ring `R` yields `x ^ 3 - 2 * x ^ 2 - x + 1`. -/
@[simp, grind =]
theorem aeval_korablevPoly {R : Type*} [CommRing R] (x : R) :
    aeval x korablevPoly = x ^ 3 - 2 * x ^ 2 - x + 1 := by
  rw [korablevPoly_def, map_add, map_sub, map_sub, map_mul, map_pow, map_pow, aeval_X, map_one,
    map_ofNat]

/-- The polynomial `korablevPoly` has natural degree `3`. -/
@[simp, grind =]
theorem natDegree_korablevPoly : korablevPoly.natDegree = 3 := by
  rw [korablevPoly_def]; compute_degree!

/-- The polynomial `korablevPoly` is monic. -/
theorem monic_korablevPoly : korablevPoly.Monic := by
  rw [Monic, leadingCoeff, natDegree_korablevPoly, korablevPoly_def]; compute_degree!

/-- The polynomial `korablevPoly` is irreducible in `ℤ[X]`. -/
theorem irreducible_korablevPoly : Irreducible korablevPoly := by
  rw [monic_korablevPoly.irreducible_iff_roots_eq_zero_of_degree_le_three (by simp) (by simp),
    roots_eq_zero_iff_not_isRoot monic_korablevPoly.ne_zero]
  intro z hz; change aeval z korablevPoly = 0 at hz; rw [aeval_korablevPoly] at hz
  have hdvd : z ∣ 1 := ⟨-(z ^ 2 - 2 * z - 1), by linear_combination hz⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with rfl | rfl <;> norm_num at hz

/-- The polynomial `korablevPoly` remains irreducible over `ℚ`. -/
theorem irreducible_korablevPoly_rat : Irreducible (korablevPoly.map (algebraMap ℤ ℚ)) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map monic_korablevPoly).mp
    irreducible_korablevPoly

section FieldRoots

variable {K : Type*} [Field K]

/-- Every root `γ` of `korablevPoly` in a field `K` is nonzero. -/
theorem ne_zero_of_aeval_korablevPoly_eq_zero {γ : K} (hγ : aeval γ korablevPoly = 0) : γ ≠ 0 := by
  rintro rfl; simp at hγ

/-- Every root `γ` of `korablevPoly` in a field `K` is distinct from `1`. -/
theorem ne_one_of_aeval_korablevPoly_eq_zero {γ : K} (hγ : aeval γ korablevPoly = 0) : γ ≠ 1 := by
  rintro rfl; rw [aeval_korablevPoly] at hγ; exact one_ne_zero (by linear_combination -hγ)

/-- Every root `γ` of `korablevPoly` in a field `K` satisfies `γ + 1 ≠ 0`. -/
theorem add_one_ne_zero_of_aeval_korablevPoly_eq_zero {γ : K} (hγ : aeval γ korablevPoly = 0) :
    γ + 1 ≠ 0 := fun h ↦ by
  rw [aeval_korablevPoly] at hγ
  exact one_ne_zero (by linear_combination (γ ^ 2 - 3 * γ + 2) * h - hγ)

/-- Every root `γ` of `korablevPoly` in a field `K` satisfies `γ - 1 ≠ 0`. -/
theorem sub_one_ne_zero_of_aeval_korablevPoly_eq_zero {γ : K} (hγ : aeval γ korablevPoly = 0) :
    γ - 1 ≠ 0 :=
  sub_ne_zero.mpr (ne_one_of_aeval_korablevPoly_eq_zero hγ)

/-- If `γ` is a root of `korablevPoly` in a field `K`, then `1 - 1 / γ` is also a root. -/
theorem aeval_one_sub_inv_korablevPoly {γ : K} (hγ : aeval γ korablevPoly = 0) :
    aeval (1 - 1 / γ) korablevPoly = 0 := by
  have hγ0 : γ ≠ 0 := ne_zero_of_aeval_korablevPoly_eq_zero hγ
  rw [aeval_korablevPoly] at hγ ⊢; field_simp [hγ0]; linear_combination -hγ

end FieldRoots

/-- Order-3 Möbius transformation $\tau(x) = 1 - 1 / x$ permuting the roots of `korablevPoly`. -/
def korablevTau {K : Type*} [DivisionRing K] (x : K) : K := 1 - 1 / x

/-- Unfolding identity for `korablevTau`. -/
theorem korablevTau_def {K : Type*} [DivisionRing K] (x : K) : korablevTau x = 1 - 1 / x := by rfl

section KorablevTauField

variable {K : Type*} [Field K]

/-- The Möbius transformation `korablevTau` preserves roots of `korablevPoly` over any field `K`. -/
theorem aeval_korablevTau_korablevPoly {γ : K} (hγ : aeval γ korablevPoly = 0) :
    aeval (korablevTau γ) korablevPoly = 0 :=
  aeval_one_sub_inv_korablevPoly hγ

/-- Away from `1`, `korablevTau x` is nonzero. -/
theorem korablevTau_ne_zero {x : K} (hx1 : x ≠ 1) : korablevTau x ≠ 0 := by
  rw [korablevTau_def, one_div]; exact fun h ↦ hx1 (inv_eq_one.mp (by linear_combination -h))

/-- Away from `0`, `korablevTau x` is distinct from `1`. -/
theorem korablevTau_ne_one {x : K} (hx0 : x ≠ 0) : korablevTau x ≠ 1 := by
  rw [korablevTau_def, one_div]; exact fun h ↦ inv_ne_zero hx0 (by linear_combination -h)

/-- Second iterate of `korablevTau` away from `{0, 1}`: $\tau(\tau(x)) = 1 / (1 - x)$. -/
theorem korablevTau_korablevTau {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    korablevTau (korablevTau x) = 1 / (1 - x) := by
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have htau0 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  rw [korablevTau_def, korablevTau_def]; field_simp [hx0, hsub, htau0]; ring

/-- Order-3 involution law for `korablevTau` away from `{0, 1}`: $\tau(\tau(\tau(x))) = x$. -/
theorem korablevTau_korablevTau_korablevTau {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    korablevTau (korablevTau (korablevTau x)) = x := by
  have hsub : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  rw [korablevTau_korablevTau hx0 hx1, korablevTau_def]; field_simp [hsub]; ring

end KorablevTauField

/-! ### 3. The three explicit real roots $\gamma_1, \gamma_2, \gamma_3$ and cyclic Möbius action -/

/-- The largest real root $\gamma_1 = 2 \cos(2\pi / 7) + 1 \in (2, 3)$ of `korablevPoly`. -/
noncomputable def gammaRoot1 : ℝ := 2 * Real.cos (2 * Real.pi / 7) + 1

/-- The middle real root $\gamma_2 = 2 \cos(4\pi / 7) + 1 \in (0, 1)$ of `korablevPoly`. -/
noncomputable def gammaRoot2 : ℝ := 2 * Real.cos (4 * Real.pi / 7) + 1

/-- The negative real root $\gamma_3 = 2 \cos(6\pi / 7) + 1 \in (-1, 0)$ of `korablevPoly`. -/
noncomputable def gammaRoot3 : ℝ := 2 * Real.cos (6 * Real.pi / 7) + 1

/-- Unfolding identity for `gammaRoot1`. -/
theorem gammaRoot1_def : gammaRoot1 = 2 * Real.cos (2 * Real.pi / 7) + 1 := by rfl

/-- Unfolding identity for `gammaRoot2`. -/
theorem gammaRoot2_def : gammaRoot2 = 2 * Real.cos (4 * Real.pi / 7) + 1 := by rfl

/-- Unfolding identity for `gammaRoot3`. -/
theorem gammaRoot3_def : gammaRoot3 = 2 * Real.cos (6 * Real.pi / 7) + 1 := by rfl

private theorem sin_add_sub_sin_sub (a b : ℝ) :
    Real.sin (a + b) - Real.sin (a - b) = 2 * Real.cos a * Real.sin b := by
  rw [Real.sin_add, Real.sin_sub]; ring

private theorem aeval_two_mul_cos_two_pi_mul_div_seven {k : ℕ} (hk0 : 0 < k) (hk7 : k < 7) :
    aeval (2 * Real.cos (2 * Real.pi * k / 7) + 1) korablevPoly = 0 := by
  let α : ℝ := Real.pi * k / 7
  have h1 := sin_add_sub_sin_sub (2 * α) α; have h2 := sin_add_sub_sin_sub (4 * α) α
  have h3 := sin_add_sub_sin_sub (6 * α) α
  rw [show 2 * α + α = 3 * α by ring, show 2 * α - α = α by ring] at h1
  rw [show 4 * α + α = 5 * α by ring, show 4 * α - α = 3 * α by ring,
    show 4 * α = 2 * (2 * α) by ring, Real.cos_two_mul] at h2
  rw [show 6 * α + α = 7 * α by ring, show 6 * α - α = 5 * α by ring,
    show 6 * α = 3 * (2 * α) by ring, Real.cos_three_mul] at h3
  have hmul : Real.sin α * aeval (2 * Real.cos (2 * α) + 1) korablevPoly = Real.sin (7 * α) := by
    rw [aeval_korablevPoly]; linear_combination -(h1 + h2 + h3)
  have h7α : Real.sin (7 * α) = 0 := by
    rw [show 7 * α = (k : ℝ) * Real.pi by simp only [α]; ring]; exact Real.sin_nat_mul_pi k
  have hk_lt : (k : ℝ) < 7 := by exact_mod_cast hk7
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by simp only [α]; nlinarith [Real.pi_pos])
  rw [h7α, show 2 * α = 2 * Real.pi * k / 7 by simp only [α]; ring] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hsin.ne'

/-- The real number `gammaRoot1` is a root of `korablevPoly`. -/
theorem aeval_gammaRoot1_korablevPoly : aeval gammaRoot1 korablevPoly = 0 := by
  simpa [gammaRoot1_def] using aeval_two_mul_cos_two_pi_mul_div_seven (k := 1) (by omega) (by omega)

/-- The real number `gammaRoot2` is a root of `korablevPoly`. -/
theorem aeval_gammaRoot2_korablevPoly : aeval gammaRoot2 korablevPoly = 0 := by
  rw [gammaRoot2_def, show 4 * Real.pi / 7 = 2 * Real.pi * (2 : ℕ) / 7 by push_cast; ring]
  exact aeval_two_mul_cos_two_pi_mul_div_seven (by omega) (by omega)

/-- The real number `gammaRoot3` is a root of `korablevPoly`. -/
theorem aeval_gammaRoot3_korablevPoly : aeval gammaRoot3 korablevPoly = 0 := by
  rw [gammaRoot3_def, show 6 * Real.pi / 7 = 2 * Real.pi * (3 : ℕ) / 7 by push_cast; ring]
  exact aeval_two_mul_cos_two_pi_mul_div_seven (by omega) (by omega)

private theorem cos_two_mul_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem cos_lt_cos_of_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a < b) :
    Real.cos b < Real.cos a :=
  Real.strictAntiOn_cos ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab

/-- Exact open-interval bounds $2 < \gamma_1 < 3$ for the largest root `gammaRoot1`. -/
theorem gammaRoot1_bounds : 2 < gammaRoot1 ∧ gammaRoot1 < 3 := by
  have hpi := Real.pi_pos
  have hlo := cos_lt_cos_of_Icc (a := 2 * Real.pi / 7) (b := Real.pi / 3)
    (by positivity) (by linarith) (by linarith)
  have hhi := cos_lt_cos_of_Icc (a := 0) (b := 2 * Real.pi / 7) le_rfl (by linarith) (by positivity)
  rw [Real.cos_pi_div_three] at hlo; rw [Real.cos_zero] at hhi; rw [gammaRoot1_def]
  exact ⟨by linarith, by linarith⟩

/-- Exact open-interval bounds $0 < \gamma_2 < 1$ for the middle root `gammaRoot2`. -/
theorem gammaRoot2_bounds : 0 < gammaRoot2 ∧ gammaRoot2 < 1 := by
  have hpi := Real.pi_pos
  have hlo := cos_lt_cos_of_Icc (a := 4 * Real.pi / 7) (b := 2 * Real.pi / 3)
    (by positivity) (by linarith) (by linarith)
  have hhi := cos_lt_cos_of_Icc (a := Real.pi / 2) (b := 4 * Real.pi / 7)
    (by positivity) (by linarith) (by linarith)
  rw [cos_two_mul_pi_div_three] at hlo; rw [Real.cos_pi_div_two] at hhi; rw [gammaRoot2_def]
  exact ⟨by linarith, by linarith⟩

/-- Exact open-interval bounds $-1 < \gamma_3 < 0$ for the negative root `gammaRoot3`. -/
theorem gammaRoot3_bounds : -1 < gammaRoot3 ∧ gammaRoot3 < 0 := by
  have hpi := Real.pi_pos
  have hlo := cos_lt_cos_of_Icc (a := 6 * Real.pi / 7) (b := Real.pi)
    (by positivity) le_rfl (by linarith)
  have hhi := cos_lt_cos_of_Icc (a := 2 * Real.pi / 3) (b := 6 * Real.pi / 7)
    (by positivity) (by linarith) (by linarith)
  rw [Real.cos_pi] at hlo; rw [cos_two_mul_pi_div_three] at hhi; rw [gammaRoot3_def]
  exact ⟨by linarith, by linarith⟩

/-- Complete linear factorization of `korablevPoly` over `ℝ` into `(X - γ₁)(X - γ₂)(X - γ₃)`. -/
theorem map_real_korablevPoly_eq_prod :
    korablevPoly.map (algebraMap ℤ ℝ) =
      (X - C gammaRoot1) * (X - C gammaRoot2) * (X - C gammaRoot3) := by
  let r : Fin 3 → ℝ := ![gammaRoot1, gammaRoot2, gammaRoot3]
  have hinj : Function.Injective r := fun i j hij ↦ by
    have h1 := gammaRoot1_bounds; have h2 := gammaRoot2_bounds; have h3 := gammaRoot3_bounds
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢ <;> linarith
  have hroot : ∀ i : Fin 3, (korablevPoly.map (algebraMap ℤ ℝ)).eval (r i) = 0 := fun i ↦ by
    rw [eval_map, ← aeval_def]
    fin_cases i
    · exact aeval_gammaRoot1_korablevPoly
    · exact aeval_gammaRoot2_korablevPoly
    · exact aeval_gammaRoot3_korablevPoly
  have hprod := eq_prod_X_sub_C_of_monic_of_eval_eq_zero
    (monic_korablevPoly.map (algebraMap ℤ ℝ))
    (by rw [monic_korablevPoly.natDegree_map, natDegree_korablevPoly]) hinj hroot
  rw [hprod, Fin.prod_univ_three]; simp [r, mul_assoc]

/-- Complete linear factorization of `korablevPoly` over `ℂ` into `(X - γ₁)(X - γ₂)(X - γ₃)`. -/
theorem map_complex_korablevPoly_eq_prod :
    korablevPoly.map (algebraMap ℤ ℂ) =
      (X - C (gammaRoot1 : ℂ)) * (X - C (gammaRoot2 : ℂ)) * (X - C (gammaRoot3 : ℂ)) := by
  have hmap : korablevPoly.map (algebraMap ℤ ℂ) =
      (korablevPoly.map (algebraMap ℤ ℝ)).map (algebraMap ℝ ℂ) := by rw [Polynomial.map_map]; rfl
  rw [hmap, map_real_korablevPoly_eq_prod]; simp

/-- Complete classification of the real roots of `korablevPoly`. -/
theorem aeval_korablevPoly_eq_zero_iff_real {x : ℝ} :
    aeval x korablevPoly = 0 ↔ x = gammaRoot1 ∨ x = gammaRoot2 ∨ x = gammaRoot3 := by
  rw [aeval_def, ← eval_map, map_real_korablevPoly_eq_prod]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]; tauto

/-- Complete classification of the complex roots of `korablevPoly`. -/
theorem aeval_korablevPoly_eq_zero_iff_complex {z : ℂ} :
    aeval z korablevPoly = 0 ↔
      z = (gammaRoot1 : ℂ) ∨ z = (gammaRoot2 : ℂ) ∨ z = (gammaRoot3 : ℂ) := by
  rw [aeval_def, ← eval_map, map_complex_korablevPoly_eq_prod]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero]; tauto

/-- The Möbius map `korablevTau` sends `gammaRoot1` to `gammaRoot2`. -/
theorem korablevTau_gammaRoot1 : korablevTau gammaRoot1 = gammaRoot2 := by
  have h1 := gammaRoot1_bounds; have h2 := gammaRoot2_bounds; have h3 := gammaRoot3_bounds
  have hinv_pos : 0 < 1 / gammaRoot1 := div_pos zero_lt_one (by linarith)
  have hinv_lt : 1 / gammaRoot1 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h1.1
  have htau_pos : 0 < korablevTau gammaRoot1 := by rw [korablevTau_def]; linarith
  have htau_lt : korablevTau gammaRoot1 < 1 := by rw [korablevTau_def]; linarith
  rcases aeval_korablevPoly_eq_zero_iff_real.mp
      (aeval_korablevTau_korablevPoly aeval_gammaRoot1_korablevPoly) with h | h | h <;> linarith

/-- The Möbius map `korablevTau` sends `gammaRoot2` to `gammaRoot3`. -/
theorem korablevTau_gammaRoot2 : korablevTau gammaRoot2 = gammaRoot3 := by
  have h1 := gammaRoot1_bounds; have h2 := gammaRoot2_bounds
  have hinv2_gt : 1 < 1 / gammaRoot2 := one_lt_one_div h2.1 h2.2
  have htau_neg : korablevTau gammaRoot2 < 0 := by rw [korablevTau_def]; linarith
  rcases aeval_korablevPoly_eq_zero_iff_real.mp
      (aeval_korablevTau_korablevPoly aeval_gammaRoot2_korablevPoly) with h | h | h <;> linarith

/-- The Möbius map `korablevTau` sends `gammaRoot3` to `gammaRoot1`. -/
theorem korablevTau_gammaRoot3 : korablevTau gammaRoot3 = gammaRoot1 := by
  have h1 := gammaRoot1_bounds; rw [← korablevTau_gammaRoot2, ← korablevTau_gammaRoot1]
  exact korablevTau_korablevTau_korablevTau (by linarith) (by linarith)

/-! ### 4. Vanishing $\mathcal{T}([3]) = 0$, 14th roots of unity, and order-7 identities -/

section OrderSevenField

variable {K : Type*} [Field K]

/-- Over any field `K`, `q ^ 2` is a primitive `7`-th root of unity if and only if
`q ^ 14 = 1`, `q ≠ 1`, and `q ≠ -1`. -/
theorem isPrimitiveRoot_sq_seven_iff {q : K} :
    IsPrimitiveRoot (q ^ 2) 7 ↔ q ^ 14 = 1 ∧ q ≠ 1 ∧ q ≠ -1 := by
  constructor
  · intro hq
    have hpow : q ^ 14 = 1 := by rw [show (14 : ℕ) = 2 * 7 by rfl, pow_mul]; exact hq.pow_eq_one
    have hsq_ne : q ^ 2 ≠ 1 := hq.ne_one (by decide)
    exact ⟨hpow, fun h ↦ hsq_ne (by simp [h]), fun h ↦ hsq_ne (by simp [h])⟩
  · rintro ⟨hq14, hq1, hqn1⟩
    have hsq_pow : (q ^ 2) ^ 7 = 1 := by rw [← pow_mul]; exact hq14
    have hsq_ne : q ^ 2 ≠ 1 := fun hsq ↦ (sq_eq_one_iff.mp hsq).elim hq1 hqn1
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one hsq_pow) with
      h1 | h7
    · exact absurd (orderOf_eq_one_iff.mp h1) hsq_ne
    · exact h7

private theorem ne_zero_of_isPrimitiveRoot_sq_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    q ≠ 0 := by rintro rfl; have h14 := (isPrimitiveRoot_sq_seven_iff.mp hq).1; simp at h14

private theorem sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven {q : K}
    (hq : IsPrimitiveRoot (q ^ 2) 7) : q - q⁻¹ ≠ 0 := by
  obtain ⟨-, hq1, hqn1⟩ := isPrimitiveRoot_sq_seven_iff.mp hq
  exact sub_inv_ne_zero_of_ne_pm_one (ne_zero_of_isPrimitiveRoot_sq_seven hq) hq1 hqn1

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7`, then `q ^ 7 = 1` or `q ^ 7 = -1`. -/
theorem pow_seven_eq_one_or_neg_one_of_isPrimitiveRoot_sq_seven {q : K}
    (hq : IsPrimitiveRoot (q ^ 2) 7) : q ^ 7 = 1 ∨ q ^ 7 = -1 :=
  sq_eq_one_iff.mp (by rw [← pow_mul]; exact (isPrimitiveRoot_sq_seven_iff.mp hq).1)

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7`, then `[3]_q` is a root of `korablevPoly`. -/
theorem aeval_quantumInteger_three_korablevPoly {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    aeval (quantumInteger q 3) korablevPoly = 0 := by
  have hq0 := ne_zero_of_isPrimitiveRoot_sq_seven hq
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven hq
  have hgeom := hq.geom_sum_eq_zero (by decide : 1 < 7)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← pow_mul] at hgeom
  rw [quantumInteger_three hd, aeval_korablevPoly]
  refine mul_left_cancel₀ (pow_ne_zero 6 hq0) ?_
  field_simp [hq0]; linear_combination hgeom

private theorem quantumInteger_seven_sub_eq {q ε : K} (hq7 : q ^ 7 = ε) (hε : ε ^ 2 = 1) (r : ℤ) :
    quantumInteger q (7 - r) = -ε * quantumInteger q r := by
  have hq0 : q ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hq7; rw [← hq7] at hε; norm_num at hε
  have hq7z : q ^ (7 : ℤ) = ε := by simpa using hq7
  have hε_inv : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (sq ε ▸ hε)
  have he1 : q ^ (7 - r) = ε * q ^ (-r) := by rw [sub_eq_add_neg, zpow_add₀ hq0, hq7z]
  have he2 : q ^ (-(7 - r)) = q ^ r * ε := by
    rw [show -(7 - r) = r + -(7 : ℤ) by omega, zpow_add₀ hq0, zpow_neg, hq7z, hε_inv]
  rw [quantumInteger_def, quantumInteger_def, he1, he2, mul_div_assoc']; congr 1; ring

/-- Over any field `K`, if `q ^ 7 = -1`, then `[4]_q = [3]_q`. -/
theorem quantumInteger_four_of_pow_seven_eq_neg_one {q : K} (hq7 : q ^ 7 = -1) :
    quantumInteger q 4 = quantumInteger q 3 := by
  simpa using quantumInteger_seven_sub_eq hq7 (by norm_num) 3

/-- Over any field `K`, if `q ^ 7 = -1`, then `[5]_q = [2]_q`. -/
theorem quantumInteger_five_of_pow_seven_eq_neg_one {q : K} (hq7 : q ^ 7 = -1) :
    quantumInteger q 5 = quantumInteger q 2 := by
  simpa using quantumInteger_seven_sub_eq hq7 (by norm_num) 2

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7` and `q ^ 7 = -1`, then `[6]_q = 1`. -/
theorem quantumInteger_six_of_pow_seven_eq_neg_one {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hq7 : q ^ 7 = -1) : quantumInteger q 6 = 1 := by
  simpa [quantumInteger_one (sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven hq)] using
    quantumInteger_seven_sub_eq hq7 (by norm_num) 1

/-- Combined symmetry evaluations for `[4]_q`, `[5]_q`, `[6]_q` when `q ^ 7 = -1`. -/
theorem quantumInteger_seven_of_pow_seven_eq_neg_one {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hq7 : q ^ 7 = -1) :
    quantumInteger q 4 = quantumInteger q 3 ∧ quantumInteger q 5 = quantumInteger q 2 ∧
      quantumInteger q 6 = 1 :=
  ⟨quantumInteger_four_of_pow_seven_eq_neg_one hq7, quantumInteger_five_of_pow_seven_eq_neg_one hq7,
    quantumInteger_six_of_pow_seven_eq_neg_one hq hq7⟩

/-- Over any field `K`, if `q ^ 7 = 1`, then `[4]_q = -[3]_q`. -/
theorem quantumInteger_four_of_pow_seven_eq_one {q : K} (hq7 : q ^ 7 = 1) :
    quantumInteger q 4 = -quantumInteger q 3 := by
  simpa using quantumInteger_seven_sub_eq hq7 (one_pow 2) 3

/-- Over any field `K`, if `q ^ 7 = 1`, then `[5]_q = -[2]_q`. -/
theorem quantumInteger_five_of_pow_seven_eq_one {q : K} (hq7 : q ^ 7 = 1) :
    quantumInteger q 5 = -quantumInteger q 2 := by
  simpa using quantumInteger_seven_sub_eq hq7 (one_pow 2) 2

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7` and `q ^ 7 = 1`, then `[6]_q = -1`. -/
theorem quantumInteger_six_of_pow_seven_eq_one {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hq7 : q ^ 7 = 1) : quantumInteger q 6 = -1 := by
  simpa [quantumInteger_one (sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven hq)] using
    quantumInteger_seven_sub_eq hq7 (one_pow 2) 1

/-- Combined symmetry evaluations for `[4]_q`, `[5]_q`, `[6]_q` when `q ^ 7 = 1`. -/
theorem quantumInteger_seven_of_pow_seven_eq_one {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hq7 : q ^ 7 = 1) :
    quantumInteger q 4 = -quantumInteger q 3 ∧ quantumInteger q 5 = -quantumInteger q 2 ∧
      quantumInteger q 6 = -1 :=
  ⟨quantumInteger_four_of_pow_seven_eq_one hq7, quantumInteger_five_of_pow_seven_eq_one hq7,
    quantumInteger_six_of_pow_seven_eq_one hq hq7⟩

private theorem order_seven_sign_rels {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    (q ^ 7) ^ 2 = 1 ∧ quantumInteger q 4 = -(q ^ 7) * quantumInteger q 3 ∧
      quantumInteger q 5 = -(q ^ 7) * quantumInteger q 2 ∧ quantumInteger q 6 = -(q ^ 7) ∧
      quantumInteger q 2 * quantumInteger q 3 = quantumInteger q 4 + quantumInteger q 2 := by
  have hε : (q ^ 7) ^ 2 = 1 := by rw [← pow_mul]; exact (isPrimitiveRoot_sq_seven_iff.mp hq).1
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven hq
  have hrec := quantumInteger_add_one q 3; norm_num at hrec; rw [← quantumInteger_two hd] at hrec
  exact ⟨hε, by simpa using quantumInteger_seven_sub_eq rfl hε 3,
    by simpa using quantumInteger_seven_sub_eq rfl hε 2,
    by simpa [quantumInteger_one hd] using quantumInteger_seven_sub_eq rfl hε 1,
    by linear_combination -hrec⟩

/-- Order-7 quantum-integer identity `[5]_q * [3]_q = [3]_q + [5]_q` over any field `K`. -/
theorem quantumInteger_five_mul_three_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 5 * quantumInteger q 3 = quantumInteger q 3 + quantumInteger q 5 := by
  obtain ⟨hε, h4, h5, -, h23⟩ := order_seven_sign_rels hq
  rw [h5, mul_assoc, h23, h4]; linear_combination quantumInteger q 3 * hε

/-- Order-7 quantum-integer identity `[2]_q * [4]_q = [3]_q * [5]_q` over any field `K`. -/
theorem quantumInteger_two_mul_four_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 2 * quantumInteger q 4 = quantumInteger q 3 * quantumInteger q 5 := by
  obtain ⟨-, h4, h5, -, -⟩ := order_seven_sign_rels hq; rw [h4, h5]; ring

/-- Order-7 quantum-integer identity `[2]_q * [3]_q = [4]_q * [5]_q` over any field `K`. -/
theorem quantumInteger_two_mul_three_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 2 * quantumInteger q 3 = quantumInteger q 4 * quantumInteger q 5 := by
  obtain ⟨hε, h4, h5, -, -⟩ := order_seven_sign_rels hq; rw [h4, h5]
  linear_combination -(quantumInteger q 2 * quantumInteger q 3) * hε

/-- Order-7 quantum-integer identity `[2]_q * [6]_q = [5]_q` over any field `K`. -/
theorem quantumInteger_two_mul_six_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 2 * quantumInteger q 6 = quantumInteger q 5 := by
  obtain ⟨-, -, h5, h6, -⟩ := order_seven_sign_rels hq; rw [h5, h6]; ring

/-- Order-7 quantum-integer identity `[4]_q * [6]_q = [3]_q` over any field `K`. -/
theorem quantumInteger_four_mul_six_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 4 * quantumInteger q 6 = quantumInteger q 3 := by
  obtain ⟨hε, h4, -, h6, -⟩ := order_seven_sign_rels hq; rw [h4, h6]
  linear_combination quantumInteger q 3 * hε

/-- Order-7 quantum-integer identity `[3]_q ^ 2 = [4]_q ^ 2` over any field `K`. -/
theorem quantumInteger_three_sq_eq_four_sq_seven {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 3 ^ 2 = quantumInteger q 4 ^ 2 := by
  obtain ⟨hε, h4, -, -, -⟩ := order_seven_sign_rels hq; rw [h4]
  linear_combination -(quantumInteger q 3 ^ 2) * hε

/-- Conjunction of all six order-7 quantum-integer multiplicative identities over any field `K`. -/
theorem quantumInteger_seven_identities {q : K} (hq : IsPrimitiveRoot (q ^ 2) 7) :
    quantumInteger q 5 * quantumInteger q 3 = quantumInteger q 3 + quantumInteger q 5 ∧
      quantumInteger q 2 * quantumInteger q 4 = quantumInteger q 3 * quantumInteger q 5 ∧
      quantumInteger q 2 * quantumInteger q 3 = quantumInteger q 4 * quantumInteger q 5 ∧
      quantumInteger q 2 * quantumInteger q 6 = quantumInteger q 5 ∧
      quantumInteger q 4 * quantumInteger q 6 = quantumInteger q 3 ∧
      quantumInteger q 3 ^ 2 = quantumInteger q 4 ^ 2 :=
  ⟨quantumInteger_five_mul_three_seven hq, quantumInteger_two_mul_four_seven hq,
    quantumInteger_two_mul_three_seven hq, quantumInteger_two_mul_six_seven hq,
    quantumInteger_four_mul_six_seven hq, quantumInteger_three_sq_eq_four_sq_seven hq⟩

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7` and `quantumInteger q 3 = γ`, then
`γ - 1 ≠ 0` and `[5]_q = γ / (γ - 1)`. -/
theorem quantumInteger_five_eq_div_seven {q γ : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hγ : quantumInteger q 3 = γ) : γ - 1 ≠ 0 ∧ quantumInteger q 5 = γ / (γ - 1) := by
  have hsub : γ - 1 ≠ 0 :=
    sub_one_ne_zero_of_aeval_korablevPoly_eq_zero (hγ ▸ aeval_quantumInteger_three_korablevPoly hq)
  refine ⟨hsub, (eq_div_iff hsub).mpr ?_⟩
  have h53 := quantumInteger_five_mul_three_seven hq; rw [hγ] at h53; linear_combination h53

/-- Over any field `K`, if `IsPrimitiveRoot (q ^ 2) 7`, `q ^ 7 = -1`, and `quantumInteger q 3 = γ`,
then `[2]_q = γ / (γ - 1)`. -/
theorem quantumInteger_two_eq_div_seven {q γ : K} (hq : IsPrimitiveRoot (q ^ 2) 7)
    (hq7 : q ^ 7 = -1) (hγ : quantumInteger q 3 = γ) : quantumInteger q 2 = γ / (γ - 1) := by
  rw [← quantumInteger_five_of_pow_seven_eq_neg_one hq7]
  exact (quantumInteger_five_eq_div_seven hq hγ).2

end OrderSevenField

/-! ### 5. The 14th roots of unity in `ℂ` and root assignment to $\gamma_1, \gamma_2, \gamma_3$ -/

/-- The `k`-th complex `14`-th root of unity $\exp(2\pi i k / 14)$. -/
noncomputable def fourteenthRoot (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * k * Complex.I / 14)

/-- Unfolding identity for `fourteenthRoot`. -/
theorem fourteenthRoot_def (k : ℕ) :
    fourteenthRoot k = Complex.exp (2 * Real.pi * k * Complex.I / 14) := by rfl

private theorem fourteenthRoot_eq_pow (k : ℕ) :
    fourteenthRoot k = Complex.exp (2 * Real.pi * Complex.I / 14) ^ k := by
  rw [fourteenthRoot_def, ← Complex.exp_nat_mul]; congr 1; ring

private theorem fourteenthRoot_sq_eq_pow (k : ℕ) :
    (fourteenthRoot k) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / 7) ^ k := by
  rw [fourteenthRoot_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- For `k : ℕ`, `(fourteenthRoot k) ^ 2` is a primitive `7`-th root of unity iff `¬ 7 ∣ k`. -/
theorem isPrimitiveRoot_fourteenthRoot_sq_iff (k : ℕ) :
    IsPrimitiveRoot ((fourteenthRoot k) ^ 2) 7 ↔ ¬ 7 ∣ k := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 7)) 7 := by
    simpa using Complex.isPrimitiveRoot_exp 7 (by norm_num)
  rw [fourteenthRoot_sq_eq_pow, hprim.pow_iff_coprime (by norm_num), Nat.coprime_comm,
    (by decide : Nat.Prime 7).coprime_iff_not_dvd]

/-- For every `k ∈ {1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13}`, `(fourteenthRoot k) ^ 2` is a
primitive `7`-th root of unity. -/
theorem isPrimitiveRoot_fourteenthRoot_sq {k : ℕ}
    (hk : k ∈ ({1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13} : Finset ℕ)) :
    IsPrimitiveRoot ((fourteenthRoot k) ^ 2) 7 := by
  rw [isPrimitiveRoot_fourteenthRoot_sq_iff]; fin_cases hk <;> decide

private theorem quantumInteger_exp_I_three {θ : ℝ} {q : ℂ}
    (hq : q = Complex.exp (θ * Complex.I)) (hd : q - q⁻¹ ≠ 0) :
    quantumInteger q 3 = ((2 * Real.cos (2 * θ) + 1 : ℝ) : ℂ) := by
  rw [quantumInteger_three hd, hq, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
  have hexp1 : ((2 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * (θ : ℂ) * Complex.I := by
    push_cast; ring
  have hexp2 : ((2 : ℕ) : ℂ) * -((θ : ℂ) * Complex.I) = -(2 * (θ : ℂ) * Complex.I) := by
    push_cast; ring
  have hrhs : ((2 * Real.cos (2 * θ) + 1 : ℝ) : ℂ) = 2 * Complex.cos (2 * (θ : ℂ)) + 1 := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
      Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hexp1, hexp2, hrhs, Complex.cos, neg_mul]; ring

private theorem quantumInteger_fourteenthRoot_three_of_not_dvd {k : ℕ} (hk : ¬ 7 ∣ k) :
    quantumInteger (fourteenthRoot k) 3 =
      ((2 * Real.cos (2 * Real.pi * k / 7) + 1 : ℝ) : ℂ) := by
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq_seven
    ((isPrimitiveRoot_fourteenthRoot_sq_iff k).mpr hk)
  have hq : fourteenthRoot k = Complex.exp (((Real.pi * k / 7 : ℝ) : ℂ) * Complex.I) := by
    rw [fourteenthRoot_def]; congr 1; push_cast; ring
  rw [quantumInteger_exp_I_three hq hd]
  exact congrArg (fun t : ℝ ↦ ((2 * Real.cos t + 1 : ℝ) : ℂ)) (by ring)

private theorem cos_two_pi_mul_div_seven_eq {k j : ℕ}
    (h : ∃ m : ℤ, (k : ℤ) = j + 7 * m ∨ (k : ℤ) = -(j : ℤ) + 7 * m) :
    Real.cos (2 * Real.pi * k / 7) = Real.cos (2 * Real.pi * j / 7) := by
  rcases h with ⟨m, hm | hm⟩
  · have hm' : (k : ℝ) = (j : ℝ) + 7 * (m : ℝ) := by exact_mod_cast hm
    rw [hm', show 2 * Real.pi * ((j : ℝ) + 7 * (m : ℝ)) / 7 =
      2 * Real.pi * j / 7 + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  · have hm' : (k : ℝ) = -(j : ℝ) + 7 * (m : ℝ) := by exact_mod_cast hm
    rw [hm', show 2 * Real.pi * (-(j : ℝ) + 7 * (m : ℝ)) / 7 =
      -(2 * Real.pi * j / 7) + m * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- For `k ∈ {1, 6, 8, 13}`, `[3]_{fourteenthRoot k} = (gammaRoot1 : ℂ)`. -/
theorem quantumInteger_fourteenthRoot_three_eq_gammaRoot1 {k : ℕ}
    (hk : k ∈ ({1, 6, 8, 13} : Finset ℕ)) :
    quantumInteger (fourteenthRoot k) 3 = (gammaRoot1 : ℂ) := by
  have hk7 : ¬ 7 ∣ k := by fin_cases hk <;> decide
  rw [quantumInteger_fourteenthRoot_three_of_not_dvd hk7, gammaRoot1_def,
    show 2 * Real.pi / 7 = 2 * Real.pi * (1 : ℕ) / 7 by norm_num,
    cos_two_pi_mul_div_seven_eq (j := 1) (by fin_cases hk <;> [exact ⟨0, Or.inl rfl⟩;
      exact ⟨1, Or.inr rfl⟩; exact ⟨1, Or.inl rfl⟩; exact ⟨2, Or.inr rfl⟩])]

/-- For `k ∈ {2, 5, 9, 12}`, `[3]_{fourteenthRoot k} = (gammaRoot2 : ℂ)`. -/
theorem quantumInteger_fourteenthRoot_three_eq_gammaRoot2 {k : ℕ}
    (hk : k ∈ ({2, 5, 9, 12} : Finset ℕ)) :
    quantumInteger (fourteenthRoot k) 3 = (gammaRoot2 : ℂ) := by
  have hk7 : ¬ 7 ∣ k := by fin_cases hk <;> decide
  rw [quantumInteger_fourteenthRoot_three_of_not_dvd hk7, gammaRoot2_def,
    show 4 * Real.pi / 7 = 2 * Real.pi * (2 : ℕ) / 7 by push_cast; ring,
    cos_two_pi_mul_div_seven_eq (j := 2) (by fin_cases hk <;> [exact ⟨0, Or.inl rfl⟩;
      exact ⟨1, Or.inr rfl⟩; exact ⟨1, Or.inl rfl⟩; exact ⟨2, Or.inr rfl⟩])]

/-- For `k ∈ {3, 4, 10, 11}`, `[3]_{fourteenthRoot k} = (gammaRoot3 : ℂ)`. -/
theorem quantumInteger_fourteenthRoot_three_eq_gammaRoot3 {k : ℕ}
    (hk : k ∈ ({3, 4, 10, 11} : Finset ℕ)) :
    quantumInteger (fourteenthRoot k) 3 = (gammaRoot3 : ℂ) := by
  have hk7 : ¬ 7 ∣ k := by fin_cases hk <;> decide
  rw [quantumInteger_fourteenthRoot_three_of_not_dvd hk7, gammaRoot3_def,
    show 6 * Real.pi / 7 = 2 * Real.pi * (3 : ℕ) / 7 by push_cast; ring,
    cos_two_pi_mul_div_seven_eq (j := 3) (by fin_cases hk <;> [exact ⟨0, Or.inl rfl⟩;
      exact ⟨1, Or.inr rfl⟩; exact ⟨1, Or.inl rfl⟩; exact ⟨2, Or.inr rfl⟩])]

/-- For every odd coprime index `k ∈ {1, 3, 5, 9, 11, 13}`, `(fourteenthRoot k) ^ 7 = -1`. -/
theorem fourteenthRoot_pow_seven_eq_neg_one {k : ℕ}
    (hk : k ∈ ({1, 3, 5, 9, 11, 13} : Finset ℕ)) : (fourteenthRoot k) ^ 7 = -1 := by
  have hexp : (fourteenthRoot k) ^ 7 = (-1 : ℂ) ^ k := by
    rw [fourteenthRoot_def, ← Complex.exp_nat_mul,
      show ((7 : ℕ) : ℂ) * (2 * ↑Real.pi * ↑k * Complex.I / 14) =
        ↑k * (↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hexp]; fin_cases hk <;> norm_num

/-- For every `k ∈ {1, 3, 5, 9, 11, 13}`, `fourteenthRoot k` is a primitive `14`-th root of
unity. -/
theorem isPrimitiveRoot_fourteenthRoot_fourteen {k : ℕ}
    (hk : k ∈ ({1, 3, 5, 9, 11, 13} : Finset ℕ)) : IsPrimitiveRoot (fourteenthRoot k) 14 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 14)) 14 := by
    simpa using Complex.isPrimitiveRoot_exp 14 (by norm_num)
  rw [fourteenthRoot_eq_pow, hprim.pow_iff_coprime (by norm_num)]; fin_cases hk <;> decide

/-! ### 6. Section 5 polynomials for homologically trivial parts $TH_m$ and Table 1 -/

/-- The degree-$(m - 1)$ integer polynomial governing the homologically trivial part $TH_m$ of the
odd-order Turaev--Viro invariant $TV_{2m - 1}$, defined via Chebyshev quantum integers at $X - 1$:
$[m]_{X - 1} + [m - 1]_{X - 1} \in \mathbb{Z}[X]$. -/
noncomputable def homologicallyTrivialPoly (m : ℕ) : ℤ[X] :=
  TauCeti.qInt ℤ[X] (X - 1) m + TauCeti.qInt ℤ[X] (X - 1) (m - 1)

/-- Unfolding identity for `homologicallyTrivialPoly`. -/
theorem homologicallyTrivialPoly_def (m : ℕ) :
    homologicallyTrivialPoly m =
      TauCeti.qInt ℤ[X] (X - 1) m + TauCeti.qInt ℤ[X] (X - 1) (m - 1) := by rfl

/-- Evaluating `homologicallyTrivialPoly m` at `x : R` in any commutative ring `R` yields
`qInt R (x - 1) m + qInt R (x - 1) (m - 1)`. -/
@[simp, grind =]
theorem aeval_homologicallyTrivialPoly {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    aeval x (homologicallyTrivialPoly m) =
      TauCeti.qInt R (x - 1) m + TauCeti.qInt R (x - 1) (m - 1) := by
  rw [homologicallyTrivialPoly_def, map_add, ← AlgHom.coe_toRingHom, RingHom.map_qInt,
    RingHom.map_qInt]; simp

/-- Three-term Chebyshev recurrence for `homologicallyTrivialPoly`: for `1 ≤ m`,
`P_{m + 2}(X) = (X - 1) P_{m + 1}(X) - P_m(X)`. -/
theorem homologicallyTrivialPoly_add_two {m : ℕ} (hm : 1 ≤ m) :
    homologicallyTrivialPoly (m + 2) =
      (X - 1) * homologicallyTrivialPoly (m + 1) - homologicallyTrivialPoly m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k + 2 = (1 + k) + 2 from rfl, show 1 + k + 1 = (1 + k) + 1 from rfl]
  simp only [homologicallyTrivialPoly_def, show (1 + k + 2) - 1 = k + 2 by omega,
    show (1 + k + 1) - 1 = k + 1 by omega, show (1 + k) - 1 = k by omega]
  rw [qInt_add_two (X - 1 : ℤ[X]) (1 + k), qInt_add_two (X - 1 : ℤ[X]) k]; ring

private theorem homologicallyTrivialPoly_one : homologicallyTrivialPoly 1 = 1 := by
  simp [homologicallyTrivialPoly_def]

private theorem homologicallyTrivialPoly_two : homologicallyTrivialPoly 2 = X := by
  simp [homologicallyTrivialPoly_def]

private theorem monic_and_natDegree_homologicallyTrivialPoly {m : ℕ} (hm : 1 ≤ m) :
    (homologicallyTrivialPoly m).Monic ∧ (homologicallyTrivialPoly m).natDegree = m - 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | k
    · omega
    · rw [homologicallyTrivialPoly_one]; exact ⟨monic_one, natDegree_one⟩
    · rcases k with _ | n
      · rw [homologicallyTrivialPoly_two]; exact ⟨monic_X, natDegree_X⟩
      · obtain ⟨hm1, hd1⟩ := ih (n + 2) (by omega) (by omega)
        obtain ⟨hm0, hd0⟩ := ih (n + 1) (by omega) (by omega)
        have hX : (X - 1 : ℤ[X]).Monic := monic_X_sub_C 1
        have hX_deg : (X - 1 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C 1
        have hmul_monic : ((X - 1) * homologicallyTrivialPoly (n + 2)).Monic := hX.mul hm1
        have hmul_deg : ((X - 1) * homologicallyTrivialPoly (n + 2)).natDegree = n + 2 := by
          rw [hX.natDegree_mul hm1, hX_deg, hd1]; omega
        have hdeg_lt : (homologicallyTrivialPoly (n + 1)).degree <
            ((X - 1) * homologicallyTrivialPoly (n + 2)).degree := by
          rw [degree_eq_natDegree hm0.ne_zero, degree_eq_natDegree hmul_monic.ne_zero, hd0,
            hmul_deg]
          exact_mod_cast (by omega : n < n + 2)
        change (homologicallyTrivialPoly ((n + 1) + 2)).Monic ∧
          (homologicallyTrivialPoly ((n + 1) + 2)).natDegree = n + 2
        rw [homologicallyTrivialPoly_add_two (by omega)]
        have hsub_lt : (homologicallyTrivialPoly (n + 1)).natDegree <
            ((X - 1) * homologicallyTrivialPoly (n + 2)).natDegree := by rw [hd0, hmul_deg]; omega
        exact ⟨hmul_monic.sub_of_left hdeg_lt,
          (natDegree_sub_eq_left_of_natDegree_lt hsub_lt).trans hmul_deg⟩

/-- For every `m ≥ 1`, `homologicallyTrivialPoly m` is monic. -/
theorem monic_homologicallyTrivialPoly {m : ℕ} (hm : 1 ≤ m) :
    (homologicallyTrivialPoly m).Monic := (monic_and_natDegree_homologicallyTrivialPoly hm).1

/-- For every `m ≥ 1`, `homologicallyTrivialPoly m` has natural degree `m - 1`. -/
theorem natDegree_homologicallyTrivialPoly {m : ℕ} (hm : 1 ≤ m) :
    (homologicallyTrivialPoly m).natDegree = m - 1 :=
  (monic_and_natDegree_homologicallyTrivialPoly hm).2

/-- Over any field `K`, for `2 ≤ m` and any `q : K` with `q ^ (2 * (2 * m - 1)) = 1`, `q ≠ 1`, and
`q ≠ -1`, `[3]_q` is a root of `homologicallyTrivialPoly m`. -/
theorem aeval_quantumInteger_three_homologicallyTrivialPoly {K : Type*} [Field K] {m : ℕ}
    {q : K} (hm : 2 ≤ m) (hq : q ^ (2 * (2 * m - 1)) = 1) (hq1 : q ≠ 1) (hqn1 : q ≠ -1) :
    aeval (quantumInteger q 3) (homologicallyTrivialPoly m) = 0 := by
  have hq0 : q ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hq; exact zero_ne_one hq
  have hq2_ne : q ^ 2 ≠ 1 := fun h2 ↦ (sq_eq_one_iff.mp h2).elim hq1 hqn1
  have hd : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_ne_pm_one hq0 hq1 hqn1
  let u : Kˣ := Units.mk0 (q ^ 2) (pow_ne_zero 2 hq0)
  have hu_pow : (q ^ 2) ^ (2 * m - 1) = 1 := by rw [← pow_mul]; exact hq
  have hq4_ne : (q ^ 2) ^ 2 ≠ 1 := fun h4 ↦ hq2_ne <| by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul, h4, one_pow, one_mul,
      pow_one] at hu_pow
    exact hu_pow
  have hu_sub : (u : K) - (↑u⁻¹ : K) ≠ 0 := by
    simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_ne_pm_one (pow_ne_zero 2 hq0) hq2_ne
      (fun hn1 ↦ hq4_ne (by rw [hn1]; norm_num))
  have h3_sub : quantumInteger q 3 - 1 = (u : K) + (↑u⁻¹ : K) := by
    rw [quantumInteger_three hd]; simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val, inv_pow]
    ring
  rw [aeval_homologicallyTrivialPoly, h3_sub]
  refine mul_left_cancel₀ hu_sub ?_
  rw [mul_add, sub_inv_mul_qInt_add_inv u m, sub_inv_mul_qInt_add_inv u (m - 1), mul_zero]
  simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val]
  have hm_inv : (q ^ 2)⁻¹ ^ m = (q ^ 2) ^ (m - 1) := by
    rw [inv_pow]; exact inv_eq_of_mul_eq_one_right
      (by rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]; exact hu_pow)
  have hm1_inv : (q ^ 2)⁻¹ ^ (m - 1) = (q ^ 2) ^ m := by
    rw [inv_pow]; exact inv_eq_of_mul_eq_one_right
      (by rw [← pow_add, show (m - 1) + m = 2 * m - 1 by omega]; exact hu_pow)
  rw [hm_inv, hm1_inv]; ring

private theorem cos_root_angle_bounds {m : ℕ} (hm : 2 ≤ m) (k : Fin (m - 1)) :
    0 < (2 * (m : ℝ) - 1) ∧ 0 < Real.pi * (k.1 + 1) / (2 * m - 1) ∧
      2 * Real.pi * (k.1 + 1) / (2 * m - 1) < Real.pi := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  have hk_le : (k.1 : ℝ) + 1 ≤ (m : ℝ) - 1 := by
    have hcast : ((k.1 + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast k.2
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
    exact hcast
  exact ⟨hm_pos, by positivity, (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])⟩

/-- For `2 ≤ m`, the `m - 1` real numbers
`fun k : Fin (m - 1) ↦ 2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1` are pairwise
distinct. -/
theorem injective_cos_root_homologicallyTrivialPoly {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective
      (fun k : Fin (m - 1) ↦ 2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1) := by
  refine StrictAnti.injective fun i j hij ↦ ?_
  obtain ⟨hm_pos, _, _⟩ := cos_root_angle_bounds hm i
  obtain ⟨_, _, hj_lt⟩ := cos_root_angle_bounds hm j
  have hij' : (i.1 : ℝ) < j.1 := by exact_mod_cast hij
  have hcos_lt := cos_lt_cos_of_Icc (by positivity) hj_lt.le
    (div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hm_pos :
      2 * Real.pi * (i.1 + 1) / (2 * m - 1) < 2 * Real.pi * (j.1 + 1) / (2 * m - 1))
  linarith

private theorem exp_cos_root_props {m : ℕ} (hm : 2 ≤ m) (k : Fin (m - 1)) :
    let q : ℂ := Complex.exp (Real.pi * (k.1 + 1) * Complex.I / (2 * m - 1))
    (q ^ (2 * (2 * m - 1)) = 1 ∧ q ≠ 1 ∧ q ≠ -1) ∧
      quantumInteger q 3 =
        ((2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1 : ℝ) : ℂ) := by
  intro q
  obtain ⟨hm_pos, hθ_pos, h2θ_lt⟩ := cos_root_angle_bounds hm k
  have hm_cpx_ne : (2 * (m : ℂ) - 1) ≠ 0 := by
    rw [show (2 * (m : ℂ) - 1) = ((2 * (m : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hm_pos.ne'
  let θ : ℝ := Real.pi * (k.1 + 1) / (2 * m - 1)
  have hq_θ : q = Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [q, θ]; congr 1; push_cast; ring
  have h2θ_eq : 2 * θ = 2 * Real.pi * (k.1 + 1) / (2 * m - 1) := by simp only [θ]; ring
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [h2θ_eq, h2θ_lt, hθ_pos])
  have him : q.im = Real.sin θ := by rw [hq_θ, Complex.exp_ofReal_mul_I_im]
  have hq1 : q ≠ 1 := fun h ↦ by rw [h, Complex.one_im] at him; linarith
  have hqn1 : q ≠ -1 := fun h ↦ by rw [h, Complex.neg_im, Complex.one_im] at him; linarith
  have hq_pow : q ^ (2 * (2 * m - 1)) = 1 := by
    simp only [q]; rw [← Complex.exp_nat_mul]
    have hnat_cpx : ((2 * (2 * m - 1) : ℕ) : ℂ) = 2 * (2 * (m : ℂ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have hexp : ((2 * (2 * m - 1) : ℕ) : ℂ) *
        (↑Real.pi * (↑k.1 + 1) * Complex.I / (2 * ↑m - 1)) =
        ((k.1 + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [hnat_cpx]; field_simp [hm_cpx_ne]; push_cast; ring
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hd : q - q⁻¹ ≠ 0 :=
    sub_inv_ne_zero_of_ne_pm_one (hq_θ ▸ Complex.exp_ne_zero _) hq1 hqn1
  exact ⟨⟨hq_pow, hq1, hqn1⟩, by rw [quantumInteger_exp_I_three hq_θ hd, h2θ_eq]⟩

/-- For `2 ≤ m` and every `k : Fin (m - 1)`, the real cosine value
`2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1` is a root of
`homologicallyTrivialPoly m`. -/
theorem aeval_cos_homologicallyTrivialPoly {m : ℕ} (hm : 2 ≤ m) (k : Fin (m - 1)) :
    aeval (2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1)
      (homologicallyTrivialPoly m) = 0 := by
  set x : ℝ := 2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1
  obtain ⟨⟨hq_pow, hq1, hqn1⟩, hq3⟩ := exp_cos_root_props hm k
  have hcpx : aeval (x : ℂ) (homologicallyTrivialPoly m) = 0 := by
    rw [← hq3]; exact aeval_quantumInteger_three_homologicallyTrivialPoly hm hq_pow hq1 hqn1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← hcpx, aeval_homologicallyTrivialPoly, aeval_homologicallyTrivialPoly,
    Complex.ofReal_add]
  have h1 := RingHom.map_qInt Complex.ofRealHom (x - 1) m
  have h2 := RingHom.map_qInt Complex.ofRealHom (x - 1) (m - 1)
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sub, Complex.ofReal_one] at h1 h2
  rw [h1, h2]

/-- Complete linear factorization of `homologicallyTrivialPoly m` over `ℝ` for `2 ≤ m`. -/
theorem map_real_homologicallyTrivialPoly_eq_prod {m : ℕ} (hm : 2 ≤ m) :
    map (algebraMap ℤ ℝ) (homologicallyTrivialPoly m) =
      ∏ k : Fin (m - 1), (X - C (2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1)) := by
  refine eq_prod_X_sub_C_of_monic_of_eval_eq_zero
    ((monic_homologicallyTrivialPoly (by omega)).map (algebraMap ℤ ℝ))
    (by rw [(monic_homologicallyTrivialPoly (by omega)).natDegree_map,
      natDegree_homologicallyTrivialPoly (by omega)])
    (injective_cos_root_homologicallyTrivialPoly hm) fun k ↦ ?_
  rw [eval_map, ← aeval_def]; exact aeval_cos_homologicallyTrivialPoly hm k

/-- Complete linear factorization of `homologicallyTrivialPoly m` over `ℂ` for `2 ≤ m` in terms of
`quantumInteger (Complex.exp (Real.pi * (k.1 + 1) * Complex.I / (2 * m - 1))) 3`. -/
theorem map_complex_homologicallyTrivialPoly_eq_prod {m : ℕ} (hm : 2 ≤ m) :
    map (algebraMap ℤ ℂ) (homologicallyTrivialPoly m) =
      ∏ k : Fin (m - 1),
        (X - C (quantumInteger
          (Complex.exp (Real.pi * (k.1 + 1) * Complex.I / (2 * m - 1))) 3)) := by
  have hmap : map (algebraMap ℤ ℂ) (homologicallyTrivialPoly m) =
      (map (algebraMap ℤ ℝ) (homologicallyTrivialPoly m)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; rfl
  rw [hmap, map_real_homologicallyTrivialPoly_eq_prod hm, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [(exp_cos_root_props hm k).2]; simp

/-- Complete classification of the real roots of `homologicallyTrivialPoly m` for `2 ≤ m`. -/
theorem aeval_homologicallyTrivialPoly_eq_zero_iff_real {m : ℕ} (hm : 2 ≤ m) {x : ℝ} :
    aeval x (homologicallyTrivialPoly m) = 0 ↔
      ∃ k : Fin (m - 1), x = 2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1 := by
  rw [aeval_def, ← eval_map, map_real_homologicallyTrivialPoly_eq_prod hm, eval_prod,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Complete classification of the complex roots of `homologicallyTrivialPoly m` for `2 ≤ m`. -/
theorem aeval_homologicallyTrivialPoly_eq_zero_iff_complex {m : ℕ} (hm : 2 ≤ m) {z : ℂ} :
    aeval z (homologicallyTrivialPoly m) = 0 ↔
      ∃ k : Fin (m - 1),
        z = ((2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1 : ℝ) : ℂ) := by
  rw [aeval_def, ← eval_map, map_complex_homologicallyTrivialPoly_eq_prod hm, eval_prod,
    Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, by
    rwa [eval_sub, eval_X, eval_C, sub_eq_zero, (exp_cos_root_props hm k).2] at hk⟩,
    fun ⟨k, h⟩ ↦ ⟨k, Finset.mem_univ k, by
      rw [h, eval_sub, eval_X, eval_C, (exp_cos_root_props hm k).2, sub_self]⟩⟩

/-- For `2 ≤ m`, the `m - 1` real cosine values exhaust all values of `quantumInteger q 3` as
`q : ℂ` ranges over roots of unity with `q ^ (2 * (2 * m - 1)) = 1`, `q ≠ 1`, and `q ≠ -1`. -/
theorem setOf_quantumInteger_three_eq_range_cos {m : ℕ} (hm : 2 ≤ m) :
    {z : ℂ | ∃ q : ℂ, (q ^ (2 * (2 * m - 1)) = 1 ∧ q ≠ 1 ∧ q ≠ -1) ∧ quantumInteger q 3 = z} =
      Set.range (fun k : Fin (m - 1) ↦
        ((2 * Real.cos (2 * Real.pi * (k.1 + 1) / (2 * m - 1)) + 1 : ℝ) : ℂ)) := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun ⟨q, ⟨hq_pow, hq1, hqn1⟩, hz⟩ ↦ ?_, fun ⟨k, hz⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (aeval_homologicallyTrivialPoly_eq_zero_iff_complex hm).mp
      (hz ▸ aeval_quantumInteger_three_homologicallyTrivialPoly hm hq_pow hq1 hqn1)
    exact ⟨k, hk.symm⟩
  · obtain ⟨hq_cond, hq_val⟩ := exp_cos_root_props hm k; exact ⟨_, hq_cond, hz ▸ hq_val⟩

/-- Explicit polynomial for order $3$ ($TV_5$, the $\varepsilon$-invariant): $X^2 - X - 1$. -/
theorem homologicallyTrivialPoly_three : homologicallyTrivialPoly 3 = X ^ 2 - X - 1 :=
  (homologicallyTrivialPoly_add_two (m := 1) le_rfl).trans
    (by rw [homologicallyTrivialPoly_two, homologicallyTrivialPoly_one]; ring)

/-- Explicit polynomial for order $4$ ($TV_7$, the $\gamma$-invariant): $X^3 - 2X^2 - X + 1$. -/
theorem homologicallyTrivialPoly_four : homologicallyTrivialPoly 4 = X ^ 3 - 2 * X ^ 2 - X + 1 :=
  (homologicallyTrivialPoly_add_two (m := 2) (by omega)).trans
    (by rw [homologicallyTrivialPoly_three, homologicallyTrivialPoly_two]; ring)

/-- Identification of `homologicallyTrivialPoly 4` with `korablevPoly`. -/
theorem homologicallyTrivialPoly_four_eq_korablevPoly :
    homologicallyTrivialPoly 4 = korablevPoly := by
  rw [homologicallyTrivialPoly_four, korablevPoly_def]

/-- Explicit polynomial for order $5$ ($TV_9$): $X^4 - 3X^3 + 3X$. -/
theorem homologicallyTrivialPoly_five : homologicallyTrivialPoly 5 = X ^ 4 - 3 * X ^ 3 + 3 * X :=
  (homologicallyTrivialPoly_add_two (m := 3) (by omega)).trans
    (by rw [homologicallyTrivialPoly_four, homologicallyTrivialPoly_three]; ring)

/-- Explicit polynomial for order $6$ ($TV_{11}$): $X^5 - 4X^4 + 2X^3 + 5X^2 - 2X - 1$. -/
theorem homologicallyTrivialPoly_six :
    homologicallyTrivialPoly 6 = X ^ 5 - 4 * X ^ 4 + 2 * X ^ 3 + 5 * X ^ 2 - 2 * X - 1 :=
  (homologicallyTrivialPoly_add_two (m := 4) (by omega)).trans
    (by rw [homologicallyTrivialPoly_five, homologicallyTrivialPoly_four]; ring)

/-- Explicit polynomial for order $7$ ($TV_{13}$): $X^6 - 5X^5 + 5X^4 + 6X^3 - 7X^2 - 2X + 1$. -/
theorem homologicallyTrivialPoly_seven :
    homologicallyTrivialPoly 7 =
      X ^ 6 - 5 * X ^ 5 + 5 * X ^ 4 + 6 * X ^ 3 - 7 * X ^ 2 - 2 * X + 1 :=
  (homologicallyTrivialPoly_add_two (m := 5) (by omega)).trans
    (by rw [homologicallyTrivialPoly_six, homologicallyTrivialPoly_five]; ring)

/-- Explicit polynomial for order $8$ ($TV_{15}$): $X^7 - 6X^6 + 9X^5 + 5X^4 - 15X^3 + 5X$. -/
theorem homologicallyTrivialPoly_eight :
    homologicallyTrivialPoly 8 = X ^ 7 - 6 * X ^ 6 + 9 * X ^ 5 + 5 * X ^ 4 - 15 * X ^ 3 + 5 * X :=
  (homologicallyTrivialPoly_add_two (m := 6) (by omega)).trans
    (by rw [homologicallyTrivialPoly_seven, homologicallyTrivialPoly_six]; ring)

/-- Explicit polynomial for order $9$ ($TV_{17}$):
$X^8 - 7X^7 + 14X^6 + X^5 - 25X^4 + 9X^3 + 12X^2 - 3X - 1$. -/
theorem homologicallyTrivialPoly_nine :
    homologicallyTrivialPoly 9 =
      X ^ 8 - 7 * X ^ 7 + 14 * X ^ 6 + X ^ 5 - 25 * X ^ 4 + 9 * X ^ 3 + 12 * X ^ 2 - 3 * X - 1 :=
  (homologicallyTrivialPoly_add_two (m := 7) (by omega)).trans
    (by rw [homologicallyTrivialPoly_eight, homologicallyTrivialPoly_seven]; ring)

/-- Explicit polynomial for order $10$ ($TV_{19}$):
$X^9 - 8X^8 + 20X^7 - 7X^6 - 35X^5 + 29X^4 + 18X^3 - 15X^2 - 3X + 1$. -/
theorem homologicallyTrivialPoly_ten :
    homologicallyTrivialPoly 10 =
      X ^ 9 - 8 * X ^ 8 + 20 * X ^ 7 - 7 * X ^ 6 - 35 * X ^ 5 + 29 * X ^ 4 + 18 * X ^ 3 -
        15 * X ^ 2 - 3 * X + 1 :=
  (homologicallyTrivialPoly_add_two (m := 8) (by omega)).trans
    (by rw [homologicallyTrivialPoly_nine, homologicallyTrivialPoly_eight]; ring)

/-- Explicit polynomial for order $11$ ($TV_{21}$):
$X^{10} - 9X^9 + 27X^8 - 20X^7 - 42X^6 + 63X^5 + 14X^4 - 42X^3 + 7X$. -/
theorem homologicallyTrivialPoly_eleven :
    homologicallyTrivialPoly 11 =
      X ^ 10 - 9 * X ^ 9 + 27 * X ^ 8 - 20 * X ^ 7 - 42 * X ^ 6 + 63 * X ^ 5 + 14 * X ^ 4 -
        42 * X ^ 3 + 7 * X :=
  (homologicallyTrivialPoly_add_two (m := 9) (by omega)).trans
    (by rw [homologicallyTrivialPoly_ten, homologicallyTrivialPoly_nine]; ring)

end Papers.arxiv_2310_05802
