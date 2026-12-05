module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, Charles Helou, "Variations on
   a result of Granville about polynomial invariance", arXiv:2303.12523 (v1),
   https://arxiv.org/abs/2303.12523v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Catalan's Explicit Formula for `E_{3,n}(x, y, z)`

This module formalizes Catalan's 1861/1885 identity recalled in the historical introduction of
Haddad and Helou (`arXiv:2303.12523v1`), expressing the symmetric polynomial quotient
`E_{3,n}(x, y, z) = ((x + y + z)^n - x^n - y^n - z^n) / ((x + y)(y + z)(z + x))`
for odd integers `n ≥ 3` in terms of complete homogeneous symmetric polynomials `H_m(x, y, z)`
and `H_{(n-3)/2}(x^2, y^2, z^2)`.

All declarations live in `Papers.arxiv_2303_12523` and are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2303_12523.catalanH`, `Papers.arxiv_2303_12523.catalanH_eq_nested_sum`:
  the three-variable complete homogeneous symmetric polynomial `H_m(x, y, z)` and its nested sum
  representation `∑_{j=0}^m ∑_{k=0}^{m-j} x^j y^k z^{m-j-k}`.
* `Papers.arxiv_2303_12523.catalanHSq`, `Papers.arxiv_2303_12523.catalanHSq_eq_nested_sum`:
  the squared-variable evaluation `H_m(x^2, y^2, z^2)`.
* `Papers.arxiv_2303_12523.catalanP`, `Papers.arxiv_2303_12523.catalanPairProd`,
  `Papers.arxiv_2303_12523.catalanPowerDiff`, `Papers.arxiv_2303_12523.catalanSum`,
  `Papers.arxiv_2303_12523.catalanE3`:
  the building blocks `P = x + y + z`, `(x + y)(y + z)(z + x)`,
  `(x + y + z)^n - x^n - y^n - z^n`, and Catalan's polynomial expression for `E_{3,n}`.
* `Papers.arxiv_2303_12523.catalan_mul_identity`:
  `(x + y)(y + z)(z + x) * catalanSum R n = (x + y + z)^n - x^n - y^n - z^n` for odd `n ≥ 3`
  over any commutative ring `R`.
* `Papers.arxiv_2303_12523.catalan_fraction_identity`:
  the exact quotient identity in `FractionRing (MvPolynomial (Fin 3) R)` over any integral
  domain `R`.

## Source correspondence

* `main.tex` (`arXiv:2303.12523v1`, Section `History`):
  - Definition of `H_m(x, y, z)`, `H_0 = 1`, and `P = x + y + z`: `catalanH`, `catalanH_zero`,
    `catalanH_eq_nested_sum`, `catalanP`.
  - Explicit polynomial formula for `E_{3,n}(x, y, z)` for odd `n ≥ 3`: `catalanHSq`,
    `catalanPairProd`, `catalanPowerDiff`, `catalanSum`, `catalanE3`, `catalan_mul_identity`,
    `catalanPairProd_dvd_catalanPowerDiff`, and `catalan_fraction_identity`.
-/

public section

namespace Papers.arxiv_2303_12523

open MvPolynomial

section Definitions

/-- The three-variable complete homogeneous symmetric polynomial `H_m(x, y, z)` of degree `m`,
defined as `MvPolynomial.hsymm (Fin 3) R m`. -/
noncomputable def catalanH (R : Type*) [CommRing R] (m : ℕ) : MvPolynomial (Fin 3) R :=
  MvPolynomial.hsymm (Fin 3) R m

theorem catalanH_def (R : Type*) [CommRing R] (m : ℕ) :
    catalanH R m = MvPolynomial.hsymm (Fin 3) R m := by
  rfl

@[simp]
theorem catalanH_zero (R : Type*) [CommRing R] : catalanH R 0 = 1 := by
  simp [catalanH_def]

@[simp]
theorem catalanH_one (R : Type*) [CommRing R] :
    catalanH R 1 = X 0 + X 1 + X 2 := by
  simp [catalanH_def, Fin.sum_univ_three]

theorem catalanH_isSymmetric (R : Type*) [CommRing R] (m : ℕ) :
    (catalanH R m).IsSymmetric :=
  MvPolynomial.hsymm_isSymmetric (Fin 3) R m

theorem catalanH_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    MvPolynomial.map f (catalanH R m) = catalanH S m := by
  simp [catalanH_def, MvPolynomial.map_hsymm]

/-- Catalan's nested sum representation
`H_m(x, y, z) = ∑_{j=0}^m ∑_{k=0}^{m-j} x^j y^k z^{m-j-k}`. -/
theorem catalanH_eq_nested_sum (R : Type*) [CommRing R] (m : ℕ) :
    catalanH R m =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1),
        X 0 ^ j * X 1 ^ k * X 2 ^ (m - j - k) := by
  rw [catalanH_def, TauCeti.hsymm_eq_sum_piAntidiag, Finset.sum_sigma']
  refine Finset.sum_bij (fun γ _ ↦ ⟨γ 0, γ 1⟩) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_three] at hγ
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro γ₁ hγ₁ γ₂ hγ₂ h
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_three] at hγ₁ hγ₂
    have h0 : γ₁ 0 = γ₂ 0 := congrArg Sigma.fst h
    have h1 : γ₁ 1 = γ₂ 1 := eq_of_heq (Sigma.ext_iff.mp h).2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · dsimp
      omega
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨![p.1, p.2, m - p.1 - p.2], ?_, rfl⟩
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_three, imp_true_iff, and_true]
    have hv : ![p.1, p.2, m - p.1 - p.2] 0 + ![p.1, p.2, m - p.1 - p.2] 1 +
        ![p.1, p.2, m - p.1 - p.2] 2 = p.1 + p.2 + (m - p.1 - p.2) := rfl
    omega
  · intro γ hγ
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_three] at hγ
    have h2 : m - γ 0 - γ 1 = γ 2 := by omega
    rw [Fin.prod_univ_three, h2, mul_assoc]

/-- The polynomial `H_m(x^2, y^2, z^2)` obtained by evaluating `H_m` at the squares of the
three variables. -/
noncomputable def catalanHSq (R : Type*) [CommRing R] (m : ℕ) : MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (fun i : Fin 3 ↦ (X i : MvPolynomial (Fin 3) R) ^ 2) (catalanH R m)

theorem catalanHSq_def (R : Type*) [CommRing R] (m : ℕ) :
    catalanHSq R m =
      MvPolynomial.aeval (fun i : Fin 3 ↦ (X i : MvPolynomial (Fin 3) R) ^ 2) (catalanH R m) := by
  rfl

@[simp]
theorem catalanHSq_zero (R : Type*) [CommRing R] : catalanHSq R 0 = 1 := by
  simp [catalanHSq_def]

theorem catalanHSq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    MvPolynomial.map f (catalanHSq R m) = catalanHSq S m := by
  rw [catalanHSq_def, catalanHSq_def, MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  have hcomp : (MvPolynomial.map f).comp (algebraMap R (MvPolynomial (Fin 3) R)) =
      (algebraMap S (MvPolynomial (Fin 3) S)).comp f := by
    ext r
    simp
  have hvars : (fun i : Fin 3 ↦ MvPolynomial.map f ((X i : MvPolynomial (Fin 3) R) ^ 2)) =
      (fun i : Fin 3 ↦ (X i : MvPolynomial (Fin 3) S) ^ 2) := by
    funext i
    simp
  rw [MvPolynomial.eval₂Hom_congr hcomp hvars rfl, ← MvPolynomial.eval₂Hom_map_hom, catalanH_map]

/-- Nested sum expansion of `H_m(x^2, y^2, z^2)`. -/
theorem catalanHSq_eq_nested_sum (R : Type*) [CommRing R] (m : ℕ) :
    catalanHSq R m =
      ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - j + 1),
        (X 0 ^ 2) ^ j * (X 1 ^ 2) ^ k * (X 2 ^ 2) ^ (m - j - k) := by
  rw [catalanHSq_def, catalanH_eq_nested_sum]
  simp [map_sum, map_mul, map_pow, MvPolynomial.aeval_X]

/-- The linear symmetric polynomial `P = x + y + z`. -/
noncomputable def catalanP (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  X 0 + X 1 + X 2

theorem catalanP_def (R : Type*) [CommRing R] :
    catalanP R = X 0 + X 1 + X 2 := by
  rfl

theorem catalanP_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (catalanP R) = catalanP S := by
  simp [catalanP_def]

/-- The pairwise sum product `(x + y)(y + z)(z + x)`. -/
noncomputable def catalanPairProd (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  (X 0 + X 1) * (X 1 + X 2) * (X 2 + X 0)

theorem catalanPairProd_def (R : Type*) [CommRing R] :
    catalanPairProd R = (X 0 + X 1) * (X 1 + X 2) * (X 2 + X 0) := by
  rfl

theorem catalanPairProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    MvPolynomial.map f (catalanPairProd R) = catalanPairProd S := by
  simp [catalanPairProd_def]

/-- The symmetric power difference `(x + y + z)^n - x^n - y^n - z^n`. -/
noncomputable def catalanPowerDiff (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin 3) R :=
  (X 0 + X 1 + X 2) ^ n - X 0 ^ n - X 1 ^ n - X 2 ^ n

theorem catalanPowerDiff_def (R : Type*) [CommRing R] (n : ℕ) :
    catalanPowerDiff R n = (X 0 + X 1 + X 2) ^ n - X 0 ^ n - X 1 ^ n - X 2 ^ n := by
  rfl

theorem catalanPowerDiff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    MvPolynomial.map f (catalanPowerDiff R n) = catalanPowerDiff S n := by
  simp [catalanPowerDiff_def]

/-- Catalan's explicit polynomial sum
`∑_{m=0}^{n-3} H_m(x, y, z) P^{n-3-m} + 2 H_{(n-3)/2}(x^2, y^2, z^2)`. -/
noncomputable def catalanSum (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin 3) R :=
  (∑ m ∈ Finset.range (n - 2), catalanH R m * catalanP R ^ (n - 3 - m)) +
    2 * catalanHSq R ((n - 3) / 2)

theorem catalanSum_def (R : Type*) [CommRing R] (n : ℕ) :
    catalanSum R n =
      (∑ m ∈ Finset.range (n - 2), catalanH R m * catalanP R ^ (n - 3 - m)) +
        2 * catalanHSq R ((n - 3) / 2) := by
  rfl

theorem catalanSum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    MvPolynomial.map f (catalanSum R n) = catalanSum S n := by
  simp [catalanSum_def, catalanH_map, catalanP_map, catalanHSq_map]

/-- The integral polynomial `E_{3,n}(x, y, z) ∈ ℤ[x, y, z]` given by Catalan's formula. -/
noncomputable def catalanE3 (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  catalanSum ℤ n

theorem catalanE3_def (n : ℕ) : catalanE3 n = catalanSum ℤ n := by
  rfl

@[simp]
theorem catalanSum_three (R : Type*) [CommRing R] : catalanSum R 3 = 3 := by
  simp [catalanSum_def]
  norm_num

end Definitions

section GeneratingFunctionProof

private abbrev IntPoly3 := MvPolynomial (Fin 3) ℤ

private noncomputable def geomSeries (a : IntPoly3) : PowerSeries IntPoly3 :=
  PowerSeries.mk fun k ↦ a ^ k

private theorem coeff_geomSeries (a : IntPoly3) (k : ℕ) :
    PowerSeries.coeff k (geomSeries a) = a ^ k :=
  PowerSeries.coeff_mk k _

private theorem one_sub_C_mul_X_mul_geomSeries (a : IntPoly3) :
    (1 - PowerSeries.C a * PowerSeries.X) * geomSeries a = 1 := by
  ext n
  cases n with
  | zero =>
    simp [geomSeries]
  | succ m =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_geomSeries, coeff_geomSeries, PowerSeries.coeff_one]
    simp [pow_succ']

private noncomputable def evenExpand (F : PowerSeries IntPoly3) : PowerSeries IntPoly3 :=
  PowerSeries.mk fun k ↦ if Even k then PowerSeries.coeff (k / 2) F else 0

private theorem coeff_evenExpand (F : PowerSeries IntPoly3) (k : ℕ) :
    PowerSeries.coeff k (evenExpand F) = if Even k then PowerSeries.coeff (k / 2) F else 0 :=
  PowerSeries.coeff_mk k _

private theorem evenExpand_mul (F G : PowerSeries IntPoly3) :
    evenExpand (F * G) = evenExpand F * evenExpand G := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_evenExpand, PowerSeries.coeff_mul]
  by_cases hn : Even n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), PowerSeries.coeff_mul]
    obtain ⟨m, rfl⟩ := hn
    have hm : (m + m) / 2 = m := by omega
    rw [hm]
    have hsplit :
        ∑ p ∈ Finset.antidiagonal (m + m),
            PowerSeries.coeff p.1 (evenExpand F) * PowerSeries.coeff p.2 (evenExpand G) =
          ∑ p ∈ Finset.antidiagonal (m + m) with Even p.1,
            PowerSeries.coeff p.1 (evenExpand F) * PowerSeries.coeff p.2 (evenExpand G) := by
      symm
      refine Finset.sum_filter_of_ne fun (p : ℕ × ℕ) _ hp ↦ ?_
      by_contra hnp
      apply hp
      rw [coeff_evenExpand, ite_eq_right_iff.mpr (fun h ↦ absurd h hnp), zero_mul]
    rw [hsplit]
    refine Finset.sum_bij (fun (q : ℕ × ℕ) _ ↦ (2 * q.1, 2 * q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_antidiagonal] at hq
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, even_two_mul q.1⟩
    · intro q₁ _ q₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      obtain ⟨hsum, ⟨a, ha⟩⟩ := hp
      have hp2 : Even p.2 := ⟨m - a, by omega⟩
      obtain ⟨b, hb⟩ := hp2
      refine ⟨(a, b), ?_, ?_⟩
      · rw [Finset.mem_antidiagonal]
        omega
      · ext <;> dsimp <;> omega
    · intro q _
      have hq1 : Even (2 * q.1) := even_two_mul q.1
      have hq2 : Even (2 * q.2) := even_two_mul q.2
      rw [coeff_evenExpand, coeff_evenExpand, ite_eq_left_iff.mpr (fun h ↦ absurd hq1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hq2 h)]
      have hd1 : 2 * q.1 / 2 = q.1 := by omega
      have hd2 : 2 * q.2 / 2 = q.2 := by omega
      rw [hd1, hd2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_evenExpand, coeff_evenExpand]
    split_ifs with hp1 hp2
    · exfalso
      obtain ⟨a, ha⟩ := hp1
      obtain ⟨b, hb⟩ := hp2
      exact hn ⟨a + b, by omega⟩
    · simp
    · simp
    · simp

private noncomputable def geomSq (b : IntPoly3) : PowerSeries IntPoly3 :=
  evenExpand (geomSeries b)

private theorem one_sub_C_mul_X_sq_mul_geomSq (b : IntPoly3) :
    (1 - PowerSeries.C b * PowerSeries.X ^ 2) * geomSq b = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow two_ne_zero, mul_zero, sub_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, geomSq, coeff_evenExpand,
      ite_eq_left_iff.mpr (fun h ↦ absurd Even.zero h), coeff_geomSeries, pow_zero]
  | succ n =>
    cases n with
    | zero =>
      have hev1 : ¬ Even (1 : ℕ) := by decide
      have hcoeff0 :
          PowerSeries.coeff 1 (PowerSeries.C b * PowerSeries.X ^ 2 * geomSq b) = 0 := by
        have hre :
            PowerSeries.C b * PowerSeries.X ^ 2 * geomSq b =
              PowerSeries.X * (PowerSeries.X * (PowerSeries.C b * geomSq b)) := by
          ring
        rw [hre, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
        simp
      rw [sub_mul, one_mul, map_sub, hcoeff0, sub_zero, geomSq, coeff_evenExpand,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hev1), PowerSeries.coeff_one]
      simp
    | succ m =>
      have hre :
          PowerSeries.C b * PowerSeries.X ^ 2 * geomSq b =
            PowerSeries.X * (PowerSeries.X * (PowerSeries.C b * geomSq b)) := by
        ring
      rw [sub_mul, one_mul, map_sub, hre, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, geomSq, coeff_evenExpand,
        coeff_evenExpand, coeff_geomSeries, coeff_geomSeries, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]
      have hev : Even (m + 2) ↔ Even m := by
        constructor
        · rintro ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        · rintro ⟨r, hr⟩
          exact ⟨r + 1, by omega⟩
      simp only [hev]
      split_ifs with hm
      · have hd : (m + 2) / 2 = m / 2 + 1 := by omega
        rw [hd, pow_succ', sub_self]
      · simp

private theorem evalNegHom_C (a : IntPoly3) :
    PowerSeries.evalNegHom (PowerSeries.C a) = PowerSeries.C a := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with hn <;> simp [hn]

private noncomputable def hSeries : PowerSeries IntPoly3 :=
  PowerSeries.mk (catalanH ℤ)

private noncomputable def hNegSeries : PowerSeries IntPoly3 :=
  PowerSeries.evalNegHom hSeries

private noncomputable def hSqSeries : PowerSeries IntPoly3 :=
  PowerSeries.mk fun k ↦ if Even k then catalanHSq ℤ (k / 2) else 0

private noncomputable def linProdSeries : PowerSeries IntPoly3 :=
  (1 - PowerSeries.C (X 0) * PowerSeries.X) *
    (1 - PowerSeries.C (X 1) * PowerSeries.X) *
    (1 - PowerSeries.C (X 2) * PowerSeries.X)

private noncomputable def linProdNegSeries : PowerSeries IntPoly3 :=
  (1 + PowerSeries.C (X 0) * PowerSeries.X) *
    (1 + PowerSeries.C (X 1) * PowerSeries.X) *
    (1 + PowerSeries.C (X 2) * PowerSeries.X)

private theorem hSeries_eq_prod :
    hSeries = geomSeries (X 0) * geomSeries (X 1) * geomSeries (X 2) := by
  have h := TauCeti.mk_hsymm_eq_prod_mk_pow (σ := Fin 3) ℤ
  rw [Fin.prod_univ_three] at h
  exact h

private theorem linProdSeries_mul_hSeries : linProdSeries * hSeries = 1 := by
  rw [linProdSeries, hSeries_eq_prod]
  calc
    ((1 - PowerSeries.C (X 0) * PowerSeries.X) * (1 - PowerSeries.C (X 1) * PowerSeries.X) *
        (1 - PowerSeries.C (X 2) * PowerSeries.X)) *
      (geomSeries (X 0) * geomSeries (X 1) * geomSeries (X 2))
      = ((1 - PowerSeries.C (X 0) * PowerSeries.X) * geomSeries (X 0)) *
        ((1 - PowerSeries.C (X 1) * PowerSeries.X) * geomSeries (X 1)) *
        ((1 - PowerSeries.C (X 2) * PowerSeries.X) * geomSeries (X 2)) := by ring
    _ = 1 := by
      rw [one_sub_C_mul_X_mul_geomSeries, one_sub_C_mul_X_mul_geomSeries,
        one_sub_C_mul_X_mul_geomSeries, one_mul, one_mul]

private theorem evalNegHom_linProdSeries :
    PowerSeries.evalNegHom linProdSeries = linProdNegSeries := by
  simp only [linProdSeries, linProdNegSeries, map_mul, map_sub, map_one, evalNegHom_C,
    PowerSeries.evalNegHom_X, mul_neg, sub_neg_eq_add]

private theorem linProdNegSeries_mul_hNegSeries : linProdNegSeries * hNegSeries = 1 := by
  have h := congrArg PowerSeries.evalNegHom linProdSeries_mul_hSeries
  rw [map_mul, map_one, evalNegHom_linProdSeries] at h
  exact h

private noncomputable def sqRingHom : IntPoly3 →+* IntPoly3 :=
  (MvPolynomial.aeval (fun i : Fin 3 ↦ (X i : IntPoly3) ^ 2)).toRingHom

private theorem hSqSeries_eq_prod :
    hSqSeries = geomSq ((X 0 : IntPoly3) ^ 2) * geomSq ((X 1 : IntPoly3) ^ 2) *
      geomSq ((X 2 : IntPoly3) ^ 2) := by
  have hsq : hSqSeries = PowerSeries.map sqRingHom (evenExpand hSeries) := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [hSqSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, coeff_evenExpand, hSeries,
      PowerSeries.coeff_mk]
    split_ifs with hk
    · rfl
    · simp
  have hmap_geom (i : Fin 3) :
      PowerSeries.map sqRingHom (evenExpand (geomSeries (X i))) =
        geomSq ((X i : IntPoly3) ^ 2) := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, coeff_evenExpand, geomSq, coeff_evenExpand, coeff_geomSeries,
      coeff_geomSeries]
    split_ifs with hk
    · simp [sqRingHom, map_pow, MvPolynomial.aeval_X]
    · simp
  rw [hsq, hSeries_eq_prod, evenExpand_mul, evenExpand_mul, map_mul, map_mul, hmap_geom 0,
    hmap_geom 1, hmap_geom 2]

private theorem linProd_mul_linProdNeg_mul_hSqSeries :
    linProdSeries * linProdNegSeries * hSqSeries = 1 := by
  have h0 : (1 - PowerSeries.C (X 0) * PowerSeries.X) * (1 + PowerSeries.C (X 0) * PowerSeries.X) =
      1 - PowerSeries.C ((X 0 : IntPoly3) ^ 2) * PowerSeries.X ^ 2 := by
    rw [map_pow]
    ring
  have h1 : (1 - PowerSeries.C (X 1) * PowerSeries.X) * (1 + PowerSeries.C (X 1) * PowerSeries.X) =
      1 - PowerSeries.C ((X 1 : IntPoly3) ^ 2) * PowerSeries.X ^ 2 := by
    rw [map_pow]
    ring
  have h2 : (1 - PowerSeries.C (X 2) * PowerSeries.X) * (1 + PowerSeries.C (X 2) * PowerSeries.X) =
      1 - PowerSeries.C ((X 2 : IntPoly3) ^ 2) * PowerSeries.X ^ 2 := by
    rw [map_pow]
    ring
  rw [linProdSeries, linProdNegSeries, hSqSeries_eq_prod]
  calc
    (((1 - PowerSeries.C (X 0) * PowerSeries.X) * (1 - PowerSeries.C (X 1) * PowerSeries.X) *
          (1 - PowerSeries.C (X 2) * PowerSeries.X)) *
        ((1 + PowerSeries.C (X 0) * PowerSeries.X) * (1 + PowerSeries.C (X 1) * PowerSeries.X) *
          (1 + PowerSeries.C (X 2) * PowerSeries.X))) *
      (geomSq ((X 0 : IntPoly3) ^ 2) * geomSq ((X 1 : IntPoly3) ^ 2) *
        geomSq ((X 2 : IntPoly3) ^ 2))
      = (((1 - PowerSeries.C (X 0) * PowerSeries.X) * (1 + PowerSeries.C (X 0) * PowerSeries.X)) *
          geomSq ((X 0 : IntPoly3) ^ 2)) *
        (((1 - PowerSeries.C (X 1) * PowerSeries.X) * (1 + PowerSeries.C (X 1) * PowerSeries.X)) *
          geomSq ((X 1 : IntPoly3) ^ 2)) *
        (((1 - PowerSeries.C (X 2) * PowerSeries.X) * (1 + PowerSeries.C (X 2) * PowerSeries.X)) *
          geomSq ((X 2 : IntPoly3) ^ 2)) := by ring
    _ = 1 := by
      rw [h0, h1, h2, one_sub_C_mul_X_sq_mul_geomSq, one_sub_C_mul_X_sq_mul_geomSq,
        one_sub_C_mul_X_sq_mul_geomSq, one_mul, one_mul]

private theorem geom_diff_series_identity :
    geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2) =
      -2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries +
        PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 *
          (hSeries * geomSeries (catalanP ℤ)) := by
  have hpoly :
      (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
        ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdSeries) =
      -2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) ^ 2 +
        PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 := by
    have hP : (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * geomSeries (catalanP ℤ) = 1 :=
      one_sub_C_mul_X_mul_geomSeries _
    have h0 : (1 - PowerSeries.C (X 0) * PowerSeries.X) * geomSeries (X 0) = 1 :=
      one_sub_C_mul_X_mul_geomSeries _
    have h1 : (1 - PowerSeries.C (X 1) * PowerSeries.X) * geomSeries (X 1) = 1 :=
      one_sub_C_mul_X_mul_geomSeries _
    have h2 : (1 - PowerSeries.C (X 2) * PowerSeries.X) * geomSeries (X 2) = 1 :=
      one_sub_C_mul_X_mul_geomSeries _
    have hexpand :
        (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
          ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdSeries) =
        linProdSeries -
          (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
            (1 - PowerSeries.C (X 1) * PowerSeries.X) *
            (1 - PowerSeries.C (X 2) * PowerSeries.X) -
          (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
            (1 - PowerSeries.C (X 0) * PowerSeries.X) *
            (1 - PowerSeries.C (X 2) * PowerSeries.X) -
          (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
            (1 - PowerSeries.C (X 0) * PowerSeries.X) *
            (1 - PowerSeries.C (X 1) * PowerSeries.X) := by
      rw [linProdSeries]
      calc
        (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
            ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
              ((1 - PowerSeries.C (X 0) * PowerSeries.X) *
                (1 - PowerSeries.C (X 1) * PowerSeries.X) *
                (1 - PowerSeries.C (X 2) * PowerSeries.X)))
          = ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * geomSeries (catalanP ℤ)) *
              ((1 - PowerSeries.C (X 0) * PowerSeries.X) *
                (1 - PowerSeries.C (X 1) * PowerSeries.X) *
                (1 - PowerSeries.C (X 2) * PowerSeries.X)) -
            ((1 - PowerSeries.C (X 0) * PowerSeries.X) * geomSeries (X 0)) *
              ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
                (1 - PowerSeries.C (X 1) * PowerSeries.X) *
                (1 - PowerSeries.C (X 2) * PowerSeries.X)) -
            ((1 - PowerSeries.C (X 1) * PowerSeries.X) * geomSeries (X 1)) *
              ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
                (1 - PowerSeries.C (X 0) * PowerSeries.X) *
                (1 - PowerSeries.C (X 2) * PowerSeries.X)) -
            ((1 - PowerSeries.C (X 2) * PowerSeries.X) * geomSeries (X 2)) *
              ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
                (1 - PowerSeries.C (X 0) * PowerSeries.X) *
                (1 - PowerSeries.C (X 1) * PowerSeries.X)) := by ring
        _ = _ := by rw [hP, h0, h1, h2]; ring
    rw [hexpand, linProdSeries, catalanP_def, catalanPairProd_def]
    simp only [map_add, map_mul]
    ring
  have hmul := congrArg (· * (hSeries * geomSeries (catalanP ℤ))) hpoly
  have hP : (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * geomSeries (catalanP ℤ) = 1 :=
    one_sub_C_mul_X_mul_geomSeries _
  have hlhs :
      (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
        ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdSeries) *
        (hSeries * geomSeries (catalanP ℤ)) =
      geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2) := by
    calc
      (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
          ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdSeries) *
          (hSeries * geomSeries (catalanP ℤ))
        = (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) *
            (linProdSeries * hSeries) *
            ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * geomSeries (catalanP ℤ)) := by
          ring
      _ = _ := by rw [linProdSeries_mul_hSeries, hP, mul_one, mul_one]
  have hrhs :
      (-2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) ^ 2 +
          PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3) *
        (hSeries * geomSeries (catalanP ℤ)) =
      -2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries +
        PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 *
          (hSeries * geomSeries (catalanP ℤ)) := by
    calc
      (-2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) ^ 2 +
          PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3) *
        (hSeries * geomSeries (catalanP ℤ))
        = -2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries *
            ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * geomSeries (catalanP ℤ)) +
          PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 *
            (hSeries * geomSeries (catalanP ℤ)) := by ring
      _ = _ := by rw [hP, mul_one]
  rw [hlhs, hrhs] at hmul
  exact hmul

private theorem hSeries_symm_diff_identity :
    (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries -
      (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hNegSeries =
    -2 * PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 * hSqSeries := by
  have hpoly :
      ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries -
          (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hNegSeries) *
        (linProdSeries * linProdNegSeries) =
      -2 * PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 := by
    have hexpand :
        ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries -
            (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hNegSeries) *
          (linProdSeries * linProdNegSeries) =
        (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdNegSeries -
          (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * linProdSeries := by
      calc
        ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries -
            (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hNegSeries) *
          (linProdSeries * linProdNegSeries)
          = (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
              (linProdSeries * hSeries) * linProdNegSeries -
            (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) *
              (linProdNegSeries * hNegSeries) * linProdSeries := by ring
        _ = _ := by
          rw [linProdSeries_mul_hSeries, linProdNegSeries_mul_hNegSeries, mul_one, mul_one]
    rw [hexpand, linProdSeries, linProdNegSeries, catalanP_def, catalanPairProd_def]
    simp only [map_add, map_mul]
    ring
  have hmul := congrArg (· * hSqSeries) hpoly
  rw [mul_assoc, linProd_mul_linProdNeg_mul_hSqSeries, mul_one] at hmul
  exact hmul

private theorem coeff_odd_hSeries_term (k : ℕ) :
    PowerSeries.coeff (2 * k + 3)
        (-2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries) =
      2 * catalanPairProd ℤ * catalanHSq ℤ k := by
  have hev :
      (1 + PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hNegSeries =
        PowerSeries.evalNegHom ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries) := by
    simp only [hNegSeries, map_mul, map_sub, map_one, evalNegHom_C, PowerSeries.evalNegHom_X,
      mul_neg, sub_neg_eq_add]
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 3)) hSeries_symm_diff_identity
  rw [hev, map_sub, PowerSeries.evalNegHom, PowerSeries.coeff_rescale] at hcoeff
  have hodd : (-1 : IntPoly3) ^ (2 * k + 3) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hodd, neg_one_mul, sub_neg_eq_add, ← two_mul] at hcoeff
  have hrhs :
      PowerSeries.coeff (2 * k + 3)
          (-2 * PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 * hSqSeries) =
        -2 * catalanPairProd ℤ * catalanHSq ℤ k := by
    have hsplit :
        -2 * PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 * hSqSeries =
          PowerSeries.C (-2 * catalanPairProd ℤ) *
            (PowerSeries.X * (PowerSeries.X * (PowerSeries.X * hSqSeries))) := by
      rw [map_mul, map_neg, map_ofNat]
      ring
    rw [hsplit, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, hSqSeries, PowerSeries.coeff_mk,
      ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul k) h)]
    have hk : 2 * k / 2 = k := by omega
    rw [hk]
  rw [hrhs] at hcoeff
  have hcancel :
      PowerSeries.coeff (2 * k + 3)
          ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries) =
        -(catalanPairProd ℤ * catalanHSq ℤ k) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : IntPoly3) ≠ 0)
    calc
      2 * PowerSeries.coeff (2 * k + 3)
            ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries)
        = -2 * catalanPairProd ℤ * catalanHSq ℤ k := hcoeff
      _ = 2 * -(catalanPairProd ℤ * catalanHSq ℤ k) := by ring
  have hrew :
      -2 * (1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries =
        ((-2 : ℤ) : PowerSeries IntPoly3) *
          ((1 - PowerSeries.C (catalanP ℤ) * PowerSeries.X) * hSeries) := by
    push_cast
    ring
  rw [hrew, PowerSeries.coeff_intCast_mul, hcancel]
  ring

private theorem catalan_mul_identity_int {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    catalanPairProd ℤ * catalanSum ℤ n = catalanPowerDiff ℤ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := by
    obtain ⟨r, rfl⟩ := hn_odd
    exact ⟨r - 1, by omega⟩
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 3)) geom_diff_series_identity
  have hlhs :
      PowerSeries.coeff (2 * k + 3)
          (geomSeries (catalanP ℤ) - geomSeries (X 0) - geomSeries (X 1) - geomSeries (X 2)) =
        catalanPowerDiff ℤ (2 * k + 3) := by
    simp only [map_sub, coeff_geomSeries, catalanPowerDiff_def, catalanP_def]
  have hrhs2 :
      PowerSeries.coeff (2 * k + 3)
          (PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 *
            (hSeries * geomSeries (catalanP ℤ))) =
        catalanPairProd ℤ *
          ∑ m ∈ Finset.range (2 * k + 1), catalanH ℤ m * catalanP ℤ ^ (2 * k - m) := by
    have hsplit :
        PowerSeries.C (catalanPairProd ℤ) * PowerSeries.X ^ 3 *
            (hSeries * geomSeries (catalanP ℤ)) =
          PowerSeries.C (catalanPairProd ℤ) *
            (PowerSeries.X * (PowerSeries.X * (PowerSeries.X *
              (hSeries * geomSeries (catalanP ℤ))))) := by
      ring
    rw [hsplit, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hSeries, PowerSeries.coeff_mk, coeff_geomSeries]
  rw [hlhs, map_add, coeff_odd_hSeries_term, hrhs2] at hcoeff
  rw [hcoeff, catalanSum_def]
  have h1 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
  have h2 : (2 * k + 3 - 3) / 2 = k := by omega
  rw [h1, h2]
  have h3 :
      ∑ m ∈ Finset.range (2 * k + 1), catalanH ℤ m * catalanP ℤ ^ (2 * k + 3 - 3 - m) =
        ∑ m ∈ Finset.range (2 * k + 1), catalanH ℤ m * catalanP ℤ ^ (2 * k - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hexp : 2 * k + 3 - 3 - m = 2 * k - m := by omega
    rw [hexp]
  rw [h3]
  ring

end GeneratingFunctionProof

section MainTheorems

/-- **Catalan's 1861/1885 polynomial identity**: for every odd integer `n ≥ 3` and every
commutative ring `R`,
`(x + y)(y + z)(z + x) * (∑_{m=0}^{n-3} H_m(x, y, z) P^{n-3-m} + 2 H_{(n-3)/2}(x^2, y^2, z^2))`
`= (x + y + z)^n - x^n - y^n - z^n`. -/
theorem catalan_mul_identity (R : Type*) [CommRing R] {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    catalanPairProd R * catalanSum R n = catalanPowerDiff R n := by
  have h := congrArg (MvPolynomial.map (Int.castRingHom R)) (catalan_mul_identity_int hn_odd hn)
  simpa only [map_mul, catalanPairProd_map, catalanSum_map, catalanPowerDiff_map] using h

/-- Divisibility of `(x + y + z)^n - x^n - y^n - z^n` by `(x + y)(y + z)(z + x)` for odd `n ≥ 3`
over an arbitrary commutative ring `R`. -/
theorem catalanPairProd_dvd_catalanPowerDiff (R : Type*) [CommRing R] {n : ℕ}
    (hn_odd : Odd n) (hn : 3 ≤ n) :
    catalanPairProd R ∣ catalanPowerDiff R n :=
  ⟨catalanSum R n, (catalan_mul_identity R hn_odd hn).symm⟩

private theorem X_add_X_ne_zero (R : Type*) [CommRing R] [Nontrivial R]
    {i j : Fin 3} (hij : i ≠ j) :
    (X i + X j : MvPolynomial (Fin 3) R) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single i 1)) h
  have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := by
    intro hsingle
    exact hij (Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0) |>.mp hsingle.symm)
  simp [MvPolynomial.coeff_X, hne] at hc

/-- Over any integral domain `R`, the denominator `(x + y)(y + z)(z + x)` is nonzero in
`R[x, y, z]`. -/
theorem catalanPairProd_ne_zero (R : Type*) [CommRing R] [IsDomain R] :
    catalanPairProd R ≠ 0 := by
  rw [catalanPairProd_def]
  exact mul_ne_zero (mul_ne_zero (X_add_X_ne_zero R (by decide)) (X_add_X_ne_zero R (by decide)))
    (X_add_X_ne_zero R (by decide))

/-- **Catalan's quotient formula in the fraction field**: for every odd integer `n ≥ 3` and every
integral domain `R`,
`((x + y + z)^n - x^n - y^n - z^n) / ((x + y)(y + z)(z + x))`
equals `∑_{m=0}^{n-3} H_m(x, y, z) P^{n-3-m} + 2 H_{(n-3)/2}(x^2, y^2, z^2)` in
`FractionRing (MvPolynomial (Fin 3) R)`. -/
theorem catalan_fraction_identity (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    (hn_odd : Odd n) (hn : 3 ≤ n) :
    algebraMap (MvPolynomial (Fin 3) R) (FractionRing (MvPolynomial (Fin 3) R))
        (catalanPowerDiff R n) /
      algebraMap (MvPolynomial (Fin 3) R) (FractionRing (MvPolynomial (Fin 3) R))
        (catalanPairProd R) =
      algebraMap (MvPolynomial (Fin 3) R) (FractionRing (MvPolynomial (Fin 3) R))
        (catalanSum R n) := by
  rw [← catalan_mul_identity R hn_odd hn, map_mul]
  exact mul_div_cancel_left₀ _
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr (catalanPairProd_ne_zero R)))

/-- Catalan's fraction-field identity specialized to `E_{3,n}(x, y, z) ∈ ℤ[x, y, z]`. -/
theorem catalanE3_fraction_identity {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
        (catalanPowerDiff ℤ n) /
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
        (catalanPairProd ℤ) =
      algebraMap (MvPolynomial (Fin 3) ℤ) (FractionRing (MvPolynomial (Fin 3) ℤ))
        (catalanE3 n) :=
  catalan_fraction_identity ℤ hn_odd hn

end MainTheorems

end Papers.arxiv_2303_12523
