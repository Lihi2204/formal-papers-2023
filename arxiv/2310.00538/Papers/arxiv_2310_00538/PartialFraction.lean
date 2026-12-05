module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00538.GeneratingSeries
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Basic

/-!
# Partial Fraction Expansion and General Double Partition Reduction

This module formalizes the polynomial partial fraction expansion over `LaurentSeries ℤ` and the
General Double Partition Reduction Theorem from Boris Rubinstein,
*On Cayley algorithm for double partition* (`arXiv:2310.00538`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_00538.cayleyDenomPoly`, `Papers.arxiv_2310_00538.cayleyPi`,
  `Papers.arxiv_2310_00538.cayleyPiInv`, `Papers.arxiv_2310_00538.cayleyNumCoeffPoly`,
  `Papers.arxiv_2310_00538.cayleyNumPoly`,
  `Papers.arxiv_2310_00538.cayley_partial_fraction`,
  `Papers.arxiv_2310_00538.doublePartitionGF_eq_sum_cayleyTermPS`: polynomial partial fraction
  decomposition over `LaurentSeries ℤ` without coprimality or positivity assumptions on $b_i$.
- `Papers.arxiv_2310_00538.coeff_cayleyTermPS_eq_generalTerm`,
  `Papers.arxiv_2310_00538.doublePartition_eq_sum_generalTerm`: coefficient extraction and the
  General Double Partition Reduction Theorem $W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m
  \bar{W}^2_i(\mathbf{s})$.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- , , , ,
  , : `cayleyDenomPoly`, `cayleyPi`, `cayleyPiInv`,
  `cayleyNumCoeffPoly`, `cayleyNumPoly`, `cayley_partial_fraction`,
  `doublePartitionGF_eq_sum_cayleyTermPS`.
- –, , ,
  : `coeff_cayleyTermPS_eq_generalTerm`,
  `doublePartition_eq_sum_generalTerm`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for typographical extraneous
summation signs in Appendix A (–).
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

/-! ### Section 3.1: Partial Fraction Expansion over `LaurentSeries ℤ` -/

section PartialFractionExpansion

private theorem expansionCoeff_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jx jy : ℤ) :
    expansionCoeff D i jx jy =
      ((Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)).filter
        fun K ↦ coeffShiftX D i K = jx ∧ coeffShiftY D i K = jy).card := rfl

private theorem coeffShiftX_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) :
    coeffShiftX D i K =
      (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
        (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) := rfl

private theorem coeffShiftY_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) :
    coeffShiftY D i K = (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ) := rfl

private theorem generalColumnArg_def (b β r ρ jx jy : ℤ) :
    generalColumnArg b β r ρ jx jy = r - jx - b * ((ρ - jy) / β) := rfl

private theorem generalTerm_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    (i : Fin m) :
    generalTerm D s i =
      let jy := s 1 % (D 1 i : ℤ)
      ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
        (expansionCoeff D i jx jy : ℤ) *
          signedScalarPartition (cayleyGenVec D i)
            (generalColumnArg (D 0 i) (D 1 i) (s 0) (s 1) jx jy) := rfl

/-- Column denominator polynomial $1 - x^{b_i} Y^{\beta_i}$ in `Polynomial (LaurentSeries ℤ)`. -/
noncomputable def cayleyDenomPoly {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    Polynomial (LaurentSeries ℤ) :=
  1 - Polynomial.C (laurentMonomial (D 0 i : ℤ)) * Polynomial.X ^ (D 1 i)

/-- Product $\Pi_i(x) = \prod_{j \ne i} (1 - x^{d_{ij}})$ in `LaurentSeries ℤ`. -/
noncomputable def cayleyPi {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    LaurentSeries ℤ :=
  ∏ j : {j : Fin m // j ≠ i}, oneSubLaurent (cayleyGenVec D i j)

/-- Inverse product $\Pi_i(x)^{-1} = \prod_{j \ne i} (1 - x^{d_{ij}})^{-1}$ in `LaurentSeries ℤ`. -/
noncomputable def cayleyPiInv {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    LaurentSeries ℤ :=
  ∏ j : {j : Fin m // j ≠ i}, invOneSubLaurent (cayleyGenVec D i j)

/-- Under pairwise noncollinearity, `cayleyPi D i * cayleyPiInv D i = 1`. -/
theorem cayleyPi_mul_cayleyPiInv {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (i : Fin m) :
    cayleyPi D i * cayleyPiInv D i = 1 := by
  rw [cayleyPi, cayleyPiInv, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ oneSubLaurent_mul_invOneSubLaurent (hnc i j)

/-- Under pairwise noncollinearity, `cayleyPiInv D i * cayleyPi D i = 1`. -/
theorem cayleyPiInv_mul_cayleyPi {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (i : Fin m) :
    cayleyPiInv D i * cayleyPi D i = 1 := by
  rw [mul_comm]
  exact cayleyPi_mul_cayleyPiInv hnc i

/-- Coefficient polynomial $A_{i, j_y}(x) = \sum_{j_x = N_i^-}^{N_i^+} a_{i, j_x, j_y} x^{j_x}$
in `LaurentSeries ℤ`. -/
noncomputable def cayleyNumCoeffPoly {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jy : ℕ) : LaurentSeries ℤ :=
  ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
    (expansionCoeff D i jx jy : ℤ) • laurentMonomial jx

/-- Partial-fraction numerator polynomial
$A_i(x, Y) = \Pi_i(x)^{-1} \sum_{j_y = 0}^{\beta_i - 1} A_{i, j_y}(x) Y^{j_y}$ in
`Polynomial (LaurentSeries ℤ)`. -/
noncomputable def cayleyNumPoly {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    Polynomial (LaurentSeries ℤ) :=
  Polynomial.C (cayleyPiInv D i) *
    ∑ jy ∈ Finset.range (D 1 i), Polynomial.C (cayleyNumCoeffPoly D i jy) * Polynomial.X ^ jy

private theorem cayleyNumPoly_natDegree_lt {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) :
    (cayleyNumPoly D i).natDegree < D 1 i := by
  rw [cayleyNumPoly]
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hβ, fun jy hjy ↦ ?_⟩
  refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_X_pow]
  exact Finset.mem_range.mp hjy

private theorem one_sub_mul_geom_sum {R : Type*} [Ring R] (z : R) (n : ℕ) :
    (1 - z) * ∑ k ∈ Finset.range n, z ^ k = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul, sub_add_sub_cancel]

private theorem cayleyDenomPoly_isCoprime {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i j : Fin m} (hij : i ≠ j) :
    IsCoprime (cayleyDenomPoly D i) (cayleyDenomPoly D j) := by
  let bi : ℤ := (D 0 i : ℤ)
  let bj : ℤ := (D 0 j : ℤ)
  let βi : ℕ := D 1 i
  let βj : ℕ := D 1 j
  let zi : Polynomial (LaurentSeries ℤ) := Polynomial.C (laurentMonomial bi) * Polynomial.X ^ βi
  let zj : Polynomial (LaurentSeries ℤ) := Polynomial.C (laurentMonomial bj) * Polynomial.X ^ βj
  let A : Polynomial (LaurentSeries ℤ) := ∑ u ∈ Finset.range βj, zi ^ u
  let B : Polynomial (LaurentSeries ℤ) := ∑ v ∈ Finset.range βi, zj ^ v
  have hfiA : cayleyDenomPoly D i * A =
      1 - Polynomial.C (laurentMonomial (bi * (βj : ℤ))) * Polynomial.X ^ (βi * βj) := by
    have h1 := one_sub_mul_geom_sum zi βj
    change cayleyDenomPoly D i * A = 1 - zi ^ βj at h1
    rw [h1]
    dsimp only [zi]
    rw [mul_pow, ← map_pow, laurentMonomial_pow, ← pow_mul]
    congr 4
    exact (mul_comm bi (βj : ℤ)).symm
  have hfjB : cayleyDenomPoly D j * B =
      1 - Polynomial.C (laurentMonomial (bj * (βi : ℤ))) * Polynomial.X ^ (βi * βj) := by
    have h1 := one_sub_mul_geom_sum zj βi
    change cayleyDenomPoly D j * B = 1 - zj ^ βi at h1
    rw [h1]
    dsimp only [zj]
    rw [mul_pow, ← map_pow, laurentMonomial_pow, ← pow_mul]
    congr 2
    · congr 2; ring
    · rw [Nat.mul_comm]
  let d_ij : ℤ := cayleyGenVec D i ⟨j, hij.symm⟩
  have hd_ne : d_ij ≠ 0 := hnc i ⟨j, hij.symm⟩
  have hd_eq : d_ij = bj * (βi : ℤ) - bi * (βj : ℤ) := cayleyGenVec_apply D i ⟨j, hij.symm⟩
  let w : LaurentSeries ℤ := laurentMonomial (bi * (βj : ℤ)) * oneSubLaurent d_ij
  let wInv : LaurentSeries ℤ := laurentMonomial (-(bi * (βj : ℤ))) * invOneSubLaurent d_ij
  have hw_mul : w * wInv = 1 := by
    dsimp only [w, wInv]
    calc
      (laurentMonomial (bi * (βj : ℤ)) * oneSubLaurent d_ij) *
          (laurentMonomial (-(bi * (βj : ℤ))) * invOneSubLaurent d_ij)
        = (laurentMonomial (bi * (βj : ℤ)) * laurentMonomial (-(bi * (βj : ℤ)))) *
            (oneSubLaurent d_ij * invOneSubLaurent d_ij) := by ring
      _ = 1 := by
          rw [laurentMonomial_mul_neg, oneSubLaurent_mul_invOneSubLaurent hd_ne, mul_one]
  have hw_coeff : laurentMonomial (bi * (βj : ℤ)) - laurentMonomial (bj * (βi : ℤ)) = w := by
    dsimp only [w]
    rw [oneSubLaurent_def, mul_sub, mul_one, ← laurentMonomial_add]
    congr 2
    omega
  have hdiff : cayleyDenomPoly D j * B - cayleyDenomPoly D i * A =
      Polynomial.C w * Polynomial.X ^ (βi * βj) := by
    rw [hfjB, hfiA]
    have hsub : (1 - Polynomial.C (laurentMonomial (bj * (βi : ℤ))) * Polynomial.X ^ (βi * βj)) -
        (1 - Polynomial.C (laurentMonomial (bi * (βj : ℤ))) * Polynomial.X ^ (βi * βj)) =
        Polynomial.C (laurentMonomial (bi * (βj : ℤ)) - laurentMonomial (bj * (βi : ℤ))) *
          Polynomial.X ^ (βi * βj) := by rw [map_sub]; ring
    rw [hsub, hw_coeff]
  let cPoly : Polynomial (LaurentSeries ℤ) :=
    Polynomial.C (laurentMonomial (bi * (βj : ℤ)) * wInv)
  refine ⟨A - A * cPoly, B * cPoly, ?_⟩
  have hmon : Polynomial.C (laurentMonomial (bi * (βj : ℤ))) * Polynomial.X ^ (βi * βj) =
      (cayleyDenomPoly D j * B - cayleyDenomPoly D i * A) * cPoly := by
    rw [hdiff]
    dsimp only [cPoly]
    refine (?_ : Polynomial.C w * Polynomial.X ^ (βi * βj) *
        Polynomial.C (laurentMonomial (bi * (βj : ℤ)) * wInv) = _).symm
    calc
      Polynomial.C w * Polynomial.X ^ (βi * βj) *
          Polynomial.C (laurentMonomial (bi * (βj : ℤ)) * wInv)
        = Polynomial.C (w * (laurentMonomial (bi * (βj : ℤ)) * wInv)) *
            Polynomial.X ^ (βi * βj) := by
          rw [mul_right_comm, ← map_mul]
      _ = Polynomial.C (laurentMonomial (bi * (βj : ℤ)) * (w * wInv)) *
            Polynomial.X ^ (βi * βj) := by
          congr 2; ring
      _ = Polynomial.C (laurentMonomial (bi * (βj : ℤ))) * Polynomial.X ^ (βi * βj) := by
          rw [hw_mul, mul_one]
  calc
    (A - A * cPoly) * cayleyDenomPoly D i + (B * cPoly) * cayleyDenomPoly D j
      = cayleyDenomPoly D i * A +
          (cayleyDenomPoly D j * B - cayleyDenomPoly D i * A) * cPoly := by
        ring
    _ = cayleyDenomPoly D i * A +
          Polynomial.C (laurentMonomial (bi * (βj : ℤ))) * Polynomial.X ^ (βi * βj) := by
        rw [hmon]
    _ = 1 := by rw [hfiA]; ring

/-- Box-sum expansion of the numerator polynomial
$\sum_{j_y = 0}^{\beta_i - 1} A_{i, j_y}(x) Y^{j_y}$. -/
theorem sum_cayleyNumCoeffPoly_eq_box {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) :
    (∑ jy ∈ Finset.range (D 1 i), Polynomial.C (cayleyNumCoeffPoly D i jy) * Polynomial.X ^ jy) =
      ∑ K ∈ Fintype.piFinset (fun _ : {j : Fin m // j ≠ i} ↦ Finset.range (D 1 i)),
        Polynomial.C (laurentMonomial (coeffShiftX D i K)) *
          Polynomial.X ^ ((∑ j, K j * D 1 j.1) % D 1 i) := by
  let βi : ℕ := D 1 i
  let box := Fintype.piFinset fun _ : {j : Fin m // j ≠ i} ↦ Finset.range βi
  have hterm : ∀ jy ∈ Finset.range βi,
      Polynomial.C (cayleyNumCoeffPoly D i jy) * Polynomial.X ^ jy =
        ∑ K ∈ box, if coeffShiftX D i K ∈ Finset.Icc (coeffMin D i) (coeffMax D i) ∧
            (∑ j, K j * D 1 j.1) % βi = jy then
          Polynomial.C (laurentMonomial (coeffShiftX D i K)) * Polynomial.X ^ jy else 0 := by
    intro jy _
    simp only [cayleyNumCoeffPoly, expansionCoeff_def, box, βi, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_smul, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hK : coeffShiftX D i K ∈ Finset.Icc (coeffMin D i) (coeffMax D i) ∧
        (∑ j, K j * D 1 j.1) % D 1 i = jy
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h, Finset.sum_eq_single (coeffShiftX D i K)]
      · have hcond : coeffShiftX D i K = coeffShiftX D i K ∧ coeffShiftY D i K = (jy : ℤ) :=
          ⟨rfl, by rw [coeffShiftY_def, hK.2]⟩
        simp [hcond]
      · intro jx _ hjx
        have hcond : ¬ (coeffShiftX D i K = jx ∧ coeffShiftY D i K = (jy : ℤ)) :=
          fun h ↦ hjx h.1.symm
        simp [hcond]
      · intro hnot; exact absurd hK.1 hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK]
      refine Finset.sum_eq_zero fun jx hjx ↦ ?_
      have hcond : ¬ (coeffShiftX D i K = jx ∧ coeffShiftY D i K = (jy : ℤ)) := by
        rintro ⟨rfl, hy⟩
        apply hK
        refine ⟨hjx, ?_⟩
        rw [coeffShiftY_def, Nat.cast_inj] at hy
        exact hy
      simp [hcond]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hK_le : ∀ j, K j ≤ D 1 i - 1 := fun j ↦
    Nat.le_sub_one_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hK j))
  have hmem_x : coeffShiftX D i K ∈ Finset.Icc (coeffMin D i) (coeffMax D i) :=
    coeffShiftX_mem_Icc D i hK_le
  have hmem_y : (∑ j, K j * D 1 j.1) % D 1 i ∈ Finset.range (D 1 i) :=
    Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  rw [Finset.sum_eq_single ((∑ j, K j * D 1 j.1) % D 1 i)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hmem_x, rfl⟩ h]
  · intro jy _ hjy
    rw [ite_eq_right_iff.mpr fun h ↦ ?_]
    dsimp only [βi] at h
    exact absurd h.2.symm hjy
  · intro hnot
    exact absurd hmem_y hnot

private theorem laurentMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    laurentMonomial (∑ j ∈ s, f j) = ∏ j ∈ s, laurentMonomial (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, laurentMonomial_add, ih]

private theorem pow_sum_nat {R : Type*} [CommMonoid R] (x : R) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) :
    x ^ (∑ j ∈ s, f j) = ∏ j ∈ s, x ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, ih]

private theorem cayleyDenomPoly_dvd_sum_sub_one {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (hβ : ∀ k, 0 < D 1 k) (i : Fin m) :
    cayleyDenomPoly D i ∣
      (∑ k : Fin m, cayleyNumPoly D k * ∏ j ∈ Finset.univ.erase k, cayleyDenomPoly D j) - 1 := by
  let bi : ℤ := (D 0 i : ℤ)
  let βi : ℕ := D 1 i
  let R := LaurentSeries ℤ
  let I : Ideal (Polynomial R) := Ideal.span ({cayleyDenomPoly D i} : Set (Polynomial R))
  let π : Polynomial R →+* Polynomial R ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change π ((∑ k : Fin m,
    cayleyNumPoly D k * ∏ j ∈ Finset.univ.erase k, cayleyDenomPoly D j) - 1) = 0
  rw [map_sub, map_one, sub_eq_zero, map_sum]
  have hdenom_zero : π (cayleyDenomPoly D i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hX_pow_β : (π Polynomial.X) ^ βi = π (Polynomial.C (laurentMonomial (-bi))) := by
    have h0 : 1 - π (Polynomial.C (laurentMonomial bi)) * (π Polynomial.X) ^ βi = 0 := by
      simpa [cayleyDenomPoly, bi, βi] using hdenom_zero
    have h1 : π (Polynomial.C (laurentMonomial bi)) * (π Polynomial.X) ^ βi = 1 :=
      (sub_eq_zero.mp h0).symm
    calc
      (π Polynomial.X) ^ βi
        = π (Polynomial.C (laurentMonomial (-bi))) *
            (π (Polynomial.C (laurentMonomial bi)) * (π Polynomial.X) ^ βi) := by
          rw [← mul_assoc, ← map_mul, ← map_mul, laurentMonomial_neg_mul, map_one, map_one,
            one_mul]
      _ = π (Polynomial.C (laurentMonomial (-bi))) := by rw [h1, mul_one]
  have hX_pow_any : ∀ M : ℕ,
      (π Polynomial.X) ^ M =
        π (Polynomial.C (laurentMonomial (-bi * ((M / βi : ℕ) : ℤ)))) *
          (π Polynomial.X) ^ (M % βi) := by
    intro M
    have hdiv : M = βi * (M / βi) + M % βi := (Nat.div_add_mod M βi).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hX_pow_β, ← map_pow, ← map_pow, laurentMonomial_pow]
    congr 4
    exact (mul_comm (-bi) ((M / βi : ℕ) : ℤ)).symm
  rw [Finset.sum_eq_single i]
  · rw [map_mul, cayleyNumPoly, map_mul, sum_cayleyNumCoeffPoly_eq_box D (hβ i), map_sum]
    have hbox_term : ∀ K : {j : Fin m // j ≠ i} → ℕ,
        π (Polynomial.C (laurentMonomial (coeffShiftX D i K)) *
            Polynomial.X ^ ((∑ j, K j * D 1 j.1) % D 1 i)) =
          ∏ j : {j : Fin m // j ≠ i},
            (π (Polynomial.C (laurentMonomial (D 0 j.1 : ℤ))) *
              (π Polynomial.X) ^ (D 1 j.1)) ^ (K j) := by
      intro K
      rw [map_mul, map_pow, coeffShiftX_def]
      have hsub_eq : (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
          bi * (((∑ j, K j * D 1 j.1) / βi : ℕ) : ℤ) =
          (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) +
            (-bi * (((∑ j, K j * D 1 j.1) / βi : ℕ) : ℤ)) := by ring
      rw [hsub_eq, laurentMonomial_add, map_mul, map_mul, mul_assoc, ← hX_pow_any]
      have hprod_b : laurentMonomial (∑ j : {j : Fin m // j ≠ i}, (K j : ℤ) * (D 0 j.1 : ℤ)) =
          ∏ j : {j : Fin m // j ≠ i}, laurentMonomial (D 0 j.1 : ℤ) ^ K j := by
        rw [laurentMonomial_sum]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← laurentMonomial_pow]
      have hprod_β : (π Polynomial.X) ^ (∑ j : {j : Fin m // j ≠ i}, K j * D 1 j.1) =
          ∏ j : {j : Fin m // j ≠ i}, ((π Polynomial.X) ^ (D 1 j.1)) ^ K j := by
        rw [pow_sum_nat]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Nat.mul_comm, pow_mul]
      rw [hprod_b, map_prod, map_prod, hprod_β, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, map_pow, mul_pow]
    simp_rw [hbox_term]
    rw [← Finset.prod_univ_sum]
    have herase : ∏ j ∈ Finset.univ.erase i, cayleyDenomPoly D j =
        ∏ j : {j : Fin m // j ≠ i}, cayleyDenomPoly D j.1 := by
      symm
      refine Finset.prod_nbij Subtype.val
        (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      intro j hj
      exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
    rw [herase, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
    have hfactor : ∀ j : {j : Fin m // j ≠ i},
        (∑ k ∈ Finset.range (D 1 i),
            (π (Polynomial.C (laurentMonomial (D 0 j.1 : ℤ))) *
              (π Polynomial.X) ^ (D 1 j.1)) ^ k) *
          π (cayleyDenomPoly D j.1) =
        π (Polynomial.C (oneSubLaurent (cayleyGenVec D i j))) := by
      intro j
      rw [mul_comm, cayleyDenomPoly, map_sub, map_one, map_mul, map_pow, one_sub_mul_geom_sum,
        mul_pow, ← pow_mul, Nat.mul_comm (D 1 j.1) βi, pow_mul, hX_pow_β,
        ← map_pow, ← map_pow, ← map_pow, ← map_pow, laurentMonomial_pow, laurentMonomial_pow,
        ← π.map_mul, ← Polynomial.C.map_mul, ← laurentMonomial_add, ← π.map_one, ← π.map_sub,
        ← Polynomial.C_1, ← Polynomial.C_sub, oneSubLaurent_def, cayleyGenVec_apply]
      congr 3
      dsimp only [bi, βi]
      ring_nf
    simp_rw [hfactor]
    rw [← map_prod, ← map_prod, ← π.map_mul, ← Polynomial.C.map_mul]
    change π (Polynomial.C (cayleyPiInv D i * cayleyPi D i)) = 1
    rw [cayleyPiInv_mul_cayleyPi hnc i, Polynomial.C_1, π.map_one]
  · intro k _ hki
    rw [map_mul]
    have hdvd : cayleyDenomPoly D i ∣ ∏ j ∈ Finset.univ.erase k, cayleyDenomPoly D j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
    have hzero : π (∏ j ∈ Finset.univ.erase k, cayleyDenomPoly D j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- **Polynomial partial fraction identity over `LaurentSeries ℤ`**: for $m \ge 1$, pairwise
noncollinear columns, and strictly positive
$\beta_i > 0$,
$$\sum_{i=1}^m A_i(x, Y) \prod_{j \ne i} (1 - x^{b_j} Y^{\beta_j}) = 1$$
in `Polynomial (LaurentSeries ℤ)`. -/
theorem cayley_partial_fraction {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (hβ : ∀ i, 0 < D 1 i) :
    ∑ i : Fin m, cayleyNumPoly D i * ∏ j ∈ Finset.univ.erase i, cayleyDenomPoly D j = 1 := by
  let b : Fin m → ℤ := fun i ↦ (D 0 i : ℤ)
  let β : Fin m → ℕ := fun i ↦ D 1 i
  let F : Polynomial (LaurentSeries ℤ) :=
    ∑ i : Fin m, cayleyNumPoly D i * ∏ j ∈ Finset.univ.erase i, cayleyDenomPoly D j
  let P : Polynomial (LaurentSeries ℤ) := ∏ i : Fin m, cayleyDenomPoly D i
  have hdvd_P : P ∣ F - 1 :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ cayleyDenomPoly_isCoprime hnc hij)
      fun i _ ↦ cayleyDenomPoly_dvd_sum_sub_one hnc hβ i
  let uInv : Fin m → LaurentSeries ℤ := fun i ↦ -laurentMonomial (-b i)
  let M : Fin m → Polynomial (LaurentSeries ℤ) := fun i ↦
    Polynomial.X ^ (β i) - Polynomial.C (laurentMonomial (-b i))
  have hM_eq : ∀ i : Fin m, Polynomial.C (uInv i) * cayleyDenomPoly D i = M i := by
    intro i
    simp only [uInv, cayleyDenomPoly, M, b, β, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      neg_mul, laurentMonomial_neg_mul, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hM_monic : ∀ i : Fin m, (M i).Monic := fun i ↦
    Polynomial.monic_X_pow_sub_C _ (Nat.ne_of_gt (hβ i))
  have hM_deg : ∀ i : Fin m, (M i).natDegree = β i := fun i ↦
    Polynomial.natDegree_X_pow_sub_C (a := laurentMonomial (-b i))
  let P_monic : Polynomial (LaurentSeries ℤ) := ∏ i : Fin m, M i
  have hP_monic_eq : P_monic = Polynomial.C (∏ i : Fin m, uInv i) * P := by
    dsimp only [P_monic, P]
    simp_rw [← hM_eq]
    rw [Finset.prod_mul_distrib, map_prod]
  have hdvd_monic : P_monic ∣ F - 1 := by
    refine dvd_trans ?_ hdvd_P
    refine ⟨Polynomial.C (∏ i : Fin m, (-laurentMonomial (b i))), ?_⟩
    rw [hP_monic_eq, mul_right_comm, ← map_mul, ← Finset.prod_mul_distrib]
    have hprod_one : (∏ i : Fin m, uInv i * (-laurentMonomial (b i))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      dsimp only [uInv]
      rw [neg_mul_neg, laurentMonomial_neg_mul]
    rw [hprod_one, map_one, one_mul]
  have hP_monic : P_monic.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hM_monic i
  have hP_deg : P_monic.natDegree = ∑ i : Fin m, β i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hM_monic i]
    exact Finset.sum_congr rfl fun i _ ↦ hM_deg i
  have hdeg_lt : (F - 1).natDegree < ∑ i : Fin m, β i := by
    have hsum_pos : 0 < ∑ i : Fin m, β i := by
      let i0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
      exact Finset.sum_pos' (fun i _ ↦ Nat.zero_le _) ⟨i0, Finset.mem_univ i0, hβ i0⟩
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
    dsimp only [F]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hsum_pos, fun i _ ↦ ?_⟩
    refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
    have herase_deg : (∏ j ∈ Finset.univ.erase i, cayleyDenomPoly D j).natDegree ≤
        ∑ j ∈ Finset.univ.erase i, β j := by
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [cayleyDenomPoly, β]
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      rw [Polynomial.natDegree_one, max_eq_right (Nat.zero_le _)]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    have hsplit : β i + ∑ j ∈ Finset.univ.erase i, β j = ∑ j : Fin m, β j :=
      Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have hlt_i : (cayleyNumPoly D i).natDegree < β i := cayleyNumPoly_natDegree_lt D (hβ i)
    omega
  by_contra hne
  have hsub_ne : F - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd_monic hsub_ne
  omega

private theorem coe_ps_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∑ j ∈ s, f j : Polynomial R) : PowerSeries R) =
      ∑ j ∈ s, (f j : PowerSeries R) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private theorem coe_ps_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    ((∏ j ∈ s, f j : Polynomial R) : PowerSeries R) =
      ∏ j ∈ s, (f j : PowerSeries R) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

/-- **Bivariate generating-series partial fraction decomposition**: in `PowerSeries
(LaurentSeries ℤ)`,
$$G(\mathbf{t}, \mathbf{D}) = \sum_{i=1}^m A_i(x, y) (1 - x^{b_i} y^{\beta_i})^{-1}.$$ -/
theorem doublePartitionGF_eq_sum_cayleyTermPS {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (hβ : ∀ i, 0 < D 1 i) :
    doublePartitionGF D =
      ∑ i : Fin m, (cayleyNumPoly D i : PowerSeries (LaurentSeries ℤ)) *
        colFactorPS (D 0 i) (D 1 i) := by
  have hpfe := congrArg Polynomial.coeToPowerSeries.ringHom (cayley_partial_fraction hm hnc hβ)
  rw [map_sum, map_one] at hpfe
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hpfe
  have hmul := congrArg (fun S ↦ S * doublePartitionGF D) hpfe
  rw [one_mul, Finset.sum_mul] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coe_mul, coe_ps_prod, mul_assoc]
  congr 1
  rw [doublePartitionGF_def,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ colFactorPS (D 0 j) (D 1 j))
      (Finset.mem_univ i)]
  have hcomm :
      (∏ j ∈ Finset.univ.erase i, (cayleyDenomPoly D j : PowerSeries (LaurentSeries ℤ))) *
          (colFactorPS (D 0 i) (D 1 i) *
            ∏ j ∈ Finset.univ.erase i, colFactorPS (D 0 j) (D 1 j)) =
        colFactorPS (D 0 i) (D 1 i) *
          ∏ j ∈ Finset.univ.erase i,
            ((cayleyDenomPoly D j : PowerSeries (LaurentSeries ℤ)) *
              colFactorPS (D 0 j) (D 1 j)) := by
    rw [← mul_assoc,
      mul_comm (∏ j ∈ Finset.univ.erase i, (cayleyDenomPoly D j : PowerSeries (LaurentSeries ℤ)))
        (colFactorPS (D 0 i) (D 1 i)),
      mul_assoc, ← Finset.prod_mul_distrib]
  rw [hcomm]
  have hprod_one :
      (∏ j ∈ Finset.univ.erase i,
        ((cayleyDenomPoly D j : PowerSeries (LaurentSeries ℤ)) *
          colFactorPS (D 0 j) (D 1 j))) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hdenom : (cayleyDenomPoly D j : PowerSeries (LaurentSeries ℤ)) =
        1 - PowerSeries.C (laurentMonomial (D 0 j : ℤ)) * PowerSeries.X ^ (D 1 j) := by
      simp [cayleyDenomPoly]
    rw [hdenom]
    exact oneSubColFactorPS_mul_colFactorPS (Or.inr (hβ j))
  rw [hprod_one, mul_one]

end PartialFractionExpansion

/-! ### Section 3.2 & 3.4: Coefficient Extraction and General Reduction Theorem -/

section GeneralReductionTheorem

/-- Coefficient extraction for $\Pi_i(x)^{-1} = \prod_{j \ne i} (1 - x^{d_{ij}})^{-1}$ recovers the
signed scalar partition function $W(t, \mathbf{d}_i)$. -/
theorem coeff_cayleyPiInv {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (i : Fin m) (t : ℤ) :
    (cayleyPiInv D i).coeff t = signedScalarPartition (cayleyGenVec D i) t := by
  let e := Fintype.equivFin {j : Fin m // j ≠ i}
  have hpi : cayleyPiInv D i = signedScalarGF (cayleyGenVec D i ∘ e.symm) := by
    dsimp only [cayleyPiInv]
    rw [signedScalarGF_def]
    refine Fintype.prod_equiv e (fun j ↦ invOneSubLaurent (cayleyGenVec D i j))
      (fun k ↦ invOneSubLaurent ((cayleyGenVec D i ∘ e.symm) k)) fun j ↦ ?_
    simp
  rw [hpi]
  have h1 := coeff_signedScalarGF (fun k ↦ hnc i (e.symm k)) t
  exact h1.trans (signedScalarPartition_comp_equiv e.symm (cayleyGenVec D i) t)

/-- Coefficient extraction for the $i$-th partial-fraction summand
$A_i(x, y)(1 - x^{b_i} y^{\beta_i})^{-1}$ recovers the generalized column contribution
$\bar{W}^2_i(\mathbf{s})$ (–). -/
theorem coeff_cayleyTermPS_eq_generalTerm {m : ℕ} {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) {i : Fin m} (hβ : 0 < D 1 i) {s : Fin 2 → ℤ}
    (hρ : 0 ≤ s 1) :
    (((cayleyNumPoly D i : PowerSeries (LaurentSeries ℤ)) *
        colFactorPS (D 0 i) (D 1 i)).coeff (s 1).toNat).coeff (s 0) =
      generalTerm D s i := by
  let bi : ℕ := D 0 i
  let βi : ℕ := D 1 i
  let ρ : ℕ := (s 1).toNat
  have hρ_cast : (ρ : ℤ) = s 1 := Int.toNat_of_nonneg hρ
  have hps : (cayleyNumPoly D i : PowerSeries (LaurentSeries ℤ)) * colFactorPS bi βi =
      PowerSeries.C (cayleyPiInv D i) *
        ∑ jy ∈ Finset.range βi,
          (PowerSeries.C (cayleyNumCoeffPoly D i jy) * PowerSeries.X ^ jy) *
            colFactorPS bi βi := by
    dsimp only [cayleyNumPoly]
    rw [Polynomial.coe_mul, Polynomial.coe_C,
      coe_ps_sum (Finset.range βi)
        (fun jy ↦ Polynomial.C (cayleyNumCoeffPoly D i jy) * Polynomial.X ^ jy),
      mul_assoc, Finset.sum_mul]
    refine congrArg (PowerSeries.C (cayleyPiInv D i) * ·)
      (Finset.sum_congr rfl fun jy _ ↦ ?_)
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  change (((cayleyNumPoly D i : PowerSeries (LaurentSeries ℤ)) *
    colFactorPS bi βi).coeff ρ).coeff (s 0) = generalTerm D s i
  rw [hps, PowerSeries.coeff_C_mul, map_sum (PowerSeries.coeff ρ), Finset.mul_sum,
    HahnSeries.coeff_sum]
  have hterm_jy : ∀ jy ∈ Finset.range βi,
      ((cayleyPiInv D i *
          ((PowerSeries.C (cayleyNumCoeffPoly D i jy) * PowerSeries.X ^ jy) *
            colFactorPS bi βi).coeff ρ).coeff (s 0)) =
        if jy = ρ % βi then
          (cayleyPiInv D i * (cayleyNumCoeffPoly D i jy *
            laurentMonomial ((bi : ℤ) * ((s 1 - (jy : ℤ)) / (βi : ℤ))))).coeff (s 0)
        else 0 := by
    intro jy hjy
    have hjy_lt : jy < βi := Finset.mem_range.mp hjy
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    by_cases hle : jy ≤ ρ
    · have hρ_split : ρ = (ρ - jy) + jy := (Nat.sub_add_cancel hle).symm
      conv_lhs => rw [hρ_split, PowerSeries.coeff_X_pow_mul]
      rw [coeff_colFactorPS_of_pos hβ (ρ - jy)]
      have hdvd_iff : βi ∣ (ρ - jy) ↔ jy = ρ % βi := by
        refine ⟨?_, ?_⟩
        · rintro ⟨q, hq⟩
          have hρ_eq : ρ = βi * q + jy := by omega
          rw [hρ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hjy_lt]
        · intro hmod
          have hdiv := Nat.div_add_mod ρ βi
          exact ⟨ρ / βi, by omega⟩
      by_cases hdvd : βi ∣ (ρ - jy)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hdvd_iff.mp hdvd) h]
        congr 4
        rcases hdvd with ⟨q, hq⟩
        have hq_nat : (ρ - jy) / βi = q :=
          (Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hβ) hq.symm).symm
        have hsub_z : s 1 - (jy : ℤ) = (βi : ℤ) * (q : ℤ) := by
          have h1 : ((ρ - jy : ℕ) : ℤ) = (ρ : ℤ) - (jy : ℤ) := Nat.cast_sub hle
          rw [← hρ_cast, ← h1, hq, Nat.cast_mul]
        have hq_z : (s 1 - (jy : ℤ)) / (βi : ℤ) = (q : ℤ) := by
          rw [hsub_z, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hβ))]
        rw [hq_nat, hq_z]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd,
          ite_eq_right_iff.mpr fun h ↦ absurd (hdvd_iff.mpr h) hdvd, mul_zero, mul_zero,
          HahnSeries.coeff_zero]
    · have hzero_coeff :
          ((PowerSeries.X ^ jy * colFactorPS bi βi).coeff ρ) = 0 := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q ↦ (PowerSeries.X ^ jy).coeff p * (colFactorPS bi βi).coeff q)]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_range] at hp
        rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
      rw [hzero_coeff, mul_zero, mul_zero, HahnSeries.coeff_zero]
      have hmod_ne : jy ≠ ρ % βi := by
        have hmod_lt : ρ % βi ≤ ρ := Nat.mod_le ρ βi
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod_ne]
  rw [Finset.sum_congr rfl hterm_jy]
  have hmod_mem : ρ % βi ∈ Finset.range βi := Finset.mem_range.mpr (Nat.mod_lt _ hβ)
  rw [Finset.sum_eq_single (ρ % βi)]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let jy0 : ℕ := ρ % βi
    have hjy0_cast : (jy0 : ℤ) = s 1 % (βi : ℤ) := by
      dsimp only [jy0]
      rw [← hρ_cast, Int.natCast_emod]
    rw [generalTerm_def]
    simp only [cayleyNumCoeffPoly, bi, βi, Finset.sum_mul, Finset.mul_sum,
      HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun jx _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, HahnSeries.coeff_smul, smul_eq_mul,
      ← laurentMonomial_add, coeff_mul_laurentMonomial, coeff_cayleyPiInv hnc i, hjy0_cast]
    congr 2
    rw [generalColumnArg_def]
    ring
  · intro jy _ hjy
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjy]
  · intro hnot
    exact absurd hmod_mem hnot

/-- **General Double Partition Reduction Theorem**:
for $m \ge 1$, pairwise noncollinear columns $\mathbf{c}_i = (b_i, \beta_i)^T$ with $\beta_i > 0$,
and any target $\mathbf{s} = (r, \rho)^T \in \mathbb{Z} \times \mathbb{Z}_{\ge 0}$, the double
partition function decomposes into a sum of shifted scalar partition contributions:
$$W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m \bar{W}^2_i(\mathbf{s}).$$ -/
theorem doublePartition_eq_sum_generalTerm {m : ℕ} (hm : 1 ≤ m) {D : Matrix (Fin 2) (Fin m) ℕ}
    (hnc : IsPairwiseNoncollinear D) (hβ : ∀ i, 0 < D 1 i) {s : Fin 2 → ℤ} (hρ : 0 ≤ s 1) :
    (doublePartition D s : ℤ) = ∑ i : Fin m, generalTerm D s i := by
  have hs_eq : s = ![s 0, ((s 1).toNat : ℤ)] := by
    ext k
    fin_cases k
    · rfl
    · simp [Int.toNat_of_nonneg hρ]
  conv_lhs => rw [hs_eq]
  rw [← coeff_doublePartitionGF (fun i ↦ Or.inr (hβ i)) (s 0) (s 1).toNat,
    doublePartitionGF_eq_sum_cayleyTermPS hm hnc hβ, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact coeff_cayleyTermPS_eq_generalTerm hnc (hβ i) hρ

end GeneralReductionTheorem

end Papers.arxiv_2310_00538
