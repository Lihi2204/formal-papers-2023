module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shadi Shaqaqha and Nadeen Kdaisat, "Extraction Algorithm of Hom-Lie Algebras Based on Solvable
and Nilpotent Groups", arXiv:2303.14826 (arXiv:2303.14826v2),
https://arxiv.org/abs/2303.14826. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_14826.Preliminaries
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Subalgebra Examples in `ℝ[X]` (Section 4)

Formalization of the final two counterexamples in Section 4 of *Extraction Algorithm of Hom-Lie
Algebras Based on Solvable and Nilpotent Groups* (`arXiv:2303.14826v2`) by Shadi Shaqaqha and
Nadeen Kdaisat (`main.tex`, lines 456–466).

## Main declarations

- `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra`: the Hom-Lie subalgebra
  `H = {p ∈ ℝ[X] | deg p ≤ 3}` of `polyHomLie`.
- `Papers.arxiv_2303_14826.polyDegLeThree_bracket_formula`: explicit bracket formula on
  cubic polynomials in `polyHomLie` (`main.tex` line 458).
- `Papers.arxiv_2303_14826.polyDegLeThree_derived_one`,
  `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra_isSolvableOfClass_two`,
  `Papers.arxiv_2303_14826.polyDegLeThree_lowerCentralSeries`,
  `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra_not_nilpotent`: `H` is solvable of class `2`
  with `H^i = {A X^2 + B X | A, B ∈ ℝ} ≠ {0}` for all `i ≥ 1`, hence not nilpotent.
- `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra`: the Hom-Lie subalgebra
  `I = {p ∈ ℝ[X] | deg p ≤ 4}` of `polyHomLie`.
- `Papers.arxiv_2303_14826.polyDegLeFour_bracket_formula`: explicit bracket formula on
  quartic polynomials in `polyHomLie` (`main.tex` line 463).
- `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_derivedSeries`,
  `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_not_solvable`,
  `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_not_nilpotent`: `I` has stabilized derived
  series `I^(i) = {A X^4 + B X^3 + C X^2 + D X | A, B, C, D ∈ ℝ} ≠ {0}` for all `i ≥ 1`, hence
  is neither solvable nor nilpotent.
- `Papers.arxiv_2303_14826.polyHomLie_not_solvable`,
  `Papers.arxiv_2303_14826.polyHomLie_not_nilpotent`: the ambient algebra `polyHomLie` on `ℝ[X]`
  is neither solvable nor nilpotent.

## Source correspondence

- `main.tex` (Section 4, lines 456–466, `arXiv:2303.14826v2`):
  - First Example (`deg ≤ 3` subalgebra of `ℝ[X]`, lines 456–460) —
    `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra`,
    `Papers.arxiv_2303_14826.polyDegLeThree_bracket_formula`,
    `Papers.arxiv_2303_14826.polyDegLeThree_derived_one`,
    `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra_isSolvableOfClass_two`,
    `Papers.arxiv_2303_14826.polyDegLeThree_lowerCentralSeries`,
    `Papers.arxiv_2303_14826.polyDegLeThreeSubalgebra_not_nilpotent`
  - Second Example (`deg ≤ 4` subalgebra of `ℝ[X]` and `ℝ[X]`, lines 461–466) —
    `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra`,
    `Papers.arxiv_2303_14826.polyDegLeFour_bracket_formula`,
    `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_derivedSeries`,
    `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_not_solvable`,
    `Papers.arxiv_2303_14826.polyDegLeFourSubalgebra_not_nilpotent`,
    `Papers.arxiv_2303_14826.polyHomLie_not_solvable`,
    `Papers.arxiv_2303_14826.polyHomLie_not_nilpotent`

## Formalization notes

None for these examples.
-/

@[expose] public section

namespace Papers.arxiv_2303_14826

open PaperLib

section PolynomialSubalgebraExamples

open Polynomial

private lemma coeff_polyHomLie_bracket_eq_zero_of_deg_le_three {p q : ℝ[X]}
    (hp : p.degree ≤ 3) (hq : q.degree ≤ 3) {m : ℕ} (hm : 3 ≤ m) :
    (polyHomLie.bracket p q).coeff m = 0 := by
  have hp' : ∀ k : ℕ, 4 ≤ k → p.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by exact_mod_cast hk))
  have hq' : ∀ k : ℕ, 4 ≤ k → q.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hq (by exact_mod_cast hk))
  rw [polyHomLie_bracket]
  have hm0 : m ≠ 0 := by omega
  simp only [coeff_sub, coeff_C_of_ne_zero hm0, sub_zero, coeff_mul]
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · have hsum : ∀ f g : ℝ[X],
        (∀ k, 4 ≤ k → f.coeff k = 0) → (∀ k, 4 ≤ k → g.coeff k = 0) →
        ∑ ij ∈ Finset.antidiagonal 3,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 =
          18 * f.coeff 3 * g.coeff 3 := by
      intro f g hf hg
      have hterm : ∀ ij ∈ Finset.antidiagonal 3,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 =
            if ij = (1, 2) then 18 * f.coeff 3 * g.coeff 3 else 0 := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        by_cases h12 : ij = (1, 2)
        · subst h12
          simp only [↓reduceIte, coeff_derivative]
          ring
        · simp only [h12, ↓reduceIte, coeff_derivative]
          rcases lt_trichotomy ij.1 1 with _ | _ | _
          · have hij2 : 4 ≤ ij.2 + 1 := by omega
            simp [hg _ hij2]
          · exfalso; apply h12; ext <;> omega
          · have hij1 : 4 ≤ ij.1 + 1 + 1 := by omega
            simp [hf _ hij1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_antidiagonal]
    rw [hsum p q hp' hq', hsum q p hq' hp']
    ring
  · have hzero : ∀ f g : ℝ[X],
        (∀ k, 4 ≤ k → f.coeff k = 0) → (∀ k, 4 ≤ k → g.coeff k = 0) →
        ∑ ij ∈ Finset.antidiagonal m,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 = 0 := by
      intro f g hf hg
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      simp only [coeff_derivative]
      by_cases h1 : 2 ≤ ij.1
      · simp [hf (ij.1 + 1 + 1) (by omega)]
      · simp [hg (ij.2 + 1) (by omega)]
    rw [hzero p q hp' hq', hzero q p hq' hp', sub_zero]

/-- The Hom-Lie subalgebra `H = {p ∈ ℝ[X] | deg p ≤ 3}` of `polyHomLie`. -/
noncomputable def polyDegLeThreeSubalgebra : HomLieSubalgebra polyHomLie where
  toSubmodule := Polynomial.degreeLE ℝ 3
  twist_mem' {x} _ := by
    change polyHomLie.twist x ∈ Polynomial.degreeLE ℝ 3
    rw [polyHomLie_twist, Polynomial.mem_degreeLE]
    exact le_trans degree_C_le (by simp)
  bracket_mem' {p q} hp hq := by
    change p ∈ Polynomial.degreeLE ℝ 3 at hp
    change q ∈ Polynomial.degreeLE ℝ 3 at hq
    change polyHomLie.bracket p q ∈ Polynomial.degreeLE ℝ 3
    rw [Polynomial.mem_degreeLE] at hp hq ⊢
    refine (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
    have hm3 : 3 < m := by exact_mod_cast hm
    exact coeff_polyHomLie_bracket_eq_zero_of_deg_le_three hp hq (Nat.le_of_lt hm3)

/-- `polyDegLeThreeSubalgebra` is multiplicative. -/
instance instIsMultiplicativePolyDegLeThree :
    polyDegLeThreeSubalgebra.toHomLieAlgebra.IsMultiplicative :=
  HomLieSubalgebra.instIsMultiplicative _

/-- Explicit bracket formula for degree `≤ 3` polynomials in `polyHomLie`
(`main.tex` line 458):
`[a₁ x³ + b₁ x² + c₁ x + d₁, a₂ x³ + b₂ x² + c₂ x + d₂] =
(6 a₁ b₂ - 6 a₂ b₁) x² + (6 a₁ c₂ - 6 a₂ c₁) x`. -/
theorem polyDegLeThree_bracket_formula (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    polyHomLie.bracket (C a₁ * X ^ 3 + C b₁ * X ^ 2 + C c₁ * X + C d₁)
        (C a₂ * X ^ 3 + C b₂ * X ^ 2 + C c₂ * X + C d₂) =
      C (6 * a₁ * b₂ - 6 * a₂ * b₁) * X ^ 2 + C (6 * a₁ * c₂ - 6 * a₂ * c₁) * X := by
  simp [polyHomLie_bracket, map_sub, map_add, map_mul, map_ofNat]
  ring

/-- Exact description of `H^(1) = {A X^2 + B X | A, B ∈ ℝ}` inside `polyDegLeThreeSubalgebra`. -/
theorem polyDegLeThree_derived_one :
    ((HomLieAlgebra.derivedSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 1).map
        polyDegLeThreeSubalgebra.incl).toSubmodule =
      Submodule.span ℝ {X ^ 2, X} := by
  refine le_antisymm ?_ ?_
  · rw [HomLieAlgebra.derivedSeries_succ, HomLieSubalgebra.map_derived,
      HomLieSubalgebra.derived_toSubmodule, HomLieAlgebra.derivedSeries_zero,
      HomLieSubalgebra.map_toSubmodule, HomLieSubalgebra.top_toSubmodule]
    rw [HomLieAlgebra.bracketSubmodule_le_iff]
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
    change polyHomLie.bracket p.1 q.1 ∈ Submodule.span ℝ {X ^ 2, X}
    have hp : p.1.degree ≤ 3 := (Polynomial.mem_degreeLE).mp p.2
    have hq : q.1.degree ≤ 3 := (Polynomial.mem_degreeLE).mp q.2
    have hdeg3 : ∀ m, 3 ≤ m → (polyHomLie.bracket p.1 q.1).coeff m = 0 := fun _ hm ↦
      coeff_polyHomLie_bracket_eq_zero_of_deg_le_three hp hq hm
    have hev0 : (polyHomLie.bracket p.1 q.1).eval 0 = 0 := by
      rw [polyHomLie_bracket]
      simp
    have hdecomp : polyHomLie.bracket p.1 q.1 =
        (polyHomLie.bracket p.1 q.1).coeff 2 • X ^ 2 +
          (polyHomLie.bracket p.1 q.1).coeff 1 • X := by
      ext k
      simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
      rcases k with _ | _ | _ | k
      · simpa [coeff_zero_eq_eval_zero] using hev0
      · simp
      · simp
      · have h3 : 3 ≤ k + 3 := by omega
        simp [hdeg3 (k + 3) h3]
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]
    rintro p (rfl | rfl)
    · have hx3 : (X ^ 3 : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
        change (X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
        rw [Polynomial.mem_degreeLE]; exact degree_X_pow_le 3
      have hx2 : (X ^ 2 : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
        change (X ^ 2 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
        rw [Polynomial.mem_degreeLE]; exact le_trans (degree_X_pow_le 2) (by norm_num)
      have hbr : polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩ =
          ⟨(6 : ℝ) • X ^ 2, by
            change (6 : ℝ) • X ^ 2 ∈ Polynomial.degreeLE ℝ 3
            exact Submodule.smul_mem _ _ hx2⟩ := by
        apply Subtype.ext
        change polyHomLie.bracket (X ^ 3) (X ^ 2) = (6 : ℝ) • X ^ 2
        simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
      have hmem := ((HomLieAlgebra.derivedSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 1).map
        polyDegLeThreeSubalgebra.incl).smul_mem ((1 : ℝ) / 6)
        (x := (polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
          ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩ : ℝ[X])) ?_
      · simpa [hbr, smul_smul] using hmem
      · rw [HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
        exact ⟨polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩,
          HomLieAlgebra.bracket_mem_bracketSubmodule polyDegLeThreeSubalgebra.toHomLieAlgebra
            trivial trivial, rfl⟩
    · have hx3 : (X ^ 3 : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
        change (X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
        rw [Polynomial.mem_degreeLE]; exact degree_X_pow_le 3
      have hx1 : (X : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
        change (X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
        rw [Polynomial.mem_degreeLE]; exact le_trans degree_X_le (by norm_num)
      have hbr : polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩ =
          ⟨(6 : ℝ) • X, by
            change (6 : ℝ) • X ∈ Polynomial.degreeLE ℝ 3
            exact Submodule.smul_mem _ _ hx1⟩ := by
        apply Subtype.ext
        change polyHomLie.bracket (X ^ 3) X = (6 : ℝ) • X
        simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
      have hmem := ((HomLieAlgebra.derivedSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 1).map
        polyDegLeThreeSubalgebra.incl).smul_mem ((1 : ℝ) / 6)
        (x := (polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
          ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩ : ℝ[X])) ?_
      · simpa [hbr, smul_smul] using hmem
      · rw [HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
        exact ⟨polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩,
          HomLieAlgebra.bracket_mem_bracketSubmodule polyDegLeThreeSubalgebra.toHomLieAlgebra
            trivial trivial, rfl⟩

/-- `polyDegLeThreeSubalgebra` is solvable of class `2`. -/
theorem polyDegLeThreeSubalgebra_isSolvableOfClass_two :
    HomLieAlgebra.IsSolvableOfClass polyDegLeThreeSubalgebra.toHomLieAlgebra 2 := by
  rw [HomLieAlgebra.isSolvableOfClass_iff]
  refine ⟨?_, fun _ hbot ↦ ?_⟩
  · have himg : ((HomLieAlgebra.derivedSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 2).map
        polyDegLeThreeSubalgebra.incl).toSubmodule = ⊥ := by
      rw [HomLieAlgebra.derivedSeries_succ, HomLieSubalgebra.map_derived,
        HomLieSubalgebra.derived_toSubmodule, polyDegLeThree_derived_one]
      rw [eq_bot_iff, HomLieAlgebra.bracketSubmodule_le_iff]
      intro p hp q hq
      rw [Submodule.mem_span_pair] at hp hq
      obtain ⟨a₁, b₁, rfl⟩ := hp
      obtain ⟨a₂, b₂, rfl⟩ := hq
      rw [Submodule.mem_bot]
      simp [polyHomLie_bracket, smul_eq_C_mul]; ring
    ext ⟨x, hx⟩
    simp only [HomLieSubalgebra.mem_bot]
    constructor
    · intro hxmem
      have hmem : x ∈ ((HomLieAlgebra.derivedSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 2).map
          polyDegLeThreeSubalgebra.incl).toSubmodule :=
        (HomLieSubalgebra.mem_map _ _).mpr ⟨⟨x, hx⟩, hxmem, rfl⟩
      rw [himg, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · intro h0
      rw [h0]
      exact zero_mem _
  · have hmem : (X : ℝ[X]) ∈ Submodule.span ℝ {X ^ 2, X} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← polyDegLeThree_derived_one] at hmem
    obtain ⟨y, hy, hyval⟩ := (HomLieSubalgebra.mem_map _ _).mp hmem
    rw [hbot, HomLieSubalgebra.mem_bot] at hy
    rw [hy, map_zero] at hyval
    exact X_ne_zero hyval.symm

/-- Exact stabilized lower central series for `polyDegLeThreeSubalgebra`:
`H^i = {A X^2 + B X | A, B ∈ ℝ} ≠ ⊥` for all `i ≥ 1`. -/
theorem polyDegLeThree_lowerCentralSeries {i : ℕ} (hi : 1 ≤ i) :
    ((HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra i
        ).toHomLieSubalgebra.map polyDegLeThreeSubalgebra.incl).toSubmodule =
      Submodule.span ℝ {X ^ 2, X} := by
  have hx1 : (X : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
    change (X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
    rw [Polynomial.mem_degreeLE]; exact le_trans degree_X_le (by norm_num)
  have hx2 : (X ^ 2 : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
    change (X ^ 2 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
    rw [Polynomial.mem_degreeLE]; exact le_trans (degree_X_pow_le 2) (by norm_num)
  have hx3 : (X ^ 3 : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
    change (X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
    rw [Polynomial.mem_degreeLE]; exact degree_X_pow_le 3
  have hbase : ((HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 1
      ).toHomLieSubalgebra.map polyDegLeThreeSubalgebra.incl).toSubmodule =
      Submodule.span ℝ {X ^ 2, X} := by
    rw [HomLieSubalgebra.map_toSubmodule, HomLieIdeal.toHomLieSubalgebra_toSubmodule,
      HomLieAlgebra.lowerCentralSeries_succ_toSubmodule, HomLieAlgebra.lowerCentralSeries_zero,
      HomLieIdeal.top_toSubmodule]
    have hd1 := polyDegLeThree_derived_one
    rw [HomLieSubalgebra.map_toSubmodule, HomLieAlgebra.derivedSeries_succ_toSubmodule,
      HomLieAlgebra.derivedSeries_zero, HomLieSubalgebra.top_toSubmodule] at hd1
    exact hd1
  induction i, hi using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    refine le_antisymm ?_ ?_
    · have hsub1 : (HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra
          (k + 1)).toHomLieSubalgebra ≤
          (HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra 1
            ).toHomLieSubalgebra :=
        HomLieAlgebra.lowerCentralSeries_antitone polyDegLeThreeSubalgebra.toHomLieAlgebra
          (by omega)
      rw [← hbase]
      exact Submodule.map_mono hsub1
    · rw [Submodule.span_le]
      rintro q (rfl | rfl)
      · have hbr : polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
            ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩ = (6 : ℝ) • ⟨X ^ 2, hx2⟩ := by
          apply Subtype.ext
          change polyHomLie.bracket (X ^ 3) (X ^ 2) = (6 : ℝ) • X ^ 2
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        have hmem2 : (⟨X ^ 2, hx2⟩ : polyDegLeThreeSubalgebra) ∈
            HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra k := by
          have hs : (X ^ 2 : ℝ[X]) ∈ Submodule.span ℝ {X ^ 2, X} :=
            Submodule.subset_span (Set.mem_insert _ _)
          rw [← ih, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map] at hs
          obtain ⟨y, hy, hyval⟩ := hs
          rwa [show ⟨X ^ 2, hx2⟩ = y from Subtype.ext hyval.symm]
        have hm := (HomLieAlgebra.bracketSubmodule polyDegLeThreeSubalgebra.toHomLieAlgebra ⊤
            (HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra k
              ).toSubmodule).smul_mem
          ((1 : ℝ) / 6) (HomLieAlgebra.bracket_mem_bracketSubmodule
            polyDegLeThreeSubalgebra.toHomLieAlgebra
            (u := ⟨X ^ 3, hx3⟩) (v := ⟨X ^ 2, hx2⟩) trivial hmem2)
        exact (HomLieSubalgebra.mem_map _ _).mpr
          ⟨(1 / 6 : ℝ) • polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
              ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩,
            hm, by
              change ((1 / 6 : ℝ) • (polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
                ⟨X ^ 3, hx3⟩ ⟨X ^ 2, hx2⟩ : polyDegLeThreeSubalgebra) : ℝ[X]) = X ^ 2
              rw [hbr]
              simp [smul_smul]⟩
      · have hbr : polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩ =
            (6 : ℝ) • ⟨X, hx1⟩ := by
          apply Subtype.ext
          change polyHomLie.bracket (X ^ 3) X = (6 : ℝ) • X
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        have hmem1 : (⟨X, hx1⟩ : polyDegLeThreeSubalgebra) ∈
            HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra k := by
          have hs : (X : ℝ[X]) ∈ Submodule.span ℝ {X ^ 2, X} :=
            Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
          rw [← ih, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map] at hs
          obtain ⟨y, hy, hyval⟩ := hs
          rwa [show ⟨X, hx1⟩ = y from Subtype.ext hyval.symm]
        have hm := (HomLieAlgebra.bracketSubmodule polyDegLeThreeSubalgebra.toHomLieAlgebra ⊤
            (HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra k
              ).toSubmodule).smul_mem
          ((1 : ℝ) / 6) (HomLieAlgebra.bracket_mem_bracketSubmodule
            polyDegLeThreeSubalgebra.toHomLieAlgebra
            (u := ⟨X ^ 3, hx3⟩) (v := ⟨X, hx1⟩) trivial hmem1)
        exact (HomLieSubalgebra.mem_map _ _).mpr
          ⟨(1 / 6 : ℝ) • polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
              ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩,
            hm, by
              change ((1 / 6 : ℝ) • (polyDegLeThreeSubalgebra.toHomLieAlgebra.bracket
                ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩ : polyDegLeThreeSubalgebra) : ℝ[X]) = X
              rw [hbr]
              simp [smul_smul]⟩

/-- `polyDegLeThreeSubalgebra` is not nilpotent (`H^i = H^1 ≠ ⊥` for all `i ≥ 1`), showing
that solvable Hom-Lie algebras need not be nilpotent. -/
theorem polyDegLeThreeSubalgebra_not_nilpotent :
    ¬ HomLieAlgebra.IsNilpotent polyDegLeThreeSubalgebra.toHomLieAlgebra := by
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [HomLieAlgebra.lowerCentralSeries_zero, HomLieIdeal.ext_iff] at hn
    have hx1 : (X : ℝ[X]) ∈ polyDegLeThreeSubalgebra := by
      change (X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3
      rw [Polynomial.mem_degreeLE]; exact le_trans degree_X_le (by norm_num)
    have h0 := (hn ⟨X, hx1⟩).mp trivial
    rw [HomLieIdeal.mem_bot, Subtype.ext_iff] at h0
    exact X_ne_zero h0
  · have hmem : (X : ℝ[X]) ∈ Submodule.span ℝ {X ^ 2, X} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [← polyDegLeThree_lowerCentralSeries hpos, HomLieSubalgebra.mem_toSubmodule,
      HomLieSubalgebra.mem_map] at hmem
    obtain ⟨y, hy, hyval⟩ := hmem
    change (y : polyDegLeThreeSubalgebra) ∈
      HomLieAlgebra.lowerCentralSeries polyDegLeThreeSubalgebra.toHomLieAlgebra n at hy
    rw [hn, HomLieIdeal.mem_bot, Subtype.ext_iff] at hy
    rw [HomLieSubalgebra.incl_apply, hy] at hyval
    exact X_ne_zero hyval.symm

private lemma coeff_polyHomLie_bracket_eq_zero_of_deg_le_four {p q : ℝ[X]}
    (hp : p.degree ≤ 4) (hq : q.degree ≤ 4) {m : ℕ} (hm : 5 ≤ m) :
    (polyHomLie.bracket p q).coeff m = 0 := by
  have hp' : ∀ k : ℕ, 5 ≤ k → p.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hp (by exact_mod_cast hk))
  have hq' : ∀ k : ℕ, 5 ≤ k → q.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hq (by exact_mod_cast hk))
  rw [polyHomLie_bracket]
  have hm0 : m ≠ 0 := by omega
  simp only [coeff_sub, coeff_C_of_ne_zero hm0, sub_zero, coeff_mul]
  rcases Nat.eq_or_lt_of_le hm with rfl | hgt
  · have hsum : ∀ f g : ℝ[X],
        (∀ k, 5 ≤ k → f.coeff k = 0) → (∀ k, 5 ≤ k → g.coeff k = 0) →
        ∑ ij ∈ Finset.antidiagonal 5,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 =
          48 * f.coeff 4 * g.coeff 4 := by
      intro f g hf hg
      have hterm : ∀ ij ∈ Finset.antidiagonal 5,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 =
            if ij = (2, 3) then 48 * f.coeff 4 * g.coeff 4 else 0 := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        by_cases h23 : ij = (2, 3)
        · subst h23
          simp only [↓reduceIte, coeff_derivative]
          ring
        · simp only [h23, ↓reduceIte, coeff_derivative]
          rcases lt_trichotomy ij.1 2 with _ | _ | _
          · have hij2 : 5 ≤ ij.2 + 1 := by omega
            simp [hg _ hij2]
          · exfalso; apply h23; ext <;> omega
          · have hij1 : 5 ≤ ij.1 + 1 + 1 := by omega
            simp [hf _ hij1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_antidiagonal]
    rw [hsum p q hp' hq', hsum q p hq' hp']
    ring
  · have hzero : ∀ f g : ℝ[X],
        (∀ k, 5 ≤ k → f.coeff k = 0) → (∀ k, 5 ≤ k → g.coeff k = 0) →
        ∑ ij ∈ Finset.antidiagonal m,
          (derivative (derivative f)).coeff ij.1 * (derivative g).coeff ij.2 = 0 := by
      intro f g hf hg
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      simp only [coeff_derivative]
      by_cases h1 : 3 ≤ ij.1
      · simp [hf (ij.1 + 1 + 1) (by omega)]
      · simp [hg (ij.2 + 1) (by omega)]
    rw [hzero p q hp' hq', hzero q p hq' hp', sub_zero]

/-- The Hom-Lie subalgebra `I = {p ∈ ℝ[X] | deg p ≤ 4}` of `polyHomLie`. -/
noncomputable def polyDegLeFourSubalgebra : HomLieSubalgebra polyHomLie where
  toSubmodule := Polynomial.degreeLE ℝ 4
  twist_mem' {x} _ := by
    change polyHomLie.twist x ∈ Polynomial.degreeLE ℝ 4
    rw [polyHomLie_twist, Polynomial.mem_degreeLE]
    exact le_trans degree_C_le (by simp)
  bracket_mem' {p q} hp hq := by
    change p ∈ Polynomial.degreeLE ℝ 4 at hp
    change q ∈ Polynomial.degreeLE ℝ 4 at hq
    change polyHomLie.bracket p q ∈ Polynomial.degreeLE ℝ 4
    rw [Polynomial.mem_degreeLE] at hp hq ⊢
    refine (degree_le_iff_coeff_zero _ _).mpr fun m hm ↦ ?_
    have hm5 : 5 ≤ m := by
      have h4 : (4 : WithBot ℕ) < m := hm
      exact_mod_cast h4
    exact coeff_polyHomLie_bracket_eq_zero_of_deg_le_four hp hq hm5

/-- `polyDegLeFourSubalgebra` is multiplicative. -/
instance instIsMultiplicativePolyDegLeFour :
    polyDegLeFourSubalgebra.toHomLieAlgebra.IsMultiplicative :=
  HomLieSubalgebra.instIsMultiplicative _

/-- Explicit bracket formula for degree `≤ 4` polynomials in `polyHomLie`
(`main.tex` line 463):
`[a₁ x⁴ + b₁ x³ + c₁ x² + d₁ x + e₁, a₂ x⁴ + b₂ x³ + c₂ x² + d₂ x + e₂] =
(12 a₁ b₂ - 12 a₂ b₁) x⁴ + (16 a₁ c₂ - 16 a₂ c₁) x³ +
(12 a₁ d₂ - 12 a₂ d₁ + 6 b₁ c₂ - 6 b₂ c₁) x² + (6 b₁ d₂ - 6 b₂ d₁) x`. -/
theorem polyDegLeFour_bracket_formula (a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ) :
    polyHomLie.bracket (C a₁ * X ^ 4 + C b₁ * X ^ 3 + C c₁ * X ^ 2 + C d₁ * X + C e₁)
        (C a₂ * X ^ 4 + C b₂ * X ^ 3 + C c₂ * X ^ 2 + C d₂ * X + C e₂) =
      C (12 * a₁ * b₂ - 12 * a₂ * b₁) * X ^ 4 + C (16 * a₁ * c₂ - 16 * a₂ * c₁) * X ^ 3 +
        C (12 * a₁ * d₂ - 12 * a₂ * d₁ + 6 * b₁ * c₂ - 6 * b₂ * c₁) * X ^ 2 +
        C (6 * b₁ * d₂ - 6 * b₂ * d₁) * X := by
  simp [polyHomLie_bracket, map_sub, map_add, map_mul, map_ofNat]
  ring

/-- Exact stabilized derived series for `polyDegLeFourSubalgebra`:
`I^(i) = {A X^4 + B X^3 + C X^2 + D X | A, B, C, D ∈ ℝ} ≠ ⊥` for all `i ≥ 1`. -/
theorem polyDegLeFourSubalgebra_derivedSeries {i : ℕ} (hi : 1 ≤ i) :
    ((HomLieAlgebra.derivedSeries polyDegLeFourSubalgebra.toHomLieAlgebra i).map
        polyDegLeFourSubalgebra.incl).toSubmodule =
      Submodule.span ℝ {X ^ 4, X ^ 3, X ^ 2, X} := by
  have hsub1 : ((HomLieAlgebra.derivedSeries polyDegLeFourSubalgebra.toHomLieAlgebra 1).map
      polyDegLeFourSubalgebra.incl).toSubmodule ≤ Submodule.span ℝ {X ^ 4, X ^ 3, X ^ 2, X} := by
    rw [HomLieAlgebra.derivedSeries_succ, HomLieSubalgebra.map_derived,
      HomLieSubalgebra.derived_toSubmodule, HomLieAlgebra.derivedSeries_zero,
      HomLieSubalgebra.map_toSubmodule, HomLieSubalgebra.top_toSubmodule]
    rw [HomLieAlgebra.bracketSubmodule_le_iff]
    rintro _ ⟨p, _, rfl⟩ _ ⟨q, _, rfl⟩
    change polyHomLie.bracket p.1 q.1 ∈ Submodule.span ℝ {X ^ 4, X ^ 3, X ^ 2, X}
    have hp : p.1.degree ≤ 4 := (Polynomial.mem_degreeLE).mp p.2
    have hq : q.1.degree ≤ 4 := (Polynomial.mem_degreeLE).mp q.2
    have hdeg5 : ∀ m, 5 ≤ m → (polyHomLie.bracket p.1 q.1).coeff m = 0 := fun _ hm ↦
      coeff_polyHomLie_bracket_eq_zero_of_deg_le_four hp hq hm
    have hev0 : (polyHomLie.bracket p.1 q.1).eval 0 = 0 := by
      rw [polyHomLie_bracket]
      simp
    have hdecomp : polyHomLie.bracket p.1 q.1 =
        (polyHomLie.bracket p.1 q.1).coeff 4 • X ^ 4 +
          (polyHomLie.bracket p.1 q.1).coeff 3 • X ^ 3 +
          (polyHomLie.bracket p.1 q.1).coeff 2 • X ^ 2 +
          (polyHomLie.bracket p.1 q.1).coeff 1 • X := by
      ext k
      simp only [coeff_add, smul_eq_C_mul, coeff_C_mul, coeff_X_pow, coeff_X]
      rcases k with _ | _ | _ | _ | _ | k
      · simpa [coeff_zero_eq_eval_zero] using hev0
      · simp
      · simp
      · simp
      · simp
      · have h5 : 5 ≤ k + 5 := by omega
        simp [hdeg5 (k + 5) h5]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  have hsub : ((HomLieAlgebra.derivedSeries polyDegLeFourSubalgebra.toHomLieAlgebra i).map
      polyDegLeFourSubalgebra.incl).toSubmodule ≤
      Submodule.span ℝ {X ^ 4, X ^ 3, X ^ 2, X} := by
    refine le_trans ?_ hsub1
    have hanti :=
      HomLieAlgebra.derivedSeries_antitone polyDegLeFourSubalgebra.toHomLieAlgebra hi
    exact Submodule.map_mono (HomLieSubalgebra.toSubmodule_le_toSubmodule.mpr hanti)
  refine le_antisymm hsub ?_
  have hx1 : (X : ℝ[X]) ∈ polyDegLeFourSubalgebra := by
    change (X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 4
    rw [Polynomial.mem_degreeLE]; exact le_trans degree_X_le (by norm_num)
  have hx2 : (X ^ 2 : ℝ[X]) ∈ polyDegLeFourSubalgebra := by
    change (X ^ 2 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 4
    rw [Polynomial.mem_degreeLE]; exact le_trans (degree_X_pow_le 2) (by norm_num)
  have hx3 : (X ^ 3 : ℝ[X]) ∈ polyDegLeFourSubalgebra := by
    change (X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 4
    rw [Polynomial.mem_degreeLE]; exact le_trans (degree_X_pow_le 3) (by norm_num)
  have hx4 : (X ^ 4 : ℝ[X]) ∈ polyDegLeFourSubalgebra := by
    change (X ^ 4 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 4
    rw [Polynomial.mem_degreeLE]; exact degree_X_pow_le 4
  let S₁ : Submodule ℝ ↥polyDegLeFourSubalgebra :=
    Submodule.span ℝ {⟨X ^ 4, hx4⟩, ⟨X ^ 3, hx3⟩, ⟨X ^ 2, hx2⟩, ⟨X, hx1⟩}
  have hS1_sub : ∀ j : ℕ, 1 ≤ j →
      S₁ ≤ (HomLieAlgebra.derivedSeries polyDegLeFourSubalgebra.toHomLieAlgebra j).toSubmodule := by
    have hstep : ∀ T : Submodule ℝ ↥polyDegLeFourSubalgebra, S₁ ≤ T →
        S₁ ≤ HomLieAlgebra.bracketSubmodule polyDegLeFourSubalgebra.toHomLieAlgebra T T := by
      intro T hT
      have m4 : (⟨X ^ 4, hx4⟩ : polyDegLeFourSubalgebra) ∈ T :=
        hT (Submodule.subset_span (Set.mem_insert _ _))
      have m3 : (⟨X ^ 3, hx3⟩ : polyDegLeFourSubalgebra) ∈ T :=
        hT (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have m2 : (⟨X ^ 2, hx2⟩ : polyDegLeFourSubalgebra) ∈ T :=
        hT (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert _ _))))
      have m1 : (⟨X, hx1⟩ : polyDegLeFourSubalgebra) ∈ T :=
        hT (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ rfl))))
      rw [Submodule.span_le]
      rintro p (rfl | rfl | rfl | rfl)
      · have hbr : polyDegLeFourSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 4, hx4⟩ ⟨X ^ 3, hx3⟩ =
            (12 : ℝ) • ⟨X ^ 4, hx4⟩ := by
          apply Subtype.ext; change polyHomLie.bracket (X ^ 4) (X ^ 3) = (12 : ℝ) • X ^ 4
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        simpa [hbr, smul_smul] using
          (HomLieAlgebra.bracketSubmodule polyDegLeFourSubalgebra.toHomLieAlgebra T T).smul_mem
            ((1 : ℝ) / 12)
            (HomLieAlgebra.bracket_mem_bracketSubmodule
              polyDegLeFourSubalgebra.toHomLieAlgebra m4 m3)
      · have hbr : polyDegLeFourSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 4, hx4⟩ ⟨X ^ 2, hx2⟩ =
            (16 : ℝ) • ⟨X ^ 3, hx3⟩ := by
          apply Subtype.ext; change polyHomLie.bracket (X ^ 4) (X ^ 2) = (16 : ℝ) • X ^ 3
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        simpa [hbr, smul_smul] using
          (HomLieAlgebra.bracketSubmodule polyDegLeFourSubalgebra.toHomLieAlgebra T T).smul_mem
            ((1 : ℝ) / 16)
            (HomLieAlgebra.bracket_mem_bracketSubmodule
              polyDegLeFourSubalgebra.toHomLieAlgebra m4 m2)
      · have hbr : polyDegLeFourSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 4, hx4⟩ ⟨X, hx1⟩ =
            (12 : ℝ) • ⟨X ^ 2, hx2⟩ := by
          apply Subtype.ext; change polyHomLie.bracket (X ^ 4) X = (12 : ℝ) • X ^ 2
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        simpa [hbr, smul_smul] using
          (HomLieAlgebra.bracketSubmodule polyDegLeFourSubalgebra.toHomLieAlgebra T T).smul_mem
            ((1 : ℝ) / 12)
            (HomLieAlgebra.bracket_mem_bracketSubmodule
              polyDegLeFourSubalgebra.toHomLieAlgebra m4 m1)
      · have hbr : polyDegLeFourSubalgebra.toHomLieAlgebra.bracket ⟨X ^ 3, hx3⟩ ⟨X, hx1⟩ =
            (6 : ℝ) • ⟨X, hx1⟩ := by
          apply Subtype.ext; change polyHomLie.bracket (X ^ 3) X = (6 : ℝ) • X
          simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
        simpa [hbr, smul_smul] using
          (HomLieAlgebra.bracketSubmodule polyDegLeFourSubalgebra.toHomLieAlgebra T T).smul_mem
            ((1 : ℝ) / 6)
            (HomLieAlgebra.bracket_mem_bracketSubmodule
              polyDegLeFourSubalgebra.toHomLieAlgebra m3 m1)
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [HomLieAlgebra.derivedSeries_succ_toSubmodule, HomLieAlgebra.derivedSeries_zero,
        HomLieSubalgebra.top_toSubmodule]
      exact hstep ⊤ le_top
    | succ k hk ih =>
      rw [HomLieAlgebra.derivedSeries_succ_toSubmodule]
      exact hstep _ ih
  rw [Submodule.span_le]
  rintro q (rfl | rfl | rfl | rfl)
  · rw [SetLike.mem_coe, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
    exact ⟨⟨X ^ 4, hx4⟩,
      hS1_sub i hi (Submodule.subset_span (Set.mem_insert _ _)), rfl⟩
  · rw [SetLike.mem_coe, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
    exact ⟨⟨X ^ 3, hx3⟩,
      hS1_sub i hi (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))), rfl⟩
  · rw [SetLike.mem_coe, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
    exact ⟨⟨X ^ 2, hx2⟩,
      hS1_sub i hi (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))), rfl⟩
  · rw [SetLike.mem_coe, HomLieSubalgebra.mem_toSubmodule, HomLieSubalgebra.mem_map]
    exact ⟨⟨X, hx1⟩,
      hS1_sub i hi (Submodule.subset_span (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))), rfl⟩

/-- `polyDegLeFourSubalgebra` is not solvable (hence not nilpotent), since
`I^(i) = {A X^4 + B X^3 + C X^2 + D X}` stabilizes at a nonzero subalgebra for all `i ≥ 1`. -/
theorem polyDegLeFourSubalgebra_not_solvable :
    ¬ HomLieAlgebra.IsSolvable polyDegLeFourSubalgebra.toHomLieAlgebra := by
  rintro ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [HomLieAlgebra.derivedSeries_zero, HomLieSubalgebra.ext_iff] at hn
    have hx1 : (X : ℝ[X]) ∈ polyDegLeFourSubalgebra := by
      change (X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 4
      rw [Polynomial.mem_degreeLE]; exact le_trans degree_X_le (by norm_num)
    have h0 := (hn ⟨X, hx1⟩).mp trivial
    rw [HomLieSubalgebra.mem_bot, Subtype.ext_iff] at h0
    exact X_ne_zero h0
  · have hmem : (X : ℝ[X]) ∈ Submodule.span ℝ {X ^ 4, X ^ 3, X ^ 2, X} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ rfl)))
    rw [← polyDegLeFourSubalgebra_derivedSeries hpos, HomLieSubalgebra.mem_toSubmodule,
      HomLieSubalgebra.mem_map] at hmem
    obtain ⟨y, hy, hyval⟩ := hmem
    rw [hn, HomLieSubalgebra.mem_bot, Subtype.ext_iff] at hy
    rw [HomLieSubalgebra.incl_apply, hy] at hyval
    exact X_ne_zero hyval.symm

/-- `polyDegLeFourSubalgebra` is not nilpotent (by `Corollary \label{solv.nil}`). -/
theorem polyDegLeFourSubalgebra_not_nilpotent :
    ¬ HomLieAlgebra.IsNilpotent polyDegLeFourSubalgebra.toHomLieAlgebra :=
  fun h ↦ polyDegLeFourSubalgebra_not_solvable h.isSolvable

/-- `polyHomLie` is not solvable (since it contains the non-solvable subalgebra
`polyDegLeFourSubalgebra`, by Theorem `\label{subsolv}(i)`). -/
theorem polyHomLie_not_solvable : ¬ HomLieAlgebra.IsSolvable polyHomLie :=
  fun h ↦ polyDegLeFourSubalgebra_not_solvable (h.subalgebra polyDegLeFourSubalgebra)

/-- `polyHomLie` is not nilpotent (since it contains the non-nilpotent subalgebra
`polyDegLeFourSubalgebra`, by Theorem `\label{subnilp}(i)`). -/
theorem polyHomLie_not_nilpotent : ¬ HomLieAlgebra.IsNilpotent polyHomLie :=
  fun h ↦ polyDegLeFourSubalgebra_not_nilpotent (h.subalgebra polyDegLeFourSubalgebra)

end PolynomialSubalgebraExamples

end Papers.arxiv_2303_14826
