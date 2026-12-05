module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2308_14580.UniformMoments

/-!
# Expected number of zeros of random affine polynomials (`arXiv:2308.14580`, Section 2)

Formalization of Section 2 of *Distribution of the number of zeros of
polynomials over a finite field* (`arXiv:2308.14580`):
1. Point-evaluation additive group homomorphisms `restrictDegreeEvalHom` and
   `restrictTotalDegreeEvalHom`, their surjectivity via constant polynomials, and the resulting
   point-vanishing probability `1 / Nat.card R` under `ProbabilityTheory.uniformOn`.
2. Exact cardinality of the incidence variety `{p : (Fin n → R) × V // eval p.1 p.2.1 = 0}` for
   both bounded partial-degree and bounded total-degree polynomial spaces over a finite
   commutative ring `R` and finite field `F`, and the direct bridge equating expected zero count
   to `|\mathrm{Inc}| / |V|`.
3. The expected number of affine zeros (`(Nat.card R : ℝ) ^ ((n : ℤ) - 1)` for all `n : ℕ`, and
   `(Nat.card R : ℝ) ^ (n - 1)` when `1 ≤ n`) for both `MvPolynomial.restrictDegree` and
   `MvPolynomial.restrictTotalDegree`, degree-limit (`d → ∞`) corollaries, the univariate `n = 1`
   specialization `E = 1`, and a joint intended-domain non-vacuity witness on `GaloisField 2 2`
   and `ZMod 3`.

## Main declarations

- `Papers.arxiv_2308_14580.restrictDegreeEvalHom`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalHom_def`,
  `Papers.arxiv_2308_14580.restrictDegreeEvalHom_apply`,
  `Papers.arxiv_2308_14580.surjective_restrictDegreeEvalHom`
- `Papers.arxiv_2308_14580.restrictTotalDegreeEvalHom`,
  `Papers.arxiv_2308_14580.restrictTotalDegreeEvalHom_def`,
  `Papers.arxiv_2308_14580.restrictTotalDegreeEvalHom_apply`,
  `Papers.arxiv_2308_14580.surjective_restrictTotalDegreeEvalHom`
- `Papers.arxiv_2308_14580.uniformOn_univ_restrictDegree_eval_eq_zero`,
  `Papers.arxiv_2308_14580.uniformOn_univ_restrictTotalDegree_eval_eq_zero`
- `Papers.arxiv_2308_14580.card_incidence_restrictDegree`,
  `Papers.arxiv_2308_14580.card_incidence_restrictDegree_field`,
  `Papers.arxiv_2308_14580.card_incidence_restrictTotalDegree`,
  `Papers.arxiv_2308_14580.card_incidence_restrictTotalDegree_field`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_eq_card_incidence_div_restrictDegree`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_eq_card_incidence_div_restrictTotalDegree`
- `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_of_pos`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_field`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_field_of_pos`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_fin_zero`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictDegree_fin_one`
- `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree_of_pos`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree_field`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree_field_of_pos`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree_fin_zero`,
  `Papers.arxiv_2308_14580.expectation_evalZeroCount_restrictTotalDegree_fin_one`
- `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictDegree`,
  `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictDegree_of_pos`,
  `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictDegree_fin_one`,
  `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictTotalDegree`,
  `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictTotalDegree_of_pos`,
  `Papers.arxiv_2308_14580.tendsto_expectation_evalZeroCount_restrictTotalDegree_fin_one`
- `Papers.arxiv_2308_14580.expectation_evalZeroCount_witness_galoisField`

## Source correspondence

`Probability_distribution.tex` (Section 2, lines 195–263):
- `\label{def:multidegree}`, `\label{def:zero}` (lines 201–211): sample spaces
  `MvPolynomial.restrictDegree (Fin n) R d` and `MvPolynomial.restrictTotalDegree (Fin n) R d`,
  point evaluation homomorphisms, and zero counts `evalZeroCount`.
- `\label{thm:affinemean}` (lines 215–248): `card_incidence_restrictDegree`,
  `expectation_evalZeroCount_eq_card_incidence_div_restrictDegree`,
  `uniformOn_univ_restrictDegree_eval_eq_zero`, and `expectation_evalZeroCount_restrictDegree`
  (with finite-field specialization).
- `\label{rmk:totaldegreeaverage}` (lines 250–255): `card_incidence_restrictTotalDegree`,
  `expectation_evalZeroCount_eq_card_incidence_div_restrictTotalDegree`,
  `uniformOn_univ_restrictTotalDegree_eval_eq_zero`, and
  `expectation_evalZeroCount_restrictTotalDegree` for all `d : ℕ`.
- `\label{cor:affinemean}` (lines 259–261):
  `tendsto_expectation_evalZeroCount_restrictDegree`,
  `tendsto_expectation_evalZeroCount_restrictTotalDegree`, and the `n = 1` specializations
  `expectation_evalZeroCount_restrictDegree_fin_one` and
  `tendsto_expectation_evalZeroCount_restrictDegree_fin_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped FiniteFieldPolyZeros

/-! ### 1. Evaluation homomorphisms and surjectivity -/

/-- Point evaluation at `x : Fin n → R` restricted to `MvPolynomial.restrictDegree (Fin n) R d`
as an additive group homomorphism. -/
def restrictDegreeEvalHom (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (x : Fin n → R) :
    restrictDegree (Fin n) R d →+ R where
  toFun f := eval x f.1
  map_zero' := by simp
  map_add' f g := by simp

/-- Underlying evaluation function of `restrictDegreeEvalHom`. -/
theorem restrictDegreeEvalHom_def {n d : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (restrictDegreeEvalHom n R d x : restrictDegree (Fin n) R d → R) = fun f ↦ eval x f.1 :=
  (rfl)

@[simp]
theorem restrictDegreeEvalHom_apply {n d : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (f : restrictDegree (Fin n) R d) :
    restrictDegreeEvalHom n R d x f = eval x f.1 :=
  (rfl)

/-- Point evaluation at any `x : Fin n → R` is surjective on
`MvPolynomial.restrictDegree (Fin n) R d`. -/
theorem surjective_restrictDegreeEvalHom (n : ℕ) (R : Type*) [CommRing R] (d : ℕ)
    (x : Fin n → R) : Function.Surjective (restrictDegreeEvalHom n R d x) := by
  intro r
  have hmem : C r ∈ restrictDegree (Fin n) R d := by
    rw [mem_restrictDegree]
    intro s hs i
    have hs0 : s = 0 := by
      rw [C_apply] at hs
      exact Finset.mem_singleton.mp (support_monomial_subset hs)
    simp [hs0]
  exact ⟨⟨C r, hmem⟩, by rw [restrictDegreeEvalHom_apply, eval_C]⟩

/-- Point evaluation at `x : Fin n → R` restricted to
`MvPolynomial.restrictTotalDegree (Fin n) R d` as an additive group homomorphism. -/
def restrictTotalDegreeEvalHom (n : ℕ) (R : Type*) [CommRing R] (d : ℕ) (x : Fin n → R) :
    restrictTotalDegree (Fin n) R d →+ R where
  toFun f := eval x f.1
  map_zero' := by simp
  map_add' f g := by simp

/-- Underlying evaluation function of `restrictTotalDegreeEvalHom`. -/
theorem restrictTotalDegreeEvalHom_def {n d : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    (restrictTotalDegreeEvalHom n R d x : restrictTotalDegree (Fin n) R d → R) =
      fun f ↦ eval x f.1 :=
  (rfl)

@[simp]
theorem restrictTotalDegreeEvalHom_apply {n d : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (f : restrictTotalDegree (Fin n) R d) :
    restrictTotalDegreeEvalHom n R d x f = eval x f.1 :=
  (rfl)

/-- Point evaluation at any `x : Fin n → R` is surjective on
`MvPolynomial.restrictTotalDegree (Fin n) R d`. -/
theorem surjective_restrictTotalDegreeEvalHom (n : ℕ) (R : Type*) [CommRing R] (d : ℕ)
    (x : Fin n → R) : Function.Surjective (restrictTotalDegreeEvalHom n R d x) := by
  intro r
  have hmem : C r ∈ restrictTotalDegree (Fin n) R d := by
    rw [mem_restrictTotalDegree]
    exact (totalDegree_C r).le.trans (Nat.zero_le d)
  exact ⟨⟨C r, hmem⟩, by simp⟩

/-! ### 2. Point-vanishing probabilities -/

/-- Under the uniform measure on `MvPolynomial.restrictDegree (Fin n) R d` over a finite
commutative ring `R`, a random polynomial vanishes at a fixed point `x : Fin n → R` with
probability `1 / Nat.card R`. -/
theorem uniformOn_univ_restrictDegree_eval_eq_zero {n d : ℕ} {R : Type*} [CommRing R] [Finite R]
    (x : Fin n → R) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) R d))).real
        {f | eval x f.1 = 0} =
      1 / (Nat.card R : ℝ) := by
  have hpre :
      {f : restrictDegree (Fin n) R d | eval x f.1 = 0} =
        restrictDegreeEvalHom n R d x ⁻¹' {0} := by
    ext f
    simp
  rw [hpre, uniformOn_univ_preimage_singleton_of_surjective
    (surjective_restrictDegreeEvalHom n R d x) 0, one_div]

/-- Under the uniform measure on `MvPolynomial.restrictTotalDegree (Fin n) R d` over a finite
commutative ring `R`, a random polynomial vanishes at a fixed point `x : Fin n → R` with
probability `1 / Nat.card R`. -/
theorem uniformOn_univ_restrictTotalDegree_eval_eq_zero {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] (x : Fin n → R) :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) R d))).real
        {f | eval x f.1 = 0} =
      1 / (Nat.card R : ℝ) := by
  have hpre :
      {f : restrictTotalDegree (Fin n) R d | eval x f.1 = 0} =
        restrictTotalDegreeEvalHom n R d x ⁻¹' {0} := by
    ext f
    simp
  rw [hpre, uniformOn_univ_preimage_singleton_of_surjective
    (surjective_restrictTotalDegreeEvalHom n R d x) 0, one_div]

/-! ### 3. Incidence variety cardinalities and incidence-expectation bridge -/

private theorem card_incidence_of_surjective_hom {n D : ℕ} {R V : Type*}
    [CommRing R] [Finite R] [AddCommGroup V] [Finite V]
    (ev : (Fin n → R) → (V →+ R)) (hev : ∀ x, Function.Surjective (ev x))
    (hD : 1 ≤ D) (hcardV : Nat.card V = Nat.card R ^ D) :
    Nat.card {p : (Fin n → R) × V // ev p.1 p.2 = 0} = Nat.card R ^ (D + n - 1) := by
  classical
  cases nonempty_fintype R
  cases nonempty_fintype V
  have hker (x : Fin n → R) : Nat.card (ev x).ker = Nat.card R ^ (D - 1) := by
    have hmul : Nat.card (ev x).ker * Nat.card (ev x).range = Nat.card V :=
      AddSubgroup.card_ker_mul_card_range (ev x)
    have hrange : Nat.card (ev x).range = Nat.card R :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun y ↦ hev x y)
    have hpow : Nat.card R ^ D = Nat.card R ^ (D - 1) * Nat.card R := by
      rw [← pow_succ, Nat.sub_add_cancel hD]
    rw [hrange, hcardV, hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  let e : {p : (Fin n → R) × V // ev p.1 p.2 = 0} ≃ (x : Fin n → R) × (ev x).ker :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, hker, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, smul_eq_mul, ← pow_add]
  congr 1
  omega

/-- Exact cardinality of the incidence variety for bounded partial-degree polynomials over a finite
commutative ring `R`. -/
theorem card_incidence_restrictDegree {n d : ℕ} {R : Type*} [CommRing R] [Finite R] :
    Nat.card {p : (Fin n → R) × restrictDegree (Fin n) R d // eval p.1 p.2.1 = 0} =
      Nat.card R ^ ((d + 1) ^ n + n - 1) := by
  simp_rw [← restrictDegreeEvalHom_apply (n := n) (R := R) (d := d)]
  exact card_incidence_of_surjective_hom (restrictDegreeEvalHom n R d)
    (surjective_restrictDegreeEvalHom n R d)
    (Nat.one_le_pow n (d + 1) (Nat.succ_pos d))
    (by simpa [Nat.card_fin] using card_restrictDegree (Fin n) R d)

/-- Exact cardinality of the incidence variety for bounded partial-degree polynomials over a finite
field `F`. -/
theorem card_incidence_restrictDegree_field {n d : ℕ} {F : Type*} [Field F] [Fintype F] :
    Nat.card {p : (Fin n → F) × restrictDegree (Fin n) F d // eval p.1 p.2.1 = 0} =
      Fintype.card F ^ ((d + 1) ^ n + n - 1) := by
  rw [card_incidence_restrictDegree, Nat.card_eq_fintype_card]

/-- Exact cardinality of the incidence variety for bounded total-degree polynomials over a finite
commutative ring `R`. -/
theorem card_incidence_restrictTotalDegree {n d : ℕ} {R : Type*} [CommRing R] [Finite R] :
    Nat.card {p : (Fin n → R) × restrictTotalDegree (Fin n) R d // eval p.1 p.2.1 = 0} =
      Nat.card R ^ ((d + n).choose n + n - 1) := by
  simp_rw [← restrictTotalDegreeEvalHom_apply (n := n) (R := R) (d := d)]
  exact card_incidence_of_surjective_hom (restrictTotalDegreeEvalHom n R d)
    (surjective_restrictTotalDegreeEvalHom n R d)
    (Nat.choose_pos (Nat.le_add_left n d))
    (by simpa [Nat.card_fin] using card_restrictTotalDegree (Fin n) R d)

/-- Exact cardinality of the incidence variety for bounded total-degree polynomials over a finite
field `F`. -/
theorem card_incidence_restrictTotalDegree_field {n d : ℕ} {F : Type*} [Field F] [Fintype F] :
    Nat.card {p : (Fin n → F) × restrictTotalDegree (Fin n) F d // eval p.1 p.2.1 = 0} =
      Fintype.card F ^ ((d + n).choose n + n - 1) := by
  rw [card_incidence_restrictTotalDegree, Nat.card_eq_fintype_card]

private theorem expectation_evalZeroCount_eq_card_incidence_div {n : ℕ} {R : Type*}
    [CommRing R] [Finite R] (S : Submodule R (MvPolynomial (Fin n) R)) [Finite S] :
    (uniformOn (Set.univ : Set S))[fun f ↦ (evalZeroCount f.1 : ℝ)] =
      (Nat.card {p : (Fin n → R) × S // eval p.1 p.2.1 = 0} : ℝ) / Nat.card S := by
  classical
  cases nonempty_fintype R
  cases nonempty_fintype S
  let e : {p : (Fin n → R) × S // eval p.1 p.2.1 = 0} ≃
      (f : S) × {x : Fin n → R // eval x f.1 = 0} :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card {p : (Fin n → R) × S // eval p.1 p.2.1 = 0} =
      ∑ f : S, evalZeroCount f.1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [evalZeroCount_def, Nat.card_eq_fintype_card]
  rw [expectation_natCast_uniformOn_univ (fun f : S ↦ evalZeroCount f.1), hcard, Nat.cast_sum,
    Nat.card_eq_fintype_card]

/-- Under `uniformOn Set.univ` on `MvPolynomial.restrictDegree (Fin n) R d`, the expected zero
count equals the cardinality of the incidence variety divided by the sample-space cardinality. -/
theorem expectation_evalZeroCount_eq_card_incidence_div_restrictDegree {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card {p : (Fin n → R) × restrictDegree (Fin n) R d // eval p.1 p.2.1 = 0} : ℝ) /
        Nat.card (restrictDegree (Fin n) R d) :=
  expectation_evalZeroCount_eq_card_incidence_div (restrictDegree (Fin n) R d)

/-- Under `uniformOn Set.univ` on `MvPolynomial.restrictTotalDegree (Fin n) R d`, the expected
zero count equals the cardinality of the incidence variety divided by the sample-space cardinality.
-/
theorem expectation_evalZeroCount_eq_card_incidence_div_restrictTotalDegree {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card {p : (Fin n → R) × restrictTotalDegree (Fin n) R d // eval p.1 p.2.1 = 0} : ℝ) /
        Nat.card (restrictTotalDegree (Fin n) R d) :=
  expectation_evalZeroCount_eq_card_incidence_div (restrictTotalDegree (Fin n) R d)

/-! ### 4. Expected number of affine zeros and degree limits -/

/-- Expected number of affine zeros in `R ^ n` of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) R d` over a finite commutative ring `R`. Uses an integer
exponent `(n : ℤ) - 1` so the `n = 0` case accurately gives `1 / Nat.card R`. -/
theorem expectation_evalZeroCount_restrictDegree {n d : ℕ} {R : Type*} [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card R : ℝ) ^ ((n : ℤ) - 1) := by
  rw [expectation_evalZeroCount_eq_card_incidence_div_restrictDegree,
    card_incidence_restrictDegree, card_restrictDegree, Nat.card_fin]
  have hR : (Nat.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hD : 1 ≤ (d + 1) ^ n := Nat.one_le_pow n (d + 1) (Nat.succ_pos d)
  rw [Nat.cast_pow, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hR]
  congr 1
  omega

/-- For `1 ≤ n` variables, the expected number of affine zeros of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) R d` over a finite commutative ring `R` is
`(Nat.card R : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_restrictDegree_of_pos {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card R : ℝ) ^ (n - 1) := by
  rw [expectation_evalZeroCount_restrictDegree, ← zpow_natCast, Int.ofNat_sub hn, Nat.cast_one]

/-- Expected number of affine zeros in `F ^ n` of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) F d` over a finite field `F`. -/
theorem expectation_evalZeroCount_restrictDegree_field {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - 1) := by
  rw [expectation_evalZeroCount_restrictDegree, Nat.card_eq_fintype_card]

/-- For `1 ≤ n` variables over a finite field `F`, the expected number of affine zeros of a
uniform random polynomial in `MvPolynomial.restrictDegree (Fin n) F d` is
`(Fintype.card F : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_restrictDegree_field_of_pos {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ (n - 1) := by
  rw [expectation_evalZeroCount_restrictDegree_of_pos hn, Nat.card_eq_fintype_card]

/-- Expected number of affine zeros in `R ^ n` of a uniform random polynomial in
`MvPolynomial.restrictTotalDegree (Fin n) R d` over a finite commutative ring `R`. -/
theorem expectation_evalZeroCount_restrictTotalDegree {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card R : ℝ) ^ ((n : ℤ) - 1) := by
  rw [expectation_evalZeroCount_eq_card_incidence_div_restrictTotalDegree,
    card_incidence_restrictTotalDegree, card_restrictTotalDegree, Nat.card_fin]
  have hR : (Nat.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hD : 1 ≤ (d + n).choose n := Nat.choose_pos (Nat.le_add_left n d)
  rw [Nat.cast_pow, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hR]
  congr 1
  omega

/-- For `1 ≤ n` variables, the expected number of affine zeros of a uniform random polynomial in
`MvPolynomial.restrictTotalDegree (Fin n) R d` over a finite commutative ring `R` is
`(Nat.card R : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_restrictTotalDegree_of_pos {n d : ℕ} {R : Type*}
    [CommRing R] [Finite R] (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Nat.card R : ℝ) ^ (n - 1) := by
  rw [expectation_evalZeroCount_restrictTotalDegree, ← zpow_natCast, Int.ofNat_sub hn, Nat.cast_one]

/-- Expected number of affine zeros in `F ^ n` of a uniform random polynomial in
`MvPolynomial.restrictTotalDegree (Fin n) F d` over a finite field `F`. -/
theorem expectation_evalZeroCount_restrictTotalDegree_field {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ ((n : ℤ) - 1) := by
  rw [expectation_evalZeroCount_restrictTotalDegree, Nat.card_eq_fintype_card]

/-- For `1 ≤ n` variables over a finite field `F`, the expected number of affine zeros of a
uniform random polynomial in `MvPolynomial.restrictTotalDegree (Fin n) F d` is
`(Fintype.card F : ℝ) ^ (n - 1)`. -/
theorem expectation_evalZeroCount_restrictTotalDegree_field_of_pos {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) F d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      (Fintype.card F : ℝ) ^ (n - 1) := by
  rw [expectation_evalZeroCount_restrictTotalDegree_of_pos hn, Nat.card_eq_fintype_card]

/-- Boundary case `n = 0`: a uniform random constant polynomial in `Fin 0` variables over `R`
vanishes at the unique point of `Fin 0 → R` with probability `1 / Nat.card R`. -/
theorem expectation_evalZeroCount_restrictDegree_fin_zero {d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 0) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      1 / (Nat.card R : ℝ) := by
  rw [expectation_evalZeroCount_restrictDegree, Nat.cast_zero, zero_sub, zpow_neg_one, one_div]

/-- Boundary case `n = 0`: a uniform random constant polynomial in `Fin 0` variables over `R`
in `MvPolynomial.restrictTotalDegree (Fin 0) R d` vanishes on `Fin 0 → R` with probability
`1 / Nat.card R`. -/
theorem expectation_evalZeroCount_restrictTotalDegree_fin_zero {d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin 0) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] =
      1 / (Nat.card R : ℝ) := by
  rw [expectation_evalZeroCount_restrictTotalDegree, Nat.cast_zero, zero_sub, zpow_neg_one,
    one_div]

/-- Univariate (`n = 1`) specialization: the expected number of zeros of a uniform random
polynomial in `MvPolynomial.restrictDegree (Fin 1) R d` over a finite commutative ring `R` is
`1`. -/
theorem expectation_evalZeroCount_restrictDegree_fin_one {d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 1) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (1 : ℝ) := by
  rw [expectation_evalZeroCount_restrictDegree, Nat.cast_one, sub_self, zpow_zero]

/-- Univariate (`n = 1`) specialization: the expected number of zeros of a uniform random
polynomial in `MvPolynomial.restrictTotalDegree (Fin 1) R d` over a finite commutative ring `R`
is `1`. -/
theorem expectation_evalZeroCount_restrictTotalDegree_fin_one {d : ℕ} {R : Type*}
    [CommRing R] [Finite R] :
    (uniformOn (Set.univ : Set (restrictTotalDegree (Fin 1) R d)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (1 : ℝ) := by
  rw [expectation_evalZeroCount_restrictTotalDegree, Nat.cast_one, sub_self, zpow_zero]

/-- As `d → ∞`, the expected number of affine zeros of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin n) F d` converges to `(Fintype.card F : ℝ) ^ ((n : ℤ) - 1)`. -/
theorem tendsto_expectation_evalZeroCount_restrictDegree {n : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds ((Fintype.card F : ℝ) ^ ((n : ℤ) - 1))) := by
  simp_rw [expectation_evalZeroCount_restrictDegree_field]
  exact tendsto_const_nhds

/-- For `1 ≤ n` variables, as `d → ∞`, the expected number of affine zeros of a uniform random
polynomial in `MvPolynomial.restrictDegree (Fin n) F d` converges to
`(Fintype.card F : ℝ) ^ (n - 1)`. -/
theorem tendsto_expectation_evalZeroCount_restrictDegree_of_pos {n : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictDegree (Fin n) F d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds ((Fintype.card F : ℝ) ^ (n - 1))) := by
  simp_rw [expectation_evalZeroCount_restrictDegree_field_of_pos hn]
  exact tendsto_const_nhds

/-- As `d → ∞`, the expected number of zeros of a uniform random polynomial in
`MvPolynomial.restrictDegree (Fin 1) R d` converges to `1`. -/
theorem tendsto_expectation_evalZeroCount_restrictDegree_fin_one {R : Type*}
    [CommRing R] [Finite R] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictDegree (Fin 1) R d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds (1 : ℝ)) := by
  simp_rw [expectation_evalZeroCount_restrictDegree_fin_one]
  exact tendsto_const_nhds

/-- As `d → ∞`, the expected number of affine zeros of a uniform random polynomial in
`MvPolynomial.restrictTotalDegree (Fin n) F d` converges to
`(Fintype.card F : ℝ) ^ ((n : ℤ) - 1)`. -/
theorem tendsto_expectation_evalZeroCount_restrictTotalDegree {n : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) F d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds ((Fintype.card F : ℝ) ^ ((n : ℤ) - 1))) := by
  simp_rw [expectation_evalZeroCount_restrictTotalDegree_field]
  exact tendsto_const_nhds

/-- For `1 ≤ n` variables, as `d → ∞`, the expected number of affine zeros of a uniform random
polynomial in `MvPolynomial.restrictTotalDegree (Fin n) F d` converges to
`(Fintype.card F : ℝ) ^ (n - 1)`. -/
theorem tendsto_expectation_evalZeroCount_restrictTotalDegree_of_pos {n : ℕ} {F : Type*}
    [Field F] [Fintype F] (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictTotalDegree (Fin n) F d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds ((Fintype.card F : ℝ) ^ (n - 1))) := by
  simp_rw [expectation_evalZeroCount_restrictTotalDegree_field_of_pos hn]
  exact tendsto_const_nhds

/-- As `d → ∞`, the expected number of zeros of a uniform random polynomial in
`MvPolynomial.restrictTotalDegree (Fin 1) R d` converges to `1`. -/
theorem tendsto_expectation_evalZeroCount_restrictTotalDegree_fin_one {R : Type*}
    [CommRing R] [Finite R] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn (Set.univ : Set (restrictTotalDegree (Fin 1) R d)))[fun f ↦
          (evalZeroCount f.1 : ℝ)])
      Filter.atTop (nhds (1 : ℝ)) := by
  simp_rw [expectation_evalZeroCount_restrictTotalDegree_fin_one]
  exact tendsto_const_nhds

/-! ### 5. Intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness for `n = 2` variables and partial degree `d = 2`
over the non-prime finite field `GaloisField 2 2` (of order `4`) and the prime field `ZMod 3` (of
order `3`), showing the expected zero counts are `4` and `3`, respectively. -/
theorem expectation_evalZeroCount_witness_galoisField :
    (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (GaloisField 2 2) 2)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (4 : ℝ) ∧
      (uniformOn (Set.univ : Set (restrictDegree (Fin 2) (ZMod 3) 2)))[fun f ↦
        (evalZeroCount f.1 : ℝ)] = (3 : ℝ) := by
  constructor
  · have hcard : Nat.card (GaloisField 2 2) = 4 := by
      rw [GaloisField.card 2 2 (by decide)]
      norm_num
    rw [expectation_evalZeroCount_restrictDegree_of_pos (n := 2) (by decide), hcard]
    norm_num
  · have hcard : Nat.card (ZMod 3) = 3 := by
      rw [Nat.card_zmod]
    rw [expectation_evalZeroCount_restrictDegree_of_pos (n := 2) (by decide), hcard]
    norm_num

end Papers.arxiv_2308_14580
