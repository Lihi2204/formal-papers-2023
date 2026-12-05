module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12613.HalmosCharpoly

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Generic Position, Irreducible Factorization, and Odd-Dimension Obstruction

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the generic-position
characterization (`Corollaries 3.9–3.10`) and joint non-vacuity witnesses for Section 3.2 of
Kate Howell and Rongwei Yang, *The Characteristic Polynomial of Projections*
(`main.tex`, lines 327–340).

## Main declarations

* `jointCharpoly_two_projections_exists_irreducible_factorization` (`Corollary 3.9(a)`):
  irreducible factorization of `jointCharpoly ![P, Q]` into linear and quadratic factors.
* `inGenericPosition_iff_no_degree_one_dvd_jointCharpoly` (`Corollary 3.9(b)`): characterization of
  generic position (`InGenericPosition P Q`) by absence of degree-$1$ factors.
* `not_inGenericPosition_of_odd_card` (`Corollary 3.10`): no two orthogonal projection matrices in
  odd dimension are in generic position.
* `halmosGenericFinTwo_witness`, `halmosMixedFinSix_witness`: concrete $2 \times 2$ and
  $6 \times 6$ non-vacuity witnesses.

## Source correspondence

* `Corollary 3.9` (`lines 329–335`):
  `jointCharpoly_two_projections_exists_irreducible_factorization`,
  `inGenericPosition_iff_no_degree_one_dvd_jointCharpoly`.
* `Corollary 3.10` (`lines 337–339`): `not_inGenericPosition_of_odd_card`.

## Formalization notes

None (uses the corrected formula `jointCharpoly_two_projections_eq` from `Theorem 3.8`).
-/

public section

namespace Papers.arxiv_2306_12613

open Matrix

private lemma totalDegree_eq_zero_of_isUnit {σ K : Type*} [Field K]
    {p : MvPolynomial σ K} (hu : IsUnit p) : p.totalDegree = 0 :=
  Nat.eq_zero_of_le_zero (by
    simpa using MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu.dvd (one_ne_zero))

private lemma prime_dvd_finset_prod {R α : Type*} [CommRing R] {p : R} (hp : Prime p)
    (s : Finset α) (f : α → R) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, his, hpi⟩ := ih hps; exact ⟨i, Finset.mem_insert_of_mem his, hpi⟩

private lemma irreducible_of_totalDegree_eq_one {σ K : Type*} [Field K]
    {p : MvPolynomial σ K} (hp : p.totalDegree = 1) : Irreducible p := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  refine ⟨fun hu ↦ by have := totalDegree_eq_zero_of_isUnit hu; omega, fun {a b} hab ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [hp0] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hp0] at hab
  have hdeg : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hp]
  have hunit_of_deg0 {q : MvPolynomial σ K} (hq0 : q ≠ 0)
      (hqdeg : q.totalDegree = 0) : IsUnit q := by
    have hc : q = MvPolynomial.C (q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqdeg
    rw [hc]; exact IsUnit.map MvPolynomial.C (Ne.isUnit fun h0 ↦ hq0 (by rw [hc, h0, map_zero]))
  rcases eq_or_ne a.totalDegree 0 with ha | ha
  · exact Or.inl (hunit_of_deg0 ha0 ha)
  · exact Or.inr (hunit_of_deg0 hb0 (by omega))

private lemma totalDegree_linear_none_add {K : Type*} [Field K] (a₁ a₂ : K) :
    (MvPolynomial.X none + MvPolynomial.C a₁ * MvPolynomial.X (some 0) +
      MvPolynomial.C a₂ * MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K).totalDegree =
      1 := by
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X none).le
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  · refine le_trans (by simp) (MvPolynomial.le_totalDegree (s := Finsupp.single none 1) ?_)
    rw [MvPolynomial.mem_support_iff]
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]

private lemma halmosQuadratic_totalDegree {K : Type*} [Field K] (x : K) :
    (halmosQuadratic x).totalDegree = 2 := by
  have h0 : (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  have h1 : (MvPolynomial.X (some 0) : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  have h2 : (MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K).totalDegree ≤ 1 := by simp
  refine le_antisymm ?_ ?_
  · rw [halmosQuadratic_def]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add h0 ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)))
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (add_le_add ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add h1 h2))
          (MvPolynomial.totalDegree_C x).le)
  · refine le_trans (by simp) (MvPolynomial.le_totalDegree (s := Finsupp.single none 2) ?_)
    rw [MvPolynomial.mem_support_iff, halmosQuadratic_def]
    have h2_eq : Finsupp.single (none : Option (Fin 2)) 2 =
        Finsupp.single none 1 + Finsupp.single none 1 := by
      ext y; simp [Finsupp.single_apply]; split_ifs <;> rfl
    have h1 : ((MvPolynomial.X none : MvPolynomial (Option (Fin 2)) K) ^ 2).coeff
        (Finsupp.single none 2) = 1 := by
      rw [sq, h2_eq, MvPolynomial.coeff_X_mul]; simp [MvPolynomial.coeff_X]
    have h2 : (MvPolynomial.X none *
        (MvPolynomial.X (some 0) + MvPolynomial.X (some 1) : MvPolynomial (Option (Fin 2)) K)).coeff
          (Finsupp.single none 2) = 0 := by
      rw [h2_eq, MvPolynomial.coeff_X_mul]
      have h01 : (Finsupp.single (none : Option (Fin 2)) 1) ≠ Finsupp.single (some 0) 1 :=
        fun h ↦ by have := DFunLike.congr_fun h none; simp at this
      have h02 : (Finsupp.single (none : Option (Fin 2)) 1) ≠ Finsupp.single (some 1) 1 :=
        fun h ↦ by have := DFunLike.congr_fun h none; simp at this
      simp [MvPolynomial.coeff_X, h01.symm, h02.symm]
    have h3 : (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) * MvPolynomial.C x :
        MvPolynomial (Option (Fin 2)) K).coeff (Finsupp.single none 2) = 0 := by
      rw [mul_comm _ (MvPolynomial.C x), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_mul,
        Finset.sum_eq_zero, mul_zero]
      intro y hy
      rw [Finset.mem_antidiagonal] at hy
      by_cases hy1 : y.1 = Finsupp.single (some 0) 1
      · exfalso
        have hsum0 := DFunLike.congr_fun hy (some 0)
        simp [hy1] at hsum0
      · simp [MvPolynomial.coeff_X, Ne.symm hy1]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [h1, h2, h3]; norm_num

private lemma totalDegree_eq_of_irreducible_dvd {σ K : Type*} [Field K]
    {p q : MvPolynomial σ K} (hp : Irreducible p) (hq : Irreducible q) (hdvd : p ∣ q) :
    p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := hdvd
  rcases hq.isUnit_or_isUnit rfl with hpu | huu
  · exact absurd hpu hp.not_isUnit
  · rw [MvPolynomial.totalDegree_mul_of_isDomain hp.ne_zero huu.ne_zero,
      totalDegree_eq_zero_of_isUnit huu, add_zero]

/-! ### 1. Generic position and irreducible factorization (`Corollaries 3.9–3.10`) -/

section GenericPositionAndIrreducibility

/-- **Corollary 3.9(a)**: For any two orthogonal projection matrices `P, Q : Matrix m m ℂ`,
`jointCharpoly ![P, Q]` factors into `k₁ + k₂ + k₃ + k₄` irreducible degree-1 polynomials and
`r = dim M₀` irreducible degree-2 polynomials `halmosQuadratic (μ i : ℂ)` with `μ i ∈ (0, 1)`. -/
theorem jointCharpoly_two_projections_exists_irreducible_factorization {m : Type*} [Fintype m]
    [DecidableEq m] {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ∃ (mu : Fin (halmosDimGeneric P Q) → ℝ),
      (∀ i, mu i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Irreducible (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) ℂ) ∧
      Irreducible (MvPolynomial.X none + MvPolynomial.X (some 0) :
        MvPolynomial (Option (Fin 2)) ℂ) ∧
      Irreducible (MvPolynomial.X none + MvPolynomial.X (some 1) :
        MvPolynomial (Option (Fin 2)) ℂ) ∧
      Irreducible (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1) :
        MvPolynomial (Option (Fin 2)) ℂ) ∧
      (∀ i, Irreducible (halmosQuadratic (mu i : ℂ))) ∧
      jointCharpoly ![P, Q] =
        (MvPolynomial.X none) ^ halmosDim00 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ halmosDim10 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ halmosDim01 P Q *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            halmosDim11 P Q *
          ∏ i : Fin (halmosDimGeneric P Q), halmosQuadratic (mu i : ℂ) := by
  obtain ⟨mu, hmu, hcp⟩ := jointCharpoly_two_projections_eq hP hQ
  refine ⟨mu, hmu,
    irreducible_of_totalDegree_eq_one (by simp),
    irreducible_of_totalDegree_eq_one (by simpa using totalDegree_linear_none_add (1 : ℂ) 0),
    irreducible_of_totalDegree_eq_one (by simpa using totalDegree_linear_none_add (0 : ℂ) 1),
    irreducible_of_totalDegree_eq_one (by simpa using totalDegree_linear_none_add (1 : ℂ) 1),
    fun i ↦ irreducible_halmosQuadratic (by exact_mod_cast (hmu i).1.ne')
      (by exact_mod_cast (hmu i).2.ne),
    hcp⟩

/-- **Corollary 3.9(b)**: For two orthogonal projection matrices `P, Q : Matrix m m ℂ`,
`jointCharpoly ![P, Q]` has no degree-1 polynomial factor if and only if `P` and `Q` are in
generic position (`InGenericPosition P Q`). -/
theorem inGenericPosition_iff_no_degree_one_dvd_jointCharpoly {m : Type*} [Fintype m]
    [DecidableEq m] {P Q : Matrix m m ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    InGenericPosition P Q ↔
      ∀ f : MvPolynomial (Option (Fin 2)) ℂ, f.totalDegree = 1 → ¬ (f ∣ jointCharpoly ![P, Q]) := by
  obtain ⟨mu, hmu, hL₁, hL₂, hL₃, hL₄, hQirr, hcp⟩ :=
    jointCharpoly_two_projections_exists_irreducible_factorization hP hQ
  refine ⟨fun hgen f hf1 hdvd ↦ ?_, fun hnodvd ↦ ?_⟩
  · obtain ⟨hk4, hk2, hk3, hk1⟩ := (inGenericPosition_iff_finrank_eq_zero P Q).mp hgen
    rw [hcp, halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def,
      hk1, hk2, hk3, hk4, pow_zero, pow_zero, pow_zero, pow_zero,
      one_mul, one_mul, one_mul, one_mul] at hdvd
    have hfirr : Irreducible f := irreducible_of_totalDegree_eq_one hf1
    obtain ⟨i, _, hi⟩ :=
      prime_dvd_finset_prod
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hfirr) _ _ hdvd
    have hdeg := totalDegree_eq_of_irreducible_dvd hfirr (hQirr i) hi
    rw [hf1, halmosQuadratic_totalDegree] at hdeg; omega
  · rw [inGenericPosition_iff_finrank_eq_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hk4
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hk4
      have hdvd : (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ∣
          jointCharpoly ![P, Q] := by
        refine ⟨(MvPolynomial.X none) ^ Module.finrank ℂ (subspaceV00 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ Module.finrank ℂ (subspaceV10 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ Module.finrank ℂ (subspaceV01 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^ s *
          ∏ i, halmosQuadratic (mu i : ℂ), ?_⟩
        rw [hcp, halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def, hs, pow_succ']
        ring
      exact hnodvd _ (by simpa using totalDegree_linear_none_add (1 : ℂ) 1) hdvd
    · by_contra hk2
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hk2
      have hdvd : (MvPolynomial.X none + MvPolynomial.X (some 0)) ∣ jointCharpoly ![P, Q] := by
        refine ⟨(MvPolynomial.X none) ^ Module.finrank ℂ (subspaceV00 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ s *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ Module.finrank ℂ (subspaceV01 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            Module.finrank ℂ (subspaceV11 P Q) *
          ∏ i, halmosQuadratic (mu i : ℂ), ?_⟩
        rw [hcp, halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def, hs, pow_succ']
        ring
      exact hnodvd _ (by simpa using totalDegree_linear_none_add (1 : ℂ) 0) hdvd
    · by_contra hk3
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hk3
      have hdvd : (MvPolynomial.X none + MvPolynomial.X (some 1)) ∣ jointCharpoly ![P, Q] := by
        refine ⟨(MvPolynomial.X none) ^ Module.finrank ℂ (subspaceV00 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ Module.finrank ℂ (subspaceV10 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ s *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            Module.finrank ℂ (subspaceV11 P Q) *
          ∏ i, halmosQuadratic (mu i : ℂ), ?_⟩
        rw [hcp, halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def, hs, pow_succ']
        ring
      exact hnodvd _ (by simpa using totalDegree_linear_none_add (0 : ℂ) 1) hdvd
    · by_contra hk1
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hk1
      have hdvd : (MvPolynomial.X none : MvPolynomial (Option (Fin 2)) ℂ) ∣
          jointCharpoly ![P, Q] := by
        refine ⟨(MvPolynomial.X none) ^ s *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) ^ Module.finrank ℂ (subspaceV10 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) ^ Module.finrank ℂ (subspaceV01 P Q) *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) ^
            Module.finrank ℂ (subspaceV11 P Q) *
          ∏ i, halmosQuadratic (mu i : ℂ), ?_⟩
        rw [hcp, halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def, hs, pow_succ']
        ring
      exact hnodvd _ (by simp [MvPolynomial.totalDegree_X]) hdvd

/-- **Corollary 3.10**: No two orthogonal projection matrices in $M_k(\mathbb{C})$ are in
generic position when $k = \mathrm{Fintype.card}\,m$ is odd. -/
theorem not_inGenericPosition_of_odd_card {m : Type*} [Fintype m] [DecidableEq m]
    (hodd : Odd (Fintype.card m)) (P Q : Matrix m m ℂ)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    ¬ InGenericPosition P Q := by
  intro hgen
  have heven := card_eq_two_mul_finrank_subspaceM0_of_inGenericPosition hP hQ hgen
  obtain ⟨t, ht⟩ := hodd; omega

end GenericPositionAndIrreducibility

/-! ### 2. Intended-domain joint non-vacuity witnesses -/

section Witnesses

/-- Concrete $2 \times 2$ pair of orthogonal projections in generic position ($k_i = 0, r = 1,
H = [1/2]$). -/
@[expose] noncomputable def halmosGenericFinTwoP : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

theorem halmosGenericFinTwoP_def :
    halmosGenericFinTwoP = Matrix.of ![![1, 0], ![0, 0]] := rfl

/-- Second $2 \times 2$ orthogonal projection in generic position with `halmosGenericFinTwoP`. -/
@[expose] noncomputable def halmosGenericFinTwoQ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (1 / 2 : ℂ)]]

theorem halmosGenericFinTwoQ_def :
    halmosGenericFinTwoQ =
      Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (1 / 2 : ℂ)]] := rfl

/-- **Joint non-vacuity witness 1 ($2 \times 2$ generic position)**. -/
theorem halmosGenericFinTwo_witness :
    let P := halmosGenericFinTwoP
    let Q := halmosGenericFinTwoQ
    IsStarProjection P ∧
      IsStarProjection Q ∧
      InGenericPosition P Q ∧
      Module.finrank ℂ (subspaceM0 P Q) = 1 ∧
      Module.finrank ℂ (subspaceM1 P Q) = 1 ∧
      jointCharpoly ![P, Q] = halmosQuadratic (1 / 2 : ℂ) ∧
      Irreducible (jointCharpoly ![P, Q]) ∧
      (∀ f : MvPolynomial (Option (Fin 2)) ℂ,
        f.totalDegree = 1 → ¬ (f ∣ jointCharpoly ![P, Q])) := by
  intro P Q
  have hP : IsStarProjection P := by
    rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
    · ext a b : 1; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> norm_num [P, halmosGenericFinTwoP_def]
    · ext a b : 1; fin_cases a <;> fin_cases b <;> simp [P, halmosGenericFinTwoP_def]
  have hQ : IsStarProjection Q := by
    rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
    · ext a b : 1; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> norm_num [Q, halmosGenericFinTwoQ_def]
    · ext a b : 1; fin_cases a <;> fin_cases b <;>
        simp [Q, halmosGenericFinTwoQ_def, Matrix.star_apply]
  have hcp : jointCharpoly ![P, Q] = halmosQuadratic (1 / 2 : ℂ) := by
    rw [jointCharpoly_def, det_fin_two, halmosQuadratic_def]
    simp only [linearPencil_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      P, Q, halmosGenericFinTwoP_def, halmosGenericFinTwoQ_def, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    have hC2 : (MvPolynomial.C (1 / 2 : ℂ) : MvPolynomial (Option (Fin 2)) ℂ) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℂ →+* MvPolynomial (Option (Fin 2)) ℂ) 2, ← map_mul]
      norm_num
    norm_num; linear_combination MvPolynomial.X none * MvPolynomial.X (some 1) * hC2
  have hirr : Irreducible (jointCharpoly ![P, Q]) := by
    rw [hcp]; exact irreducible_halmosQuadratic (by norm_num) (by norm_num)
  have hnodvd : ∀ f : MvPolynomial (Option (Fin 2)) ℂ, f.totalDegree = 1 →
      ¬ (f ∣ jointCharpoly ![P, Q]) := by
    intro f hf1 hdvd
    have hdeg := totalDegree_eq_of_irreducible_dvd (irreducible_of_totalDegree_eq_one hf1) hirr hdvd
    rw [hf1, hcp, halmosQuadratic_totalDegree] at hdeg; omega
  have hgen : InGenericPosition P Q :=
    (inGenericPosition_iff_no_degree_one_dvd_jointCharpoly hP hQ).mpr hnodvd
  have hM0 : Module.finrank ℂ (subspaceM0 P Q) = 1 := by
    have h2 := card_eq_two_mul_finrank_subspaceM0_of_inGenericPosition hP hQ hgen
    simp only [Fintype.card_fin] at h2; omega
  have hM1 : Module.finrank ℂ (subspaceM1 P Q) = 1 := by
    rw [← finrank_subspaceM0_eq_finrank_subspaceM1 hP hQ, hM0]
  exact ⟨hP, hQ, hgen, hM0, hM1, hcp, hirr, hnodvd⟩

/-- Concrete $6 \times 6$ mixed pair of orthogonal projections realizing
$k_1 = k_2 = k_3 = k_4 = r = 1$ with $H = [1/5]$. -/
@[expose] noncomputable def halmosMixedFinSixP : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0],
              ![0, 1, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 1, 0, 0],
              ![0, 0, 0, 0, 1, 0],
              ![0, 0, 0, 0, 0, 0]]

theorem halmosMixedFinSixP_def :
    halmosMixedFinSixP =
      Matrix.of ![![0, 0, 0, 0, 0, 0],
                  ![0, 1, 0, 0, 0, 0],
                  ![0, 0, 0, 0, 0, 0],
                  ![0, 0, 0, 1, 0, 0],
                  ![0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, 0, 0, 0]] := rfl

/-- Second $6 \times 6$ orthogonal projection forming the mixed decomposition with
`halmosMixedFinSixP`. -/
@[expose] noncomputable def halmosMixedFinSixQ : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of ![![0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0],
              ![0, 0, 1, 0, 0, 0],
              ![0, 0, 0, 1, 0, 0],
              ![0, 0, 0, 0, (1 / 5 : ℂ), (2 / 5 : ℂ)],
              ![0, 0, 0, 0, (2 / 5 : ℂ), (4 / 5 : ℂ)]]

theorem halmosMixedFinSixQ_def :
    halmosMixedFinSixQ =
      Matrix.of ![![0, 0, 0, 0, 0, 0],
                  ![0, 0, 0, 0, 0, 0],
                  ![0, 0, 1, 0, 0, 0],
                  ![0, 0, 0, 1, 0, 0],
                  ![0, 0, 0, 0, (1 / 5 : ℂ), (2 / 5 : ℂ)],
                  ![0, 0, 0, 0, (2 / 5 : ℂ), (4 / 5 : ℂ)]] := rfl

/-- **Joint non-vacuity witness 2 ($6 \times 6$ mixed decomposition)**. -/
theorem halmosMixedFinSix_witness :
    let P := halmosMixedFinSixP
    let Q := halmosMixedFinSixQ
    IsStarProjection P ∧
      IsStarProjection Q ∧
      ¬ InGenericPosition P Q ∧
      Module.finrank ℂ (subspaceV00 P Q) = 1 ∧
      Module.finrank ℂ (subspaceV10 P Q) = 1 ∧
      Module.finrank ℂ (subspaceV01 P Q) = 1 ∧
      Module.finrank ℂ (subspaceV11 P Q) = 1 ∧
      Module.finrank ℂ (subspaceM0 P Q) = 1 ∧
      Module.finrank ℂ (subspaceM1 P Q) = 1 ∧
      jointCharpoly ![P, Q] =
        (MvPolynomial.X none) *
          (MvPolynomial.X none + MvPolynomial.X (some 0)) *
          (MvPolynomial.X none + MvPolynomial.X (some 1)) *
          (MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) *
          halmosQuadratic (4 / 5 : ℂ) := by
  intro P Q
  have hP : IsStarProjection P := by
    rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
    · ext a b : 1; rw [Matrix.mul_apply, Fin.sum_univ_six]
      fin_cases a <;> fin_cases b <;> norm_num [P, halmosMixedFinSixP_def]
    · ext a b : 1; fin_cases a <;> fin_cases b <;> simp [P, halmosMixedFinSixP_def]
  have hQ : IsStarProjection Q := by
    rw [isStarProjection_iff']; refine ⟨?_, ?_⟩
    · ext a b : 1; rw [Matrix.mul_apply, Fin.sum_univ_six]
      fin_cases a <;> fin_cases b <;> norm_num [Q, halmosMixedFinSixQ_def]
    · ext a b : 1; fin_cases a <;> fin_cases b <;>
        simp [Q, halmosMixedFinSixQ_def, Matrix.star_apply]
  have h_pos_dim {U : Submodule ℂ (EuclideanSpace ℂ (Fin 6))} (v : EuclideanSpace ℂ (Fin 6))
      (hv : v ∈ U) (hv0 : v ≠ 0) : 1 ≤ Module.finrank ℂ U := by
    by_contra h0; push Not at h0
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h0)
    exact hv0 (by simpa [hbot] using hv)
  have hv00_mem : EuclideanSpace.single (0 : Fin 6) 1 ∈ subspaceV00 P Q := by
    rw [mem_subspaceV00_iff hP hQ]; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def]
  have hv10_mem : EuclideanSpace.single (1 : Fin 6) 1 ∈ subspaceV10 P Q := by
    rw [mem_subspaceV10_iff hP hQ]; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def]
  have hv01_mem : EuclideanSpace.single (2 : Fin 6) 1 ∈ subspaceV01 P Q := by
    rw [mem_subspaceV01_iff hP hQ]; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def]
  have hv11_mem : EuclideanSpace.single (3 : Fin 6) 1 ∈ subspaceV11 P Q := by
    rw [mem_subspaceV11_iff hP hQ]; refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def]
  have hm0_mem : EuclideanSpace.single (4 : Fin 6) 1 ∈ subspaceM0 P Q := by
    rw [subspaceM0_def, Submodule.mem_inf, mem_projRange_iff hP, Submodule.mem_orthogonal]
    refine ⟨by ext i; fin_cases i <;> simp [P, halmosMixedFinSixP_def], fun u hu ↦ ?_⟩
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁_4 : u₁.ofLp 4 = 0 := by
      obtain ⟨hPu₁, hQu₁⟩ := (mem_subspaceV11_iff hP hQ u₁).mp hu₁
      have h5 : ∑ j : Fin 6, P 5 j * u₁.ofLp j = u₁.ofLp 5 := congrArg (fun v ↦ v.ofLp 5) hPu₁
      have h4 : ∑ j : Fin 6, Q 4 j * u₁.ofLp j = u₁.ofLp 4 := congrArg (fun v ↦ v.ofLp 4) hQu₁
      rw [Fin.sum_univ_six] at h5 h4
      norm_num [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def] at h5 h4
      linear_combination -(5 / 4 : ℂ) * h4 - (1 / 2 : ℂ) * h5
    have hu₂_4 : u₂.ofLp 4 = 0 := by
      obtain ⟨hPu₂, hQu₂⟩ := (mem_subspaceV10_iff hP hQ u₂).mp hu₂
      have h5 : ∑ j : Fin 6, P 5 j * u₂.ofLp j = u₂.ofLp 5 := congrArg (fun v ↦ v.ofLp 5) hPu₂
      have h4 : ∑ j : Fin 6, Q 4 j * u₂.ofLp j = 0 := congrArg (fun v ↦ v.ofLp 4) hQu₂
      rw [Fin.sum_univ_six] at h5 h4
      norm_num [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def] at h5 h4
      linear_combination (5 : ℂ) * h4 + (2 : ℂ) * h5
    rw [PiLp.inner_apply, Fin.sum_univ_six]
    simp [EuclideanSpace.single, hu₁_4, hu₂_4]
  have hm1_mem : EuclideanSpace.single (5 : Fin 6) 1 ∈ subspaceM1 P Q := by
    rw [subspaceM1_def, Submodule.mem_inf, mem_orthogonal_projRange_iff hP,
      Submodule.mem_orthogonal]
    refine ⟨by ext i; fin_cases i <;> simp [P, halmosMixedFinSixP_def], fun u hu ↦ ?_⟩
    rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have hu₁_5 : u₁.ofLp 5 = 0 := by
      obtain ⟨hPu₁, hQu₁⟩ := (mem_subspaceV01_iff hP hQ u₁).mp hu₁
      have h4 : ∑ j : Fin 6, P 4 j * u₁.ofLp j = 0 := congrArg (fun v ↦ v.ofLp 4) hPu₁
      have h5 : ∑ j : Fin 6, Q 5 j * u₁.ofLp j = u₁.ofLp 5 := congrArg (fun v ↦ v.ofLp 5) hQu₁
      rw [Fin.sum_univ_six] at h4 h5
      norm_num [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def] at h4 h5
      linear_combination -(5 : ℂ) * h5 + (2 : ℂ) * h4
    have hu₂_5 : u₂.ofLp 5 = 0 := by
      obtain ⟨hPu₂, hQu₂⟩ := (mem_subspaceV00_iff hP hQ u₂).mp hu₂
      have h4 : ∑ j : Fin 6, P 4 j * u₂.ofLp j = 0 := congrArg (fun v ↦ v.ofLp 4) hPu₂
      have h5 : ∑ j : Fin 6, Q 5 j * u₂.ofLp j = 0 := congrArg (fun v ↦ v.ofLp 5) hQu₂
      rw [Fin.sum_univ_six] at h4 h5
      norm_num [P, Q, halmosMixedFinSixP_def, halmosMixedFinSixQ_def] at h4 h5
      linear_combination (5 / 4 : ℂ) * h5 - (1 / 2 : ℂ) * h4
    rw [PiLp.inner_apply, Fin.sum_univ_six]
    simp [EuclideanSpace.single, hu₁_5, hu₂_5]
  have hk1_ge := h_pos_dim _ hv00_mem (by simp)
  have hk2_ge := h_pos_dim _ hv10_mem (by simp)
  have hk3_ge := h_pos_dim _ hv01_mem (by simp)
  have hk4_ge := h_pos_dim _ hv11_mem (by simp)
  have hm0_ge := h_pos_dim _ hm0_mem (by simp)
  have hm1_ge := h_pos_dim _ hm1_mem (by simp)
  have hsum := halmos_finrank_sum_eq_card P Q
  simp only [Fintype.card_fin] at hsum
  have hk1 : Module.finrank ℂ (subspaceV00 P Q) = 1 := by omega
  have hk2 : Module.finrank ℂ (subspaceV10 P Q) = 1 := by omega
  have hk3 : Module.finrank ℂ (subspaceV01 P Q) = 1 := by omega
  have hk4 : Module.finrank ℂ (subspaceV11 P Q) = 1 := by omega
  have hm0 : Module.finrank ℂ (subspaceM0 P Q) = 1 := by omega
  have hm1 : Module.finrank ℂ (subspaceM1 P Q) = 1 := by omega
  have hnotgen : ¬ InGenericPosition P Q := fun hgen ↦ by
    obtain ⟨h4, _⟩ := (inGenericPosition_iff_finrank_eq_zero P Q).mp hgen; omega
  obtain ⟨mu, _, hcp⟩ := jointCharpoly_two_projections_eq hP hQ
  refine ⟨hP, hQ, hnotgen, hk1, hk2, hk3, hk4, hm0, hm1, ?_⟩
  have hdet : ((1 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
      linearPencilHomog ![P, Q] ![1, 1]).det = (228 / 5 : ℂ) := by
    have heq_det : ((1 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) +
        linearPencilHomog ![P, Q] ![1, 1]).det =
        (Matrix.of ![![(1 : ℂ), 0, 0, 0, 0, 0],
                     ![0, 2, 0, 0, 0, 0],
                     ![0, 0, 2, 0, 0, 0],
                     ![0, 0, 0, 3, 0, 0],
                     ![0, 0, 0, 0, (11 / 5 : ℂ), (2 / 5 : ℂ)],
                     ![0, 0, 0, 0, (2 / 5 : ℂ), (9 / 5 : ℂ)]]).det := by
      congr 1; ext a b : 1; fin_cases a <;> fin_cases b <;>
        simp [linearPencilHomog_apply, Fin.sum_univ_two, P, Q,
          halmosMixedFinSixP_def, halmosMixedFinSixQ_def] <;> norm_num
    rw [heq_det]
    have hre : (Matrix.of ![![(1 : ℂ), 0, 0, 0, 0, 0],
                             ![0, 2, 0, 0, 0, 0],
                             ![0, 0, 2, 0, 0, 0],
                             ![0, 0, 0, 3, 0, 0],
                             ![0, 0, 0, 0, (11 / 5 : ℂ), (2 / 5 : ℂ)],
                             ![0, 0, 0, 0, (2 / 5 : ℂ), (9 / 5 : ℂ)]]).det =
        (fromBlocks
          (Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 3]])
          0 0
          (Matrix.of ![![(11 / 5 : ℂ), (2 / 5 : ℂ)], ![(2 / 5 : ℂ), (9 / 5 : ℂ)]])).det := by
      let e42 : Fin 6 ≃ Fin 4 ⊕ Fin 2 := (finSumFinEquiv (m := 4) (n := 2)).symm
      rw [← Matrix.det_reindex_self e42]; congr 1
      ext (a | a) (b | b) : 1 <;> fin_cases a <;> fin_cases b <;> simp [e42, finSumFinEquiv]
    rw [hre, det_fromBlocks_zero₂₁, det_fin_two]
    have h4 : (Matrix.of ![![(1 : ℂ), 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 3]]).det =
        (fromBlocks (Matrix.of ![![(1 : ℂ), 0], ![0, 2]]) 0 0
          (Matrix.of ![![(2 : ℂ), 0], ![0, 3]])).det := by
      let e22 : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
      rw [← Matrix.det_reindex_self e22]; congr 1
      ext (a | a) (b | b) : 1 <;> fin_cases a <;> fin_cases b <;> simp [e22, finSumFinEquiv]
    rw [h4, det_fromBlocks_zero₂₁, det_fin_two, det_fin_two]; norm_num
  rw [halmosDim00_def, halmosDim10_def, halmosDim01_def, halmosDim11_def] at hcp
  generalize hr_def : halmosDimGeneric P Q = r at mu hcp
  have hr1 : r = 1 := by rw [← hr_def, halmosDimGeneric_def, hm0]
  subst hr1
  have hev := congrArg (MvPolynomial.eval (Option.elim' (1 : ℂ) ![1, 1])) hcp
  rw [eval_jointCharpoly, hdet] at hev
  simp only [hk1, hk2, hk3, hk4, pow_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, halmosQuadratic_def, MvPolynomial.eval_mul, MvPolynomial.eval_add,
    MvPolynomial.eval_pow, MvPolynomial.eval_X, Option.elim'_none, Option.elim'_some,
    Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_C] at hev hcp ⊢
  have hcast : ((4 / 5 : ℝ) : ℂ) = (4 : ℂ) / 5 := by push_cast; rfl
  have hmu0 : mu 0 = 4 / 5 :=
    Complex.ofReal_injective (by rw [hcast]; linear_combination -(1 / 12 : ℂ) * hev)
  rw [hcp, hmu0]
  norm_num

end Witnesses

end Papers.arxiv_2306_12613
