module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Akshar S. Nair, Gregory
   K. Sankaran, Ali K. Uncu, "Lazard-style CAD and Equational Constraints", arXiv:2302.05813,
   https://arxiv.org/abs/2302.05813, DOI: https://doi.org/10.1145/3597066.3597090. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05813.Defs
public import Mathlib.Data.Sym.Sym2

import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Complexity Analysis: Table 1 `(M, 2d²)`-Property Bounds (Section 6)

This module formalizes Section 6 (Table 1, `tbl:complexity_summary`, `main.tex:931-975`) of
Davenport–Nair–Sankaran–Uncu (`arXiv:2302.05813`) unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Given a finite set `A ⊆ R[x₁, ..., xₙ₊₁]` of nonzero polynomials of positive degree in `xₙ₊₁` over
an integral domain `R` having the `(m, d)`-property (`HasMDProperty A m d`, Definition 19), we
establish the exact McCallum–Lazard–Brown–McCallum degree bounds on coefficients, discriminants,
and resultants, and prove all **9 entries of Table 1** (`tbl:complexity_summary`):

| Theory         | Original         | Single EC         | Multiple EC       |
|----------------|------------------|-------------------|-------------------|
| McCallum       | `⌊(m + 1)² / 2⌋` | `⌊(5m + 4) / 4⌋`  | `⌊11m / 4⌋`       |
| Lazard         | `⌊(m + 1)² / 2⌋` | `⌊(5m + 3) / 4⌋`  | `⌊(9m - 1) / 4⌋`  |
| Brown–McCallum | `m(m + 1) / 2`   | `⌊(5m + 2) / 4⌋`  | `⌊(9m - 2) / 4⌋`  |

In every case the projected set has the `(M, 2d²)`-property (for Single EC and Multiple EC, with
`m ≥ 1` and the equational constraint basis `E` forming a single `(1, d)`-bucket of the
`(m, d)`-partition).

## Main definitions

* `sym2Resultant`: canonical single-representative resultant for an unordered pair `{f, g}`
  (agreeing up to `±1` with `(toPolyLast f).resultant (toPolyLast g)`).
* `origLazardSet`, `origMcCallumSet`, `singleECLazardSet`, `singleECMcCallumSet`,
  `multiECLazardSet`, `multiECMcCallumSet`: the Table 1 projection polynomial sets.

## Main results

* `degreeOf_coeff_toPolyLast_le`, `degreeOf_resultant_le`,
  `degreeOf_leadingCoeff_add_degreeOf_discr_le`: fundamental `x_j`-degree bounds.
* `complexity_orig_brownMcCallum`, `complexity_orig_lazard`, `complexity_orig_mcCallum`:
  Original column of Table 1.
* `complexity_singleEC_brownMcCallum`, `complexity_singleEC_lazard`,
  `complexity_singleEC_mcCallum`: Single EC column of Table 1.
* `complexity_multiEC_brownMcCallum`, `complexity_multiEC_lazard`,
  `complexity_multiEC_mcCallum`: Multiple EC column of Table 1.
-/

public section

open Polynomial

namespace Papers.arxiv_2302_05813

section DegreeBounds

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Over an integral domain, `degreeOf i (p * q) = degreeOf i p + degreeOf i q` for nonzero
multivariate polynomials `p, q`. -/
theorem degreeOf_mul_eq [IsDomain R] {k : ℕ} {p q : MvPolynomial (Fin k) R} (hp : p ≠ 0)
    (hq : q ≠ 0) (i : Fin k) : (p * q).degreeOf i = p.degreeOf i + q.degreeOf i := by
  let e : Fin k ≃ Option {j : Fin k // j ≠ i} :=
    { toFun := fun j ↦ if h : j = i then none else some ⟨j, h⟩
      invFun := fun o ↦ o.elim i Subtype.val
      left_inv := fun j ↦ by by_cases h : j = i <;> simp [h]
      right_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.2] }
  have hdeg (f : MvPolynomial (Fin k) R) :
      f.degreeOf i = (MvPolynomial.optionEquivLeft R _ (MvPolynomial.rename e f)).natDegree := by
    rw [MvPolynomial.natDegree_optionEquivLeft]
    have hi : e i = none := by simp [e]
    rw [← hi, MvPolynomial.degreeOf_rename_of_injective e.injective]
  have hne (f : MvPolynomial (Fin k) R) (hf : f ≠ 0) :
      MvPolynomial.optionEquivLeft R _ (MvPolynomial.rename e f) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.optionEquivLeft R _).injective).mpr
      ((map_ne_zero_iff _ (MvPolynomial.rename_injective _ e.injective)).mpr hf)
  rw [hdeg (p * q), hdeg p, hdeg q, map_mul, map_mul,
    Polynomial.natDegree_mul (hne p hp) (hne q hq)]

/-- Over an integral domain, `degreeOf i (∏ f ∈ s, f) = ∑ f ∈ s, degreeOf i f` whenever every
element of `s` is nonzero. -/
theorem degreeOf_finset_prod_eq [IsDomain R] {k : ℕ} {s : Finset (MvPolynomial (Fin k) R)}
    (hne : ∀ f ∈ s, f ≠ 0) (i : Fin k) :
    (∏ f ∈ s, f).degreeOf i = ∑ f ∈ s, f.degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs0 : ∀ f ∈ s, f ≠ 0 := fun f hf ↦ hne f (Finset.mem_insert_of_mem hf)
    have hprod0 : ∏ f ∈ s, f ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha, degreeOf_mul_eq ha0 hprod0 i, ih hs0]

/-- Upper bound `degreeOf i (∏ f ∈ s, g f) ≤ ∑ f ∈ s, degreeOf i (g f)` in any commutative
ring. -/
theorem degreeOf_finset_prod_le {ι : Type*} {k : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin k) R) (i : Fin k) :
    (∏ x ∈ s, g x).degreeOf i ≤ ∑ x ∈ s, (g x).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.degreeOf_mul_le i (g a) _).trans (Nat.add_le_add_left ih _)

/-- Upper bound `degreeOf i (∑ x ∈ s, g x) ≤ s.sup (fun x ↦ (g x).degreeOf i)`. -/
theorem degreeOf_finset_sum_le {ι : Type*} {k : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin k) R) (i : Fin k) :
    (∑ x ∈ s, g x).degreeOf i ≤ s.sup fun x ↦ (g x).degreeOf i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.degreeOf_add_le i (g a) _).trans (max_le_max_left _ ih)

/-- Multiplying by an integer scalar cannot increase `degreeOf`. -/
theorem degreeOf_zsmul_le {k : ℕ} (z : ℤ) (p : MvPolynomial (Fin k) R) (i : Fin k) :
    (z • p).degreeOf i ≤ p.degreeOf i := by
  have h : z • p = MvPolynomial.C (z : R) * p := by simp
  rw [h]
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])

/-- Multiplying by a natural scalar cannot increase `degreeOf`. -/
theorem degreeOf_nsmul_le {k : ℕ} (m : ℕ) (p : MvPolynomial (Fin k) R) (i : Fin k) :
    (m • p).degreeOf i ≤ p.degreeOf i := by
  have h : m • p = MvPolynomial.C (m : R) * p := by simp
  rw [h]
  exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])

/-- Every `xₙ₊₁`-coefficient of `toPolyLast f` has `x_j`-degree at most `f.degreeOf j.castSucc`. -/
theorem degreeOf_coeff_toPolyLast_le (f : MvPolynomial (Fin (n + 1)) R) (k : ℕ) (j : Fin n) :
    ((toPolyLast f).coeff k).degreeOf j ≤ f.degreeOf j.castSucc := by
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  have hnz : ((toPolyLast f).coeff k).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcoeff : ((toPolyLast f).coeff k).coeff m = f.coeff (Finsupp.snoc m k) := by
    rw [toPolyLast_eq, MvPolynomial.optionEquivLeft_coeff_coeff]
    have hmap : m.optionElim k = Finsupp.mapDomain finSuccEquivLast (Finsupp.snoc m k) := by
      ext x
      cases x with
      | none =>
        rw [Finsupp.optionElim_apply_none, ← finSuccEquivLast_last,
          Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective, Finsupp.snoc_last]
      | some r =>
        rw [Finsupp.optionElim_apply_some, ← finSuccEquivLast_castSucc,
          Finsupp.mapDomain_apply_of_injective finSuccEquivLast.injective, Finsupp.snoc_castSucc]
    rw [hmap, MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective]
  rw [hcoeff] at hnz
  have hmem : Finsupp.snoc m k ∈ f.support := MvPolynomial.mem_support_iff.mpr hnz
  have hle := MvPolynomial.le_degreeOf_of_mem_support j.castSucc hmem
  simpa only [Finsupp.snoc_castSucc] using hle

/-- The degree in `xₙ₊₁` equals `(toPolyLast f).natDegree`. -/
theorem natDegree_toPolyLast_eq_degreeOf_last (f : MvPolynomial (Fin (n + 1)) R) :
    (toPolyLast f).natDegree = f.degreeOf (Fin.last n) := by
  rw [toPolyLast_eq, MvPolynomial.natDegree_optionEquivLeft]
  have hlast : finSuccEquivLast (Fin.last n) = none := finSuccEquivLast_last
  rw [← hlast, MvPolynomial.degreeOf_rename_of_injective finSuccEquivLast.injective]

/-- Degree bound for leading coefficient. -/
theorem degreeOf_leadingCoeff_toPolyLast_le (f : MvPolynomial (Fin (n + 1)) R) (j : Fin n) :
    (toPolyLast f).leadingCoeff.degreeOf j ≤ f.degreeOf j.castSucc :=
  degreeOf_coeff_toPolyLast_le f (toPolyLast f).natDegree j

/-- Degree bound for trailing coefficient. -/
theorem degreeOf_trailingCoeff_toPolyLast_le (f : MvPolynomial (Fin (n + 1)) R) (j : Fin n) :
    (toPolyLast f).trailingCoeff.degreeOf j ≤ f.degreeOf j.castSucc :=
  degreeOf_coeff_toPolyLast_le f (toPolyLast f).natTrailingDegree j

/-- Degree bound for the resultant `res(p, q)` at arbitrary degree parameters `(dp, dq)`. -/
theorem degreeOf_resultant_general_le
    {p q : Polynomial (MvPolynomial (Fin n) R)} {dp dq a b : ℕ} {j : Fin n}
    (hp : ∀ i, (p.coeff i).degreeOf j ≤ a) (hq : ∀ i, (q.coeff i).degreeOf j ≤ b) :
    (p.resultant q dp dq).degreeOf j ≤ dq * a + dp * b := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (degreeOf_finset_sum_le _ _ j).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  refine (degreeOf_zsmul_le _ _ j).trans ?_
  refine (degreeOf_finset_prod_le _ _ j).trans ?_
  have hentry (col : Fin (dp + dq)) :
      (Polynomial.sylvester p q dp dq (σ col) col).degreeOf j ≤
        if (col : ℕ) < dp then b else a := by
    by_cases hlt : (col : ℕ) < dp
    · have hcol : col = Fin.castAdd dq ⟨col.1, hlt⟩ := Fin.ext rfl
      simp only [hlt, ↓reduceIte, Polynomial.sylvester, Matrix.of_apply]
      rw [hcol, Fin.addCases_left]
      split_ifs
      · exact hq _
      · simp
    · have hcol : col = Fin.natAdd dp ⟨col.1 - dp, by omega⟩ := Fin.ext (by simp; omega)
      simp only [hlt, ↓reduceIte, Polynomial.sylvester, Matrix.of_apply]
      rw [hcol, Fin.addCases_right]
      split_ifs
      · exact hp _
      · simp
  calc ∑ col : Fin (dp + dq), (Polynomial.sylvester p q dp dq (σ col) col).degreeOf j
      ≤ ∑ col : Fin (dp + dq), (if (col : ℕ) < dp then b else a) :=
        Finset.sum_le_sum fun col _ ↦ hentry col
    _ = (Finset.univ.filter fun col : Fin (dp + dq) ↦ (col : ℕ) < dp).card * b +
        (Finset.univ.filter fun col : Fin (dp + dq) ↦ ¬ (col : ℕ) < dp).card * a := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    _ = dq * a + dp * b := by
        have h1 : (Finset.univ.filter fun col : Fin (dp + dq) ↦ (col : ℕ) < dp).card = dp := by
          refine (Finset.card_bij
            (s := Finset.univ.filter fun col : Fin (dp + dq) ↦ (col : ℕ) < dp)
            (t := Finset.range dp) (fun col _ ↦ (col : ℕ)) ?_ ?_ ?_).trans (Finset.card_range dp)
          · intro col hcol; exact Finset.mem_range.mpr (Finset.mem_filter.mp hcol).2
          · intro _ _ _ _ h; exact Fin.ext h
          · intro m hm
            have hlt := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        have h2 : (Finset.univ.filter fun col : Fin (dp + dq) ↦ ¬ (col : ℕ) < dp).card = dq := by
          have hsum := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (dp + dq)))) (fun col : Fin (dp + dq) ↦ (col : ℕ) < dp)
          rw [h1, Finset.card_univ, Fintype.card_fin] at hsum
          omega
        rw [h1, h2, add_comm]

/-- Degree bound for the resultant of two multivariate polynomials in `xₙ₊₁`. -/
theorem degreeOf_resultant_le (f g : MvPolynomial (Fin (n + 1)) R) (j : Fin n) :
    ((toPolyLast f).resultant (toPolyLast g)).degreeOf j ≤
      (toPolyLast g).natDegree * f.degreeOf j.castSucc +
        (toPolyLast f).natDegree * g.degreeOf j.castSucc :=
  degreeOf_resultant_general_le
    (fun i ↦ degreeOf_coeff_toPolyLast_le f i j)
    (fun i ↦ degreeOf_coeff_toPolyLast_le g i j)

/-- Combined degree bound for `lc(f)` and `disc(f)`: whenever `0 < (toPolyLast f).natDegree`,
`deg_{x_j}(lc(f)) + deg_{x_j}(disc(f)) ≤ (2 * deg_{xₙ₊₁}(f) - 1) * deg_{x_j}(f)`. -/
theorem degreeOf_leadingCoeff_add_degreeOf_discr_le [IsDomain R]
    {f : MvPolynomial (Fin (n + 1)) R} (hdeg : 0 < (toPolyLast f).natDegree) (j : Fin n) :
    (toPolyLast f).leadingCoeff.degreeOf j + (toPolyLast f).discr.degreeOf j ≤
      (2 * (toPolyLast f).natDegree - 1) * f.degreeOf j.castSucc := by
  let p := toPolyLast f
  have hlc_ne : p.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hdeg)
  by_cases hdisc0 : p.discr = 0
  · simp only [p] at hdisc0 ⊢
    rw [hdisc0, MvPolynomial.degreeOf_zero, add_zero]
    have h1 : 1 ≤ 2 * (toPolyLast f).natDegree - 1 := by omega
    calc (toPolyLast f).leadingCoeff.degreeOf j
        ≤ f.degreeOf j.castSucc := degreeOf_leadingCoeff_toPolyLast_le f j
      _ = 1 * f.degreeOf j.castSucc := (one_mul _).symm
      _ ≤ (2 * (toPolyLast f).natDegree - 1) * f.degreeOf j.castSucc :=
          Nat.mul_le_mul_right _ h1
  · have hdeg_pos : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hdeg)]
      exact Nat.cast_pos.mpr hdeg
    have hres_eq := Polynomial.resultant_deriv hdeg_pos
    have hneg_deg (q : MvPolynomial (Fin n) R) : ((-q).degreeOf j) = q.degreeOf j := by
      have h1 : (-q).degreeOf j ≤ q.degreeOf j := by simp
      have h2 : q.degreeOf j ≤ (-q).degreeOf j := by simp
      exact le_antisymm h1 h2
    have hpow_neg_deg (k : ℕ) (q : MvPolynomial (Fin n) R) :
        ((-1 : MvPolynomial (Fin n) R) ^ k * q).degreeOf j = q.degreeOf j := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul, hneg_deg]
    have hmul_deg : p.leadingCoeff.degreeOf j + p.discr.degreeOf j =
        (p.resultant p.derivative p.natDegree (p.natDegree - 1)).degreeOf j := by
      rw [hres_eq, mul_assoc, hpow_neg_deg, degreeOf_mul_eq hlc_ne hdisc0 j]
    rw [hmul_deg]
    have hderiv_deg (i : ℕ) : (p.derivative.coeff i).degreeOf j ≤ f.degreeOf j.castSucc := by
      rw [Polynomial.coeff_derivative]
      have hcast : p.coeff (i + 1) * ((i : MvPolynomial (Fin n) R) + 1) =
          (i + 1) • p.coeff (i + 1) := by simp [mul_comm, Nat.cast_add_one]
      rw [hcast]
      exact (degreeOf_nsmul_le (i + 1) _ j).trans (degreeOf_coeff_toPolyLast_le f (i + 1) j)
    have hbound := degreeOf_resultant_general_le (p := p) (q := p.derivative)
      (dp := p.natDegree) (dq := p.natDegree - 1)
      (a := f.degreeOf j.castSucc) (b := f.degreeOf j.castSucc)
      (fun i ↦ degreeOf_coeff_toPolyLast_le f i j) hderiv_deg
    have h2 : (p.natDegree - 1) * f.degreeOf j.castSucc + p.natDegree * f.degreeOf j.castSucc =
        (2 * p.natDegree - 1) * f.degreeOf j.castSucc := by
      rw [← add_mul]
      congr 1
      omega
    exact hbound.trans_eq h2

/-- Combined degree bound for `lc(f) + tc(f) + disc(f)`: whenever `0 < (toPolyLast f).natDegree`,
`deg_{x_j}(lc(f)) + deg_{x_j}(tc(f)) + deg_{x_j}(disc(f)) ≤ 2 * deg_{xₙ₊₁}(f) * deg_{x_j}(f)`. -/
theorem degreeOf_lc_tc_discr_le [IsDomain R]
    {f : MvPolynomial (Fin (n + 1)) R} (hdeg : 0 < (toPolyLast f).natDegree) (j : Fin n) :
    (toPolyLast f).leadingCoeff.degreeOf j + (toPolyLast f).trailingCoeff.degreeOf j +
        (toPolyLast f).discr.degreeOf j ≤
      2 * (toPolyLast f).natDegree * f.degreeOf j.castSucc := by
  have h1 := degreeOf_leadingCoeff_add_degreeOf_discr_le hdeg j
  have h2 := degreeOf_trailingCoeff_toPolyLast_le f j
  have h3 : (2 * (toPolyLast f).natDegree - 1) * f.degreeOf j.castSucc + f.degreeOf j.castSucc =
      2 * (toPolyLast f).natDegree * f.degreeOf j.castSucc := by
    have : 1 ≤ 2 * (toPolyLast f).natDegree := by omega
    calc (2 * (toPolyLast f).natDegree - 1) * f.degreeOf j.castSucc + f.degreeOf j.castSucc
        = (2 * (toPolyLast f).natDegree - 1 + 1) * f.degreeOf j.castSucc := by ring
      _ = 2 * (toPolyLast f).natDegree * f.degreeOf j.castSucc := by rw [Nat.sub_add_cancel this]
  omega

/-- Any finite cover `Q : Fin M → Finset (MvPolynomial (Fin n) R)` of `S` whose buckets each have
sum of `x_j`-degrees at most `D` yields `HasMDProperty S M D`. -/
theorem hasMDProperty_of_cover {M D : ℕ}
    {S : Finset (MvPolynomial (Fin n) R)}
    (Q : Fin M → Finset (MvPolynomial (Fin n) R))
    (hcover : ∀ f ∈ S, ∃ i : Fin M, f ∈ Q i)
    (hdeg : ∀ (i : Fin M) (j : Fin n), ∑ f ∈ Q i, f.degreeOf j ≤ D) :
    HasMDProperty S M D := by
  classical
  rw [hasMDProperty_iff]
  let P : Fin M → Finset (MvPolynomial (Fin n) R) := fun i ↦
    (Q i ∩ S) \ (Finset.univ.filter fun k : Fin M ↦ k < i).biUnion Q
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro f hfi hfj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : f ∈ (Finset.univ.filter fun k : Fin M ↦ k < j).biUnion Q :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩,
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hfi).1).1⟩
      exact (Finset.mem_sdiff.mp hfj).2 hmem
    · have hmem : f ∈ (Finset.univ.filter fun k : Fin M ↦ k < i).biUnion Q :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩,
          (Finset.mem_inter.mp (Finset.mem_sdiff.mp hfj).1).1⟩
      exact (Finset.mem_sdiff.mp hfi).2 hmem
  · intro f
    constructor
    · intro hf
      have hex : ∃ k : ℕ, ∃ hk : k < M, f ∈ Q ⟨k, hk⟩ := by
        obtain ⟨i, hi⟩ := hcover f hf
        exact ⟨i.1, i.2, hi⟩
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      obtain ⟨hk₀_lt, hk₀_mem⟩ := hk₀
      refine ⟨⟨k₀, hk₀_lt⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hk₀_mem, hf⟩, ?_⟩⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      intro r hr hfr
      exact Nat.find_min hex (show r.1 < k₀ from hr) ⟨r.2, hfr⟩
    · rintro ⟨i, hfi⟩
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hfi).1).2
  · intro i
    rw [combinedMaxDegree_le_iff]
    intro j
    have hsub : P i ⊆ Q i := fun f hf ↦ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hf).1).1
    exact (degreeOf_finset_prod_le (P i) id j).trans
      ((Finset.sum_le_sum_of_subset hsub).trans (hdeg i j))

end DegreeBounds

/-! ### Unordered Pairwise Resultants and Table 1 Projection Sets -/

section Table1Sets

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Canonical representative of the resultant for an unordered pair `u : Sym2 (MvPolynomial ...)`:
evaluating `(toPolyLast u.out.1).resultant (toPolyLast u.out.2)`. -/
noncomputable def sym2Resultant (u : Sym2 (MvPolynomial (Fin (n + 1)) R)) :
    MvPolynomial (Fin n) R :=
  (toPolyLast u.out.1).resultant (toPolyLast u.out.2)

/-- `sym2Resultant s(f, g)` equals `± (toPolyLast f).resultant (toPolyLast g)`. -/
theorem sym2Resultant_eq_or_neg (f g : MvPolynomial (Fin (n + 1)) R) :
    sym2Resultant s(f, g) = (toPolyLast f).resultant (toPolyLast g) ∨
    sym2Resultant s(f, g) = -((toPolyLast f).resultant (toPolyLast g)) := by
  have hout : s(s(f, g).out.1, s(f, g).out.2) = s(f, g) := by
    simpa only [Prod.mk.eta] using Quot.out_eq (s(f, g))
  rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    dsimp only [sym2Resultant]
    rw [h1, h2]
  · dsimp only [sym2Resultant]
    rw [h1, h2, Polynomial.resultant_comm]
    rcases Nat.even_or_odd ((toPolyLast g).natDegree * (toPolyLast f).natDegree) with
      ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · right
      rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]

/-- Degree bound for `sym2Resultant s(f, g)`. -/
theorem degreeOf_sym2Resultant_le (f g : MvPolynomial (Fin (n + 1)) R) (j : Fin n) :
    (sym2Resultant s(f, g)).degreeOf j ≤
      (toPolyLast g).natDegree * f.degreeOf j.castSucc +
        (toPolyLast f).natDegree * g.degreeOf j.castSucc := by
  rcases sym2Resultant_eq_or_neg f g with h | h
  · rw [h]; exact degreeOf_resultant_le f g j
  · rw [h]
    have hneg : (-((toPolyLast f).resultant (toPolyLast g))).degreeOf j ≤
        ((toPolyLast f).resultant (toPolyLast g)).degreeOf j := by simp
    exact hneg.trans (degreeOf_resultant_le f g j)

/-- Unordered pairwise resultants of a finite set `A` (one representative per unordered pair
`{f, g} ⊆ A` with `f ≠ g`). -/
noncomputable def unorderedResSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact (A.offDiag.image fun fg ↦ s(fg.1, fg.2)).image sym2Resultant

/-- Cross-resultants between two sets `E` and `B`: `{res(f, g) | f ∈ E, g ∈ B, f ≠ g}`. -/
noncomputable def crossResSet (E B : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact ((E ×ˢ B).filter fun fg ↦ fg.1 ≠ fg.2).image fun fg ↦
    (toPolyLast fg.1).resultant (toPolyLast fg.2)

/-- All `xₙ₊₁`-coefficients of polynomials in `A`. -/
noncomputable def allCoeffsSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact A.biUnion fun f ↦ (Finset.range ((toPolyLast f).natDegree + 1)).image fun i ↦
    (toPolyLast f).coeff i

/-- Leading coefficients of `A`. -/
noncomputable def leadCoeffsSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact A.image fun f ↦ (toPolyLast f).leadingCoeff

/-- Trailing coefficients of `A`. -/
noncomputable def trailCoeffsSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact A.image fun f ↦ (toPolyLast f).trailingCoeff

/-- Discriminants of `A`. -/
noncomputable def discrsSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact A.image fun f ↦ (toPolyLast f).discr

/-- **Original Lazard projection set** (also covers Original Brown–McCallum for any nullification
test `T`, since `P_{BM} ⊆ P_L`). -/
noncomputable def origLazardSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact leadCoeffsSet A ∪ trailCoeffsSet A ∪ discrsSet A ∪ unorderedResSet A

/-- **Original McCallum projection set**. -/
noncomputable def origMcCallumSet (A : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact allCoeffsSet A ∪ discrsSet A ∪ unorderedResSet A

/-- **Single EC Lazard projection set** (also covers Single EC Brown–McCallum `P_{BM}^E`). -/
noncomputable def singleECLazardSet (A E : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact origLazardSet E ∪ crossResSet E (A \ E)

/-- **Single EC McCallum projection set**. -/
noncomputable def singleECMcCallumSet (A E : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact origMcCallumSet E ∪ crossResSet E (A \ E)

/-- **Multiple EC Lazard projection set** (also covers Multiple EC Brown–McCallum
`\hat{P}_{BM}^E`). -/
noncomputable def multiECLazardSet (A E : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact leadCoeffsSet A ∪ trailCoeffsSet A ∪ discrsSet A ∪ unorderedResSet E ∪
    crossResSet E (A \ E)

/-- **Multiple EC McCallum projection set**. -/
noncomputable def multiECMcCallumSet (A E : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact allCoeffsSet A ∪ discrsSet A ∪ unorderedResSet E ∪ crossResSet E (A \ E)

/-! ### Bucket Degree-Sum Lemmas -/

private theorem sum_degreeOf_image_le {α : Type*} [DecidableEq (MvPolynomial (Fin n) R)]
    (s : Finset α) (φ : α → MvPolynomial (Fin n) R) (j : Fin n) :
    ∑ p ∈ s.image φ, p.degreeOf j ≤ ∑ x ∈ s, (φ x).degreeOf j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : φ a ∈ s.image φ
    · rw [Finset.insert_eq_of_mem hmem]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert hmem]
      exact Nat.add_le_add_left ih _

private theorem sum_degreeOf_union_le [DecidableEq (MvPolynomial (Fin n) R)]
    (s t : Finset (MvPolynomial (Fin n) R)) (j : Fin n) :
    ∑ p ∈ s ∪ t, p.degreeOf j ≤ (∑ p ∈ s, p.degreeOf j) + ∑ p ∈ t, p.degreeOf j := by
  classical
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun p ↦ p.degreeOf j)
  omega

private theorem sum_degreeOf_bucket_le [IsDomain R]
    {B : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne : ∀ f ∈ B, f ≠ 0) (hcmd : combinedMaxDegree B ≤ d) (i : Fin (n + 1)) :
    ∑ f ∈ B, f.degreeOf i ≤ d := by
  rw [← degreeOf_finset_prod_eq hne i]
  exact combinedMaxDegree_le_iff.mp hcmd i

/-- Off-diagonal bilinear degree sum identity for any finite set `B`. -/
private theorem sum_offDiag_deg_prod (B : Finset (MvPolynomial (Fin (n + 1)) R)) (j : Fin n) :
    ∑ fg ∈ B.offDiag, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
        (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) =
      2 * ((∑ f ∈ B, (toPolyLast f).natDegree) * (∑ f ∈ B, f.degreeOf j.castSucc) -
        ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc) := by
  classical
  have hfull :
      ∑ fg ∈ B ×ˢ B, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) =
        2 * ((∑ f ∈ B, (toPolyLast f).natDegree) * (∑ f ∈ B, f.degreeOf j.castSucc)) := by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    have hA1 : ∑ x ∈ B, ∑ y ∈ B, (toPolyLast y).natDegree * x.degreeOf j.castSucc =
        (∑ y ∈ B, (toPolyLast y).natDegree) * (∑ x ∈ B, x.degreeOf j.castSucc) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_mul]
    have hA2 : ∑ x ∈ B, ∑ y ∈ B, (toPolyLast x).natDegree * y.degreeOf j.castSucc =
        (∑ x ∈ B, (toPolyLast x).natDegree) * (∑ y ∈ B, y.degreeOf j.castSucc) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum]
    rw [hA1, hA2, two_mul]
  have hsplit : ∑ fg ∈ B ×ˢ B, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
        (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) =
      (∑ fg ∈ B.offDiag, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc)) +
      ∑ f ∈ B, 2 * ((toPolyLast f).natDegree * f.degreeOf j.castSucc) := by
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag B), add_comm]
    congr 1
    rw [Finset.sum_diag]
    refine Finset.sum_congr rfl fun f _ ↦ by ring
  rw [← Finset.mul_sum] at hsplit
  omega

/-- Doubled degree sum bound for `unorderedResSet B` over `B.offDiag`. -/
private theorem two_mul_sum_degreeOf_unorderedResSet_le
    (B : Finset (MvPolynomial (Fin (n + 1)) R)) (j : Fin n) :
    2 * ∑ p ∈ unorderedResSet B, p.degreeOf j ≤
      ∑ fg ∈ B.offDiag, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
        (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) := by
  classical
  let U := B.offDiag.image fun fg ↦ s(fg.1, fg.2)
  have h1 : ∑ p ∈ unorderedResSet B, p.degreeOf j ≤ ∑ u ∈ U, (sym2Resultant u).degreeOf j :=
    sum_degreeOf_image_le U sym2Resultant j
  have h2 : 2 * ∑ u ∈ U, (sym2Resultant u).degreeOf j =
      ∑ fg ∈ B.offDiag, (sym2Resultant s(fg.1, fg.2)).degreeOf j := by
    have hfib : ∑ fg ∈ B.offDiag, (sym2Resultant s(fg.1, fg.2)).degreeOf j =
        ∑ u ∈ U, ∑ fg ∈ B.offDiag with s(fg.1, fg.2) = u,
          (sym2Resultant s(fg.1, fg.2)).degreeOf j :=
      (Finset.sum_fiberwise_of_maps_to (fun fg hfg ↦ Finset.mem_image_of_mem _ hfg) _).symm
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hfB, hgB, hne_fg⟩ := Finset.mem_offDiag.mp hfg
    have hfilt : B.offDiag.filter (fun pq ↦ s(pq.1, pq.2) = s(f, g)) = {(f, g), (g, f)} := by
      ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hfB, hgB, hne_fg⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hgB, hfB, hne_fg.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfilt, Finset.sum_pair (by intro h; exact hne_fg (Prod.mk.inj h).1), Sym2.eq_swap, two_mul]
  calc 2 * ∑ p ∈ unorderedResSet B, p.degreeOf j
      ≤ 2 * ∑ u ∈ U, (sym2Resultant u).degreeOf j := Nat.mul_le_mul_left 2 h1
    _ = ∑ fg ∈ B.offDiag, (sym2Resultant s(fg.1, fg.2)).degreeOf j := h2
    _ ≤ ∑ fg ∈ B.offDiag, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun fg _ ↦ degreeOf_sym2Resultant_le fg.1 fg.2 j

/-- Leading, trailing, and discriminant set of a bucket `B` (classical `DecidableEq` internal). -/
private noncomputable def lcTcDiscSet (B : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact leadCoeffsSet B ∪ trailCoeffsSet B ∪ discrsSet B

/-- Single-EC head bucket for `E ⊆ B`. -/
private noncomputable def singleECHeadSet (B E : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact lcTcDiscSet B ∪ unorderedResSet E ∪ crossResSet E (B \ E)

/-- Non-leading coefficients of a bucket `B`. -/
private noncomputable def nonLeadSet (B : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact B.biUnion fun f ↦ (Finset.range (toPolyLast f).natDegree).image fun i ↦
    (toPolyLast f).coeff i

/-- Degree sum of `lcTcDiscSet B` bounded by twice the diagonal degree product. -/
private theorem sum_degreeOf_lc_tc_disc_le_diag [IsDomain R]
    {B : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hdeg : ∀ f ∈ B, 0 < (toPolyLast f).natDegree) (j : Fin n) :
    ∑ p ∈ lcTcDiscSet B, p.degreeOf j ≤
      2 * ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc := by
  classical
  have hu1 := sum_degreeOf_union_le (leadCoeffsSet B ∪ trailCoeffsSet B) (discrsSet B) j
  have hu2 := sum_degreeOf_union_le (leadCoeffsSet B) (trailCoeffsSet B) j
  have hlc : ∑ p ∈ leadCoeffsSet B, p.degreeOf j ≤
      ∑ f ∈ B, (toPolyLast f).leadingCoeff.degreeOf j := sum_degreeOf_image_le B _ j
  have htc : ∑ p ∈ trailCoeffsSet B, p.degreeOf j ≤
      ∑ f ∈ B, (toPolyLast f).trailingCoeff.degreeOf j := sum_degreeOf_image_le B _ j
  have hdi : ∑ p ∈ discrsSet B, p.degreeOf j ≤
      ∑ f ∈ B, (toPolyLast f).discr.degreeOf j := sum_degreeOf_image_le B _ j
  calc ∑ p ∈ lcTcDiscSet B, p.degreeOf j
      ≤ (∑ f ∈ B, (toPolyLast f).leadingCoeff.degreeOf j) +
        (∑ f ∈ B, (toPolyLast f).trailingCoeff.degreeOf j) +
        (∑ f ∈ B, (toPolyLast f).discr.degreeOf j) := by
        dsimp only [lcTcDiscSet]; omega
    _ = ∑ f ∈ B, ((toPolyLast f).leadingCoeff.degreeOf j +
          (toPolyLast f).trailingCoeff.degreeOf j + (toPolyLast f).discr.degreeOf j) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    _ ≤ ∑ f ∈ B, (2 * (toPolyLast f).natDegree * f.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun f hf ↦ degreeOf_lc_tc_discr_le (hdeg f hf) j
    _ = 2 * ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring

private theorem sum_diag_deg_prod_le (B : Finset (MvPolynomial (Fin (n + 1)) R)) (j : Fin n) :
    ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc ≤
      (∑ f ∈ B, (toPolyLast f).natDegree) * (∑ f ∈ B, f.degreeOf j.castSucc) := by
  calc ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc
      ≤ ∑ f ∈ B, (toPolyLast f).natDegree * (∑ g ∈ B, g.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun f hf ↦ Nat.mul_le_mul_left _
          (Finset.single_le_sum (fun g _ ↦ Nat.zero_le _) hf)
    _ = (∑ f ∈ B, (toPolyLast f).natDegree) * (∑ g ∈ B, g.degreeOf j.castSucc) :=
        (Finset.sum_mul _ _ _).symm

/-- Intra-bucket degree bound: for any bucket `B` of nonzero positive-degree polynomials with
`combinedMaxDegree B ≤ d`, the entire set `origLazardSet B` has sum of `x_j`-degrees `≤ 2d²`. -/
private theorem sum_degreeOf_origLazardSet_bucket [IsDomain R]
    {B : Finset (MvPolynomial (Fin (n + 1)) R)}
    {d : ℕ} (hne : ∀ f ∈ B, f ≠ 0) (hdeg : ∀ f ∈ B, 0 < (toPolyLast f).natDegree)
    (hcmd : combinedMaxDegree B ≤ d) (j : Fin n) :
    ∑ p ∈ origLazardSet B, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  have ha : ∑ f ∈ B, (toPolyLast f).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne hcmd (Fin.last n)
  have hb : ∑ f ∈ B, f.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne hcmd j.castSucc
  have hres := two_mul_sum_degreeOf_unorderedResSet_le B j
  have hoff := sum_offDiag_deg_prod B j
  have hlc := sum_degreeOf_lc_tc_disc_le_diag hdeg j
  have hdiag := sum_diag_deg_prod_le B j
  have hprod : (∑ f ∈ B, (toPolyLast f).natDegree) * (∑ f ∈ B, f.degreeOf j.castSucc) ≤ d ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul ha hb
  have htot := sum_degreeOf_union_le (lcTcDiscSet B) (unorderedResSet B) j
  have heq : origLazardSet B = lcTcDiscSet B ∪ unorderedResSet B := rfl
  rw [heq]
  omega

/-- Head-bucket degree bound for Single/Multiple EC projections: for `E ⊆ B`, `singleECHeadSet B E`
has `x_j`-degree sum `≤ 2d²`. -/
private theorem sum_degreeOf_singleEC_head_bucket [IsDomain R]
    {B E : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne : ∀ f ∈ B, f ≠ 0) (hdeg : ∀ f ∈ B, 0 < (toPolyLast f).natDegree)
    (hcmd : combinedMaxDegree B ≤ d) (hE : E ⊆ B) (j : Fin n) :
    ∑ p ∈ singleECHeadSet B E, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  have ha : ∑ f ∈ B, (toPolyLast f).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne hcmd (Fin.last n)
  have hb : ∑ f ∈ B, f.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne hcmd j.castSucc
  let S1 := E.offDiag
  let S2 := (E ×ˢ (B \ E)) ∪ ((B \ E) ×ˢ E)
  have hS1_sub : S1 ⊆ B.offDiag := fun fg hfg ↦ by
    obtain ⟨h1, h2, hne_fg⟩ := Finset.mem_offDiag.mp hfg
    exact Finset.mem_offDiag.mpr ⟨hE h1, hE h2, hne_fg⟩
  have hS2_sub : S2 ⊆ B.offDiag := fun fg hfg ↦ by
    rcases Finset.mem_union.mp hfg with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
      obtain ⟨h2B, h2nE⟩ := Finset.mem_sdiff.mp h2
      exact Finset.mem_offDiag.mpr ⟨hE h1, h2B, fun heq ↦ h2nE (heq ▸ h1)⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp h
      obtain ⟨h1B, h1nE⟩ := Finset.mem_sdiff.mp h1
      exact Finset.mem_offDiag.mpr ⟨h1B, hE h2, fun heq ↦ h1nE (heq.symm ▸ h2)⟩
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro fg h1 h2
    obtain ⟨hfE, hgE, -⟩ := Finset.mem_offDiag.mp h1
    rcases Finset.mem_union.mp h2 with h | h
    · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h).2).2 hgE
    · exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h).1).2 hfE
  have hpart1 := two_mul_sum_degreeOf_unorderedResSet_le E j
  have hpart2 : 2 * ∑ p ∈ crossResSet E (B \ E), p.degreeOf j ≤
      ∑ fg ∈ S2, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
        (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) := by
    have hdisj_ab : Disjoint (E ×ˢ (B \ E)) ((B \ E) ×ˢ E) := by
      rw [Finset.disjoint_left]
      intro fg h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).2 (Finset.mem_product.mp h1).1
    rw [Finset.sum_union hdisj_ab]
    have hswap : ∑ fg ∈ (B \ E) ×ˢ E,
        ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) =
        ∑ fg ∈ E ×ˢ (B \ E),
          ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
            (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) := by
      refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
      · intro fg hfg; exact Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hfg).2, (Finset.mem_product.mp hfg).1⟩
      · intro fg hfg; exact Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hfg).2, (Finset.mem_product.mp hfg).1⟩
      · intro _ _; rfl
      · intro _ _; rfl
      · intro fg _; simp [add_comm]
    rw [hswap, ← two_mul]
    refine Nat.mul_le_mul_left 2 ?_
    exact (sum_degreeOf_image_le _ _ j).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (Finset.sum_le_sum fun fg _ ↦ degreeOf_resultant_le fg.1 fg.2 j))
  have hres_total :
      2 * ((∑ p ∈ unorderedResSet E, p.degreeOf j) +
           ∑ p ∈ crossResSet E (B \ E), p.degreeOf j) ≤
        ∑ fg ∈ B.offDiag, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) := by
    calc 2 * ((∑ p ∈ unorderedResSet E, p.degreeOf j) +
            ∑ p ∈ crossResSet E (B \ E), p.degreeOf j)
        = 2 * ∑ p ∈ unorderedResSet E, p.degreeOf j +
            2 * ∑ p ∈ crossResSet E (B \ E), p.degreeOf j := by ring
      _ ≤ (∑ fg ∈ S1, _) + (∑ fg ∈ S2, _) := Nat.add_le_add hpart1 hpart2
      _ = ∑ fg ∈ S1 ∪ S2, _ := (Finset.sum_union hdisj12).symm
      _ ≤ ∑ fg ∈ B.offDiag, _ := Finset.sum_le_sum_of_subset (Finset.union_subset hS1_sub hS2_sub)
  have hoff := sum_offDiag_deg_prod B j
  have hlc := sum_degreeOf_lc_tc_disc_le_diag hdeg j
  have hdiag := sum_diag_deg_prod_le B j
  have hprod : (∑ f ∈ B, (toPolyLast f).natDegree) * (∑ f ∈ B, f.degreeOf j.castSucc) ≤ d ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul ha hb
  have hu_a := sum_degreeOf_union_le (lcTcDiscSet B ∪ unorderedResSet E) (crossResSet E (B \ E)) j
  have hu_b := sum_degreeOf_union_le (lcTcDiscSet B) (unorderedResSet E) j
  dsimp only [singleECHeadSet]
  omega

/-- Inter-bucket cross-resultant degree bound: for any two buckets `B₁, B₂` of nonzero polynomials
each with `combinedMaxDegree ≤ d`, `crossResSet B₁ B₂` has sum of `x_j`-degrees `≤ 2d²`. -/
private theorem sum_degreeOf_crossResSet_buckets [IsDomain R]
    {B₁ B₂ : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne₁ : ∀ f ∈ B₁, f ≠ 0) (hne₂ : ∀ f ∈ B₂, f ≠ 0)
    (hcmd₁ : combinedMaxDegree B₁ ≤ d) (hcmd₂ : combinedMaxDegree B₂ ≤ d) (j : Fin n) :
    ∑ p ∈ crossResSet B₁ B₂, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  have ha₁ : ∑ f ∈ B₁, (toPolyLast f).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne₁ hcmd₁ (Fin.last n)
  have hb₁ : ∑ f ∈ B₁, f.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne₁ hcmd₁ j.castSucc
  have ha₂ : ∑ g ∈ B₂, (toPolyLast g).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne₂ hcmd₂ (Fin.last n)
  have hb₂ : ∑ g ∈ B₂, g.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne₂ hcmd₂ j.castSucc
  calc ∑ p ∈ crossResSet B₁ B₂, p.degreeOf j
      ≤ ∑ fg ∈ (B₁ ×ˢ B₂).filter (fun fg ↦ fg.1 ≠ fg.2),
          ((toPolyLast fg.1).resultant (toPolyLast fg.2)).degreeOf j :=
        sum_degreeOf_image_le _ _ j
    _ ≤ ∑ fg ∈ B₁ ×ˢ B₂, ((toPolyLast fg.1).resultant (toPolyLast fg.2)).degreeOf j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ fg ∈ B₁ ×ˢ B₂, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun fg _ ↦ degreeOf_resultant_le fg.1 fg.2 j
    _ = (∑ g ∈ B₂, (toPolyLast g).natDegree) * (∑ f ∈ B₁, f.degreeOf j.castSucc) +
        (∑ f ∈ B₁, (toPolyLast f).natDegree) * (∑ g ∈ B₂, g.degreeOf j.castSucc) := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by rw [Finset.sum_mul]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ by rw [Finset.mul_sum]
    _ ≤ d * d + d * d := Nat.add_le_add (Nat.mul_le_mul ha₂ hb₁) (Nat.mul_le_mul ha₁ hb₂)
    _ = 2 * d ^ 2 := by ring

/-- Non-leading coefficients of a single `(1, d)`-bucket `B`: their sum of `x_j`-degrees is at most
`d²`, so any pair of buckets' non-leading coefficients fits in `2d²`. -/
private theorem sum_degreeOf_nonLeadingCoeffs_bucket [IsDomain R]
    {B : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne : ∀ f ∈ B, f ≠ 0) (hcmd : combinedMaxDegree B ≤ d) (j : Fin n) :
    ∑ p ∈ nonLeadSet B, p.degreeOf j ≤ d ^ 2 := by
  classical
  have ha : ∑ f ∈ B, (toPolyLast f).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne hcmd (Fin.last n)
  have hb : ∑ f ∈ B, f.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne hcmd j.castSucc
  have hbi : ∀ s : Finset (MvPolynomial (Fin (n + 1)) R),
      ∑ p ∈ s.biUnion (fun f ↦ (Finset.range (toPolyLast f).natDegree).image
        fun i ↦ (toPolyLast f).coeff i), p.degreeOf j ≤
      ∑ f ∈ s, ∑ p ∈ (Finset.range (toPolyLast f).natDegree).image
        (fun i ↦ (toPolyLast f).coeff i), p.degreeOf j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (sum_degreeOf_union_le _ _ j).trans (Nat.add_le_add_left ih _)
  calc ∑ p ∈ nonLeadSet B, p.degreeOf j
      ≤ ∑ f ∈ B, ∑ p ∈ (Finset.range (toPolyLast f).natDegree).image
          (fun i ↦ (toPolyLast f).coeff i), p.degreeOf j := hbi B
    _ ≤ ∑ f ∈ B, ∑ i ∈ Finset.range (toPolyLast f).natDegree,
          ((toPolyLast f).coeff i).degreeOf j :=
        Finset.sum_le_sum fun f _ ↦ sum_degreeOf_image_le _ _ j
    _ ≤ ∑ f ∈ B, ∑ _i ∈ Finset.range (toPolyLast f).natDegree, f.degreeOf j.castSucc :=
        Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun i _ ↦ degreeOf_coeff_toPolyLast_le f i j
    _ = ∑ f ∈ B, (toPolyLast f).natDegree * f.degreeOf j.castSucc := by
        refine Finset.sum_congr rfl fun f _ ↦ by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ f ∈ B, (toPolyLast f).natDegree * (∑ g ∈ B, g.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun f hf ↦ Nat.mul_le_mul_left _
          (Finset.single_le_sum (fun g _ ↦ Nat.zero_le _) hf)
    _ = (∑ f ∈ B, (toPolyLast f).natDegree) * (∑ g ∈ B, g.degreeOf j.castSucc) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ d * d := Nat.mul_le_mul ha hb
    _ = d ^ 2 := (sq d).symm

/-- `origLazardSet B` covers `lcTcDiscSet B`. -/
private theorem sum_degreeOf_lc_tc_disc_bucket [IsDomain R]
    {B : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne : ∀ f ∈ B, f ≠ 0) (hdeg : ∀ f ∈ B, 0 < (toPolyLast f).natDegree)
    (hcmd : combinedMaxDegree B ≤ d) (j : Fin n) :
    ∑ p ∈ lcTcDiscSet B, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  have hsub : lcTcDiscSet B ⊆ origLazardSet B := fun _ hp ↦ Finset.mem_union_left _ hp
  exact (Finset.sum_le_sum_of_subset hsub).trans
    (sum_degreeOf_origLazardSet_bucket hne hdeg hcmd j)

/-- Symmetric cross-resultant bucket using `sym2Resultant` for pairs across `B₁, B₂` (so signs match
`unorderedResSet A` directly). -/
private noncomputable def crossSym2ResSet (B₁ B₂ : Finset (MvPolynomial (Fin (n + 1)) R)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact ((B₁ ×ˢ B₂).filter fun fg ↦ fg.1 ≠ fg.2).image fun fg ↦ sym2Resultant s(fg.1, fg.2)

private theorem sum_degreeOf_crossSym2ResSet_buckets [IsDomain R]
    {B₁ B₂ : Finset (MvPolynomial (Fin (n + 1)) R)} {d : ℕ}
    (hne₁ : ∀ f ∈ B₁, f ≠ 0) (hne₂ : ∀ f ∈ B₂, f ≠ 0)
    (hcmd₁ : combinedMaxDegree B₁ ≤ d) (hcmd₂ : combinedMaxDegree B₂ ≤ d) (j : Fin n) :
    ∑ p ∈ crossSym2ResSet B₁ B₂, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  have ha₁ : ∑ f ∈ B₁, (toPolyLast f).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne₁ hcmd₁ (Fin.last n)
  have hb₁ : ∑ f ∈ B₁, f.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne₁ hcmd₁ j.castSucc
  have ha₂ : ∑ g ∈ B₂, (toPolyLast g).natDegree ≤ d := by
    simpa only [← natDegree_toPolyLast_eq_degreeOf_last] using
      sum_degreeOf_bucket_le hne₂ hcmd₂ (Fin.last n)
  have hb₂ : ∑ g ∈ B₂, g.degreeOf j.castSucc ≤ d := sum_degreeOf_bucket_le hne₂ hcmd₂ j.castSucc
  calc ∑ p ∈ crossSym2ResSet B₁ B₂, p.degreeOf j
      ≤ ∑ fg ∈ (B₁ ×ˢ B₂).filter (fun fg ↦ fg.1 ≠ fg.2), (sym2Resultant s(fg.1, fg.2)).degreeOf j :=
        sum_degreeOf_image_le _ _ j
    _ ≤ ∑ fg ∈ B₁ ×ˢ B₂, (sym2Resultant s(fg.1, fg.2)).degreeOf j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ fg ∈ B₁ ×ˢ B₂, ((toPolyLast fg.2).natDegree * fg.1.degreeOf j.castSucc +
          (toPolyLast fg.1).natDegree * fg.2.degreeOf j.castSucc) :=
        Finset.sum_le_sum fun fg _ ↦ degreeOf_sym2Resultant_le fg.1 fg.2 j
    _ = (∑ g ∈ B₂, (toPolyLast g).natDegree) * (∑ f ∈ B₁, f.degreeOf j.castSucc) +
        (∑ f ∈ B₁, (toPolyLast f).natDegree) * (∑ g ∈ B₂, g.degreeOf j.castSucc) := by
        rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by rw [Finset.sum_mul]
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun f _ ↦ by rw [Finset.mul_sum]
    _ ≤ d * d + d * d := Nat.add_le_add (Nat.mul_le_mul ha₂ hb₁) (Nat.mul_le_mul ha₁ hb₂)
    _ = 2 * d ^ 2 := by ring

/-- Explicit bijection enumerating upper-triangular pairs `{(r, s) : Fin m × Fin m | r ≤ s}` into
`Fin (m * (m + 1) / 2)`. -/
private theorem card_upperTriangular (m : ℕ) :
    (Finset.univ.filter fun rs : Fin m × Fin m ↦ rs.1 ≤ rs.2).card = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := Finset.univ.filter fun rs : Fin (m + 1) × Fin (m + 1) ↦ rs.1 ≤ rs.2
    let S_old := S.filter fun rs ↦ rs.2 ≠ Fin.last m
    let S_new := S.filter fun rs ↦ rs.2 = Fin.last m
    have hcard_split : S.card = S_old.card + S_new.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun rs ↦ rs.2 ≠ Fin.last m)).symm.trans
        (by congr 2; ext rs; simp [S_new])
    have hcard_new : S_new.card = m + 1 := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (m + 1)))) (fun rs _ ↦ rs.1)
        ?_ ?_ ?_).trans (by simp)
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb heq
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext heq (ha2.trans hb2.symm)
      · intro r _
        exact ⟨(r, Fin.last m), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last r⟩, rfl⟩, rfl⟩
    have hcard_old : S_old.card = m * (m + 1) / 2 := by
      rw [← ih]
      refine Finset.card_bij (fun rs hrs ↦
        (⟨rs.1.1, by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrs).1).2
          have h2 := (Finset.mem_filter.mp hrs).2
          have hlt : rs.2.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp rs.2.2)
            (fun h ↦ h2 (Fin.ext h))
          exact lt_of_le_of_lt h1 hlt⟩,
         ⟨rs.2.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp rs.2.2)
          (fun h ↦ (Finset.mem_filter.mp hrs).2 (Fin.ext h))⟩)) ?_ ?_ ?_
      · intro rs hrs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hrs).1).2⟩
      · intro a _ b _ heq
        have h1 := congrArg (fun p : Fin m × Fin m ↦ p.1.1) heq
        have h2 := congrArg (fun p : Fin m × Fin m ↦ p.2.1) heq
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro rs hrs
        refine ⟨(rs.1.castSucc, rs.2.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hrs).2⟩, ?_⟩
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
    rw [hcard_split, hcard_old, hcard_new]
    have heven : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    obtain ⟨k, hk⟩ := heven
    have h1 : m * (m + 1) / 2 = k := by omega
    have h2 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

/-! ### The 9 Table 1 Complexity Theorems (`tbl:complexity_summary`, `main.tex:957-974`) -/

/-- Shared paired non-leading-coefficient bucket family of size `⌊(m + 1) / 2⌋`, pairing
non-leading coefficients of buckets `2t` and `2t + 1` (each `≤ d²`, total `≤ 2d²`). -/
private noncomputable def pairNonLeadBucket {m : ℕ}
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)) (t : Fin ((m + 1) / 2)) :
    Finset (MvPolynomial (Fin n) R) := by
  classical
  exact (if h1 : 2 * t.1 < m then nonLeadSet (P ⟨2 * t.1, h1⟩) else ∅) ∪
    (if h2 : 2 * t.1 + 1 < m then nonLeadSet (P ⟨2 * t.1 + 1, h2⟩) else ∅)

private theorem mem_pairNonLeadBucket {m : ℕ}
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    {r : Fin m} {f : MvPolynomial (Fin (n + 1)) R} {i : ℕ}
    (hfr : f ∈ P r) (hi : i < (toPolyLast f).natDegree) :
    ∃ t : Fin ((m + 1) / 2), (toPolyLast f).coeff i ∈ pairNonLeadBucket P t := by
  classical
  let t : Fin ((m + 1) / 2) := ⟨r.1 / 2, by omega⟩
  refine ⟨t, ?_⟩
  simp only [pairNonLeadBucket, Finset.mem_union]
  rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
  · left
    have h2t : 2 * t.1 = r.1 := by dsimp only [t]; omega
    have hltm : 2 * t.1 < m := h2t ▸ r.2
    simp only [hltm, ↓reduceDIte]
    rw [show (⟨2 * t.1, hltm⟩ : Fin m) = r from Fin.ext h2t]
    exact Finset.mem_biUnion.mpr ⟨f, hfr, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩
  · right
    have h2t : 2 * t.1 + 1 = r.1 := by dsimp only [t]; omega
    have hltm : 2 * t.1 + 1 < m := h2t ▸ r.2
    simp only [hltm, ↓reduceDIte]
    rw [show (⟨2 * t.1 + 1, hltm⟩ : Fin m) = r from Fin.ext h2t]
    exact Finset.mem_biUnion.mpr ⟨f, hfr, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩

private theorem sum_degreeOf_pairNonLeadBucket_le [IsDomain R] {m d : ℕ}
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne_P : ∀ r, ∀ f ∈ P r, f ≠ 0) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (t : Fin ((m + 1) / 2)) (j : Fin n) :
    ∑ p ∈ pairNonLeadBucket P t, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  dsimp only [pairNonLeadBucket]
  refine (sum_degreeOf_union_le _ _ j).trans ?_
  have h1 : ∑ p ∈ (if h1 : 2 * t.1 < m then nonLeadSet (P ⟨2 * t.1, h1⟩) else ∅),
      p.degreeOf j ≤ d ^ 2 := by
    split_ifs with h1
    · exact sum_degreeOf_nonLeadingCoeffs_bucket (hne_P _) (hcmd _) j
    · simp
  have h2 : ∑ p ∈ (if h2 : 2 * t.1 + 1 < m then nonLeadSet (P ⟨2 * t.1 + 1, h2⟩) else ∅),
      p.degreeOf j ≤ d ^ 2 := by
    split_ifs with h2
    · exact sum_degreeOf_nonLeadingCoeffs_bucket (hne_P _) (hcmd _) j
    · simp
  omega

/-- Canonical equivalence between `Fin (m(m + 1)/2)` and upper-triangular pairs `r ≤ s`. -/
private noncomputable def upperTriEquiv (m : ℕ) :
    Fin (m * (m + 1) / 2) ≃ { rs : Fin m × Fin m // rs.1 ≤ rs.2 } :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    exact card_upperTriangular m)).symm

/-- Shared upper-triangular bucket family of size `m(m + 1)/2` covering `origLazardSet A`. -/
private noncomputable def origLazardBucket {m : ℕ}
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)) (idx : Fin (m * (m + 1) / 2)) :
    Finset (MvPolynomial (Fin n) R) :=
  let rs := (upperTriEquiv m idx).1
  if rs.1 = rs.2 then origLazardSet (P rs.1) else crossSym2ResSet (P rs.1) (P rs.2)

private theorem mem_origLazardBucket_of_mem {m : ℕ}
    {A : Finset (MvPolynomial (Fin (n + 1)) R)}
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ origLazardSet A) :
    ∃ idx : Fin (m * (m + 1) / 2), p ∈ origLazardBucket P idx := by
  classical
  simp only [origLazardSet, Finset.mem_union] at hp
  rcases hp with ((hlc | htc) | hdi) | hres
  · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hlc
    obtain ⟨r, hfr⟩ := (hmem f).mp hfA
    refine ⟨(upperTriEquiv m).symm ⟨(r, r), le_refl r⟩, ?_⟩
    simp only [origLazardBucket, Equiv.apply_symm_apply, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hfr)))
  · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp htc
    obtain ⟨r, hfr⟩ := (hmem f).mp hfA
    refine ⟨(upperTriEquiv m).symm ⟨(r, r), le_refl r⟩, ?_⟩
    simp only [origLazardBucket, Equiv.apply_symm_apply, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hfr)))
  · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hdi
    obtain ⟨r, hfr⟩ := (hmem f).mp hfA
    refine ⟨(upperTriEquiv m).symm ⟨(r, r), le_refl r⟩, ?_⟩
    simp only [origLazardBucket, Equiv.apply_symm_apply, ↓reduceIte]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfr))
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hres
    obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hfA, hgA, hne_fg⟩ := Finset.mem_offDiag.mp hfg
    obtain ⟨r, hfr⟩ := (hmem f).mp hfA
    obtain ⟨s, hgs⟩ := (hmem g).mp hgA
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · refine ⟨(upperTriEquiv m).symm ⟨(r, s), hlt.le⟩, ?_⟩
      simp only [origLazardBucket, Equiv.apply_symm_apply, ne_of_lt hlt, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨(f, g),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfr, hgs⟩, hne_fg⟩, rfl⟩
    · refine ⟨(upperTriEquiv m).symm ⟨(r, r), le_refl r⟩, ?_⟩
      simp only [origLazardBucket, Equiv.apply_symm_apply, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(f, g),
        Finset.mem_image.mpr ⟨(f, g), Finset.mem_offDiag.mpr ⟨hfr, hgs, hne_fg⟩, rfl⟩, rfl⟩)
    · refine ⟨(upperTriEquiv m).symm ⟨(s, r), hgt.le⟩, ?_⟩
      simp only [origLazardBucket, Equiv.apply_symm_apply, ne_of_lt hgt, ↓reduceIte]
      rw [Sym2.eq_swap]
      exact Finset.mem_image.mpr ⟨(g, f),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hgs, hfr⟩, hne_fg.symm⟩, rfl⟩

private theorem sum_degreeOf_origLazardBucket_le [IsDomain R] {m d : ℕ}
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne_P : ∀ r, ∀ f ∈ P r, f ≠ 0) (hdeg_P : ∀ r, ∀ f ∈ P r, 0 < (toPolyLast f).natDegree)
    (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d) (idx : Fin (m * (m + 1) / 2)) (j : Fin n) :
    ∑ p ∈ origLazardBucket P idx, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  dsimp only [origLazardBucket]
  split_ifs
  · exact sum_degreeOf_origLazardSet_bucket (hne_P _) (hdeg_P _) (hcmd _) j
  · exact sum_degreeOf_crossSym2ResSet_buckets (hne_P _) (hne_P _) (hcmd _) (hcmd _) j

/-- **Table 1 (Original, Brown–McCallum / Lazard core)**: if `A` has the `(m, d)`-property
(nonzero positive-degree polynomials), then `origLazardSet A` (and hence any Brown–McCallum
projection `⊆ origLazardSet A`) has the `(m(m + 1)/2, 2d²)`-property. -/
theorem complexity_orig_brownMcCallum [IsDomain R] {m d : ℕ}
    {A : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (hmd : HasMDProperty A m d) :
    HasMDProperty (origLazardSet A) (m * (m + 1) / 2) (2 * d ^ 2) := by
  classical
  obtain ⟨P, _, hmem, hcmd⟩ := hasMDProperty_iff.mp hmd
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  exact hasMDProperty_of_cover (origLazardBucket P)
    (fun _ hp ↦ mem_origLazardBucket_of_mem hmem hp)
    (fun idx j ↦ sum_degreeOf_origLazardBucket_le hne_P hdeg_P hcmd idx j)

/-- **Table 1 (Original, Lazard)**: `origLazardSet A` has the `(⌊(m + 1)² / 2⌋, 2d²)`-property. -/
theorem complexity_orig_lazard [IsDomain R] {m d : ℕ}
    {A : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (hmd : HasMDProperty A m d) :
    HasMDProperty (origLazardSet A) ((m + 1) ^ 2 / 2) (2 * d ^ 2) :=
  (complexity_orig_brownMcCallum hne hdeg hmd).mono
    (Nat.div_le_div_right (by nlinarith)) (le_refl _)

/-- **Table 1 (Original, McCallum)**: `origMcCallumSet A` has the
`(⌊(m + 1)² / 2⌋, 2d²)`-property. -/
theorem complexity_orig_mcCallum [IsDomain R] {m d : ℕ}
    {A : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (hmd : HasMDProperty A m d) :
    HasMDProperty (origMcCallumSet A) ((m + 1) ^ 2 / 2) (2 * d ^ 2) := by
  classical
  obtain ⟨P, _, hmem, hcmd⟩ := hasMDProperty_iff.mp hmd
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  have hcount : m * (m + 1) / 2 + (m + 1) / 2 = (m + 1) ^ 2 / 2 := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k) * (k + k + 1) / 2 = k * (2 * k + 1) := by
        rw [show (k + k) * (k + k + 1) = 2 * (k * (2 * k + 1)) by ring]; omega
      have h2 : (k + k + 1) / 2 = k := by omega
      have h3 : (k + k + 1) ^ 2 / 2 = 2 * k ^ 2 + 2 * k := by
        rw [show (k + k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega
      rw [h1, h2, h3]; ring
    · have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
        rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring]; omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h3 : (2 * k + 1 + 1) ^ 2 / 2 = 2 * (k + 1) ^ 2 := by
        rw [show (2 * k + 1 + 1) ^ 2 = 2 * (2 * (k + 1) ^ 2) by ring]; omega
      rw [h1, h2, h3]; ring
  let eTot : Fin ((m + 1) ^ 2 / 2) ≃ Fin (m * (m + 1) / 2) ⊕ Fin ((m + 1) / 2) :=
    (finCongr hcount.symm).trans finSumFinEquiv.symm
  let Q : Fin ((m + 1) ^ 2 / 2) → Finset (MvPolynomial (Fin n) R) := fun k ↦
    Sum.elim (origLazardBucket P) (pairNonLeadBucket P) (eTot k)
  refine hasMDProperty_of_cover Q ?_ ?_
  · intro p hp
    simp only [origMcCallumSet, Finset.mem_union] at hp
    rcases hp with (hcoeff | hdi) | hres
    · obtain ⟨f, hfA, hpf⟩ := Finset.mem_biUnion.mp hcoeff
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpf
      obtain ⟨r, hfr⟩ := (hmem f).mp hfA
      have hi_le : i ≤ (toPolyLast f).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases eq_or_lt_of_le hi_le with rfl | hlt
      · have hmemL : (toPolyLast f).leadingCoeff ∈ origLazardSet A :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ hfA)))
        obtain ⟨idx, hidx⟩ := mem_origLazardBucket_of_mem hmem hmemL
        exact ⟨eTot.symm (Sum.inl idx), by
          simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inl, Polynomial.leadingCoeff] using hidx⟩
      · obtain ⟨t, ht⟩ := mem_pairNonLeadBucket hfr hlt
        exact ⟨eTot.symm (Sum.inr t), by
          simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inr] using ht⟩
    · have hmemL : p ∈ origLazardSet A :=
        Finset.mem_union_left _ (Finset.mem_union_right _ hdi)
      obtain ⟨idx, hidx⟩ := mem_origLazardBucket_of_mem hmem hmemL
      exact ⟨eTot.symm (Sum.inl idx), by
        simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inl] using hidx⟩
    · have hmemL : p ∈ origLazardSet A := Finset.mem_union_right _ hres
      obtain ⟨idx, hidx⟩ := mem_origLazardBucket_of_mem hmem hmemL
      exact ⟨eTot.symm (Sum.inl idx), by
        simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inl] using hidx⟩
  · intro k j
    dsimp only [Q]
    cases hk : eTot k with
    | inl idx =>
      rw [Sum.elim_inl]
      exact sum_degreeOf_origLazardBucket_le hne_P hdeg_P hcmd idx j
    | inr t =>
      rw [Sum.elim_inr]
      exact sum_degreeOf_pairNonLeadBucket_le hne_P hcmd t j

/-- Shared Single-EC bucket family `Q1 : Fin m → Finset (MvPolynomial (Fin n) R)`: bucket `0` holds
`singleECHeadSet (P 0) E` and bucket `r > 0` holds `crossResSet (P 0) (P r)`. -/
private noncomputable def singleECBucket {m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (E : Finset (MvPolynomial (Fin (n + 1)) R)) (r : Fin m) :
    Finset (MvPolynomial (Fin n) R) :=
  if r.1 = 0 then singleECHeadSet (P ⟨0, hm⟩) E
  else crossResSet (P ⟨0, hm⟩) (P r)

private theorem sum_degreeOf_singleECBucket_le [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    {E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne_P : ∀ r, ∀ f ∈ P r, f ≠ 0) (hdeg_P : ∀ r, ∀ f ∈ P r, 0 < (toPolyLast f).natDegree)
    (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d) (hE : E ⊆ P ⟨0, hm⟩) (r : Fin m) (j : Fin n) :
    ∑ p ∈ singleECBucket hm P E r, p.degreeOf j ≤ 2 * d ^ 2 := by
  classical
  dsimp only [singleECBucket]
  split_ifs with hr0
  · exact sum_degreeOf_singleEC_head_bucket (hne_P ⟨0, hm⟩) (hdeg_P ⟨0, hm⟩) (hcmd ⟨0, hm⟩) hE j
  · exact sum_degreeOf_crossResSet_buckets (hne_P ⟨0, hm⟩) (hne_P r) (hcmd ⟨0, hm⟩) (hcmd r) j

private theorem mem_singleECBucket_of_mem {m : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    {P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R)}
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hE : E ⊆ P ⟨0, hm⟩)
    {p : MvPolynomial (Fin n) R} (hp : p ∈ singleECLazardSet A E) :
    ∃ r : Fin m, p ∈ singleECBucket hm P E r := by
  classical
  rcases Finset.mem_union.mp hp with hL | hC
  · refine ⟨⟨0, hm⟩, ?_⟩
    simp only [singleECBucket, singleECHeadSet, lcTcDiscSet, ↓reduceIte]
    simp only [origLazardSet, Finset.mem_union] at hL
    rcases hL with ((hlc | htc) | hdi) | hres
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hlc
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hE hf)))))
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp htc
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hE hf)))))
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hdi
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hE hf))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hres)
  · obtain ⟨⟨f, g⟩, hfg, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hprod, hne_fg⟩ := Finset.mem_filter.mp hfg
    obtain ⟨hfE, hgAE⟩ := Finset.mem_product.mp hprod
    obtain ⟨hgA, hgnotE⟩ := Finset.mem_sdiff.mp hgAE
    obtain ⟨r, hgr⟩ := (hmem g).mp hgA
    refine ⟨r, ?_⟩
    dsimp only [singleECBucket]
    split_ifs with hr0
    · have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
      rw [hr_eq] at hgr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f, g),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfE, Finset.mem_sdiff.mpr ⟨hgr, hgnotE⟩⟩,
          hne_fg⟩, rfl⟩)
    · exact Finset.mem_image.mpr ⟨(f, g),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hE hfE, hgr⟩, hne_fg⟩, rfl⟩

/-- Core Single EC Lazard/BM bound: when `E` is contained in bucket `P 0` of an `(m, d)`-partition
of `A` (`m ≥ 1`), `singleECLazardSet A E` has the `(m, 2d²)`-property. -/
theorem complexity_singleEC_sharp [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (singleECLazardSet A E) m (2 * d ^ 2) := by
  classical
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  exact hasMDProperty_of_cover (singleECBucket hm P E)
    (fun _ hp ↦ mem_singleECBucket_of_mem hm hmem hE hp)
    (fun r j ↦ sum_degreeOf_singleECBucket_le hm hne_P hdeg_P hcmd hE r j)

/-- **Table 1 (Single EC, Brown–McCallum)**: `singleECLazardSet A E` (which contains `P_{BM}^E`)
has the `(⌊(5m + 2) / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_singleEC_brownMcCallum [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (singleECLazardSet A E) ((5 * m + 2) / 4) (2 * d ^ 2) :=
  (complexity_singleEC_sharp hm hne hdeg P hmem hcmd hE).mono (by omega) (le_refl _)

/-- **Table 1 (Single EC, Lazard)**: `singleECLazardSet A E` has the
`(⌊(5m + 3) / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_singleEC_lazard [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (singleECLazardSet A E) ((5 * m + 3) / 4) (2 * d ^ 2) :=
  (complexity_singleEC_sharp hm hne hdeg P hmem hcmd hE).mono (by omega) (le_refl _)

/-- **Table 1 (Single EC, McCallum)**: `singleECMcCallumSet A E` has the
`(⌊(5m + 4) / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_singleEC_mcCallum [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (singleECMcCallumSet A E) ((5 * m + 4) / 4) (2 * d ^ 2) := by
  classical
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  let Q : Fin (m + 1) → Finset (MvPolynomial (Fin n) R) :=
    Fin.snoc (singleECBucket hm P E) (nonLeadSet (P ⟨0, hm⟩))
  have hmd_m1 : HasMDProperty (singleECMcCallumSet A E) (m + 1) (2 * d ^ 2) := by
    refine hasMDProperty_of_cover Q ?_ ?_
    · intro p hp
      simp only [singleECMcCallumSet, origMcCallumSet, Finset.mem_union] at hp
      rcases hp with ((hcoeff | hdi) | hres) | hcross
      · obtain ⟨f, hfE, hpf⟩ := Finset.mem_biUnion.mp hcoeff
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpf
        have hi_le : i ≤ (toPolyLast f).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases eq_or_lt_of_le hi_le with rfl | hlt
        · have hmemSL : (toPolyLast f).leadingCoeff ∈ singleECLazardSet A E :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hfE))))
          obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE hmemSL
          exact ⟨r.castSucc, by
            simpa only [Q, Fin.snoc_castSucc, Polynomial.leadingCoeff] using hr⟩
        · refine ⟨Fin.last m, ?_⟩
          simp only [Q, Fin.snoc_last, nonLeadSet]
          exact Finset.mem_biUnion.mpr ⟨f, hE hfE,
            Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt, rfl⟩⟩
      · have hmemSL : p ∈ singleECLazardSet A E :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hdi))
        obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE hmemSL
        exact ⟨r.castSucc, by simpa only [Q, Fin.snoc_castSucc] using hr⟩
      · have hmemSL : p ∈ singleECLazardSet A E :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hres)
        obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE hmemSL
        exact ⟨r.castSucc, by simpa only [Q, Fin.snoc_castSucc] using hr⟩
      · have hmemSL : p ∈ singleECLazardSet A E := Finset.mem_union_right _ hcross
        obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE hmemSL
        exact ⟨r.castSucc, by simpa only [Q, Fin.snoc_castSucc] using hr⟩
    · intro i j
      cases i using Fin.lastCases with
      | last =>
        simp only [Q, Fin.snoc_last]
        exact (sum_degreeOf_nonLeadingCoeffs_bucket (hne_P ⟨0, hm⟩) (hcmd ⟨0, hm⟩) j).trans
          (Nat.le_mul_of_pos_left _ (by norm_num))
      | cast r =>
        simp only [Q, Fin.snoc_castSucc]
        exact sum_degreeOf_singleECBucket_le hm hne_P hdeg_P hcmd hE r j
  exact hmd_m1.mono (by omega) (le_refl _)

/-- Core Multiple EC Lazard/BM bound: `multiECLazardSet A E` has the `(2m - 1, 2d²)`-property for
`m ≥ 1`. -/
theorem complexity_multiEC_sharp [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (multiECLazardSet A E) (2 * m - 1) (2 * d ^ 2) := by
  classical
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  have hcount : m + (m - 1) = 2 * m - 1 := by omega
  let eTot : Fin (2 * m - 1) ≃ Fin m ⊕ Fin (m - 1) :=
    (finCongr hcount.symm).trans finSumFinEquiv.symm
  let Q2 : Fin (m - 1) → Finset (MvPolynomial (Fin n) R) := fun s ↦
    lcTcDiscSet (P ⟨s.1 + 1, by omega⟩)
  let Q : Fin (2 * m - 1) → Finset (MvPolynomial (Fin n) R) := fun k ↦
    Sum.elim (singleECBucket hm P E) Q2 (eTot k)
  refine hasMDProperty_of_cover Q ?_ ?_
  · intro p hp
    simp only [multiECLazardSet, Finset.mem_union] at hp
    rcases hp with (((hlc | htc) | hdi) | hresE) | hcross
    · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hlc
      obtain ⟨r, hfr⟩ := (hmem f).mp hfA
      by_cases hr0 : r.1 = 0
      · refine ⟨eTot.symm (Sum.inl ⟨0, hm⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
          lcTcDiscSet, ↓reduceIte]
        have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
        rw [hr_eq] at hfr
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hfr))))
      · refine ⟨eTot.symm (Sum.inr ⟨r.1 - 1, by omega⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inr, Q2, lcTcDiscSet]
        have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
        rw [hr_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hfr))
    · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp htc
      obtain ⟨r, hfr⟩ := (hmem f).mp hfA
      by_cases hr0 : r.1 = 0
      · refine ⟨eTot.symm (Sum.inl ⟨0, hm⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
          lcTcDiscSet, ↓reduceIte]
        have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
        rw [hr_eq] at hfr
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfr))))
      · refine ⟨eTot.symm (Sum.inr ⟨r.1 - 1, by omega⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inr, Q2, lcTcDiscSet]
        have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
        rw [hr_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfr))
    · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hdi
      obtain ⟨r, hfr⟩ := (hmem f).mp hfA
      by_cases hr0 : r.1 = 0
      · refine ⟨eTot.symm (Sum.inl ⟨0, hm⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
          lcTcDiscSet, ↓reduceIte]
        have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
        rw [hr_eq] at hfr
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hfr)))
      · refine ⟨eTot.symm (Sum.inr ⟨r.1 - 1, by omega⟩), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inr, Q2, lcTcDiscSet]
        have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
        rw [hr_eq]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfr)
    · refine ⟨eTot.symm (Sum.inl ⟨0, hm⟩), ?_⟩
      simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
        ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hresE)
    · obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE (Finset.mem_union_right _ hcross)
      exact ⟨eTot.symm (Sum.inl r), by
        simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inl] using hr⟩
  · intro k j
    dsimp only [Q]
    cases hk : eTot k with
    | inl r =>
      rw [Sum.elim_inl]
      exact sum_degreeOf_singleECBucket_le hm hne_P hdeg_P hcmd hE r j
    | inr s =>
      dsimp only [Sum.elim_inr, Q2]
      exact sum_degreeOf_lc_tc_disc_bucket (hne_P _) (hdeg_P _) (hcmd _) j

/-- **Table 1 (Multiple EC, Brown–McCallum)**: `multiECLazardSet A E` (which contains
`\hat{P}_{BM}^E`) has the `(⌊(9m - 2) / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_multiEC_brownMcCallum [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (multiECLazardSet A E) ((9 * m - 2) / 4) (2 * d ^ 2) :=
  (complexity_multiEC_sharp hm hne hdeg P hmem hcmd hE).mono (by omega) (le_refl _)

/-- **Table 1 (Multiple EC, Lazard)**: `multiECLazardSet A E` has the
`(⌊(9m - 1) / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_multiEC_lazard [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (multiECLazardSet A E) ((9 * m - 1) / 4) (2 * d ^ 2) :=
  (complexity_multiEC_sharp hm hne hdeg P hmem hcmd hE).mono (by omega) (le_refl _)

/-- **Table 1 (Multiple EC, McCallum)**: `multiECMcCallumSet A E` has the
`(⌊11m / 4⌋, 2d²)`-property for `m ≥ 1`. -/
theorem complexity_multiEC_mcCallum [IsDomain R] {m d : ℕ} (hm : 1 ≤ m)
    {A E : Finset (MvPolynomial (Fin (n + 1)) R)}
    (hne : ∀ f ∈ A, f ≠ 0) (hdeg : ∀ f ∈ A, 0 < (toPolyLast f).natDegree)
    (P : Fin m → Finset (MvPolynomial (Fin (n + 1)) R))
    (hmem : ∀ f, f ∈ A ↔ ∃ r, f ∈ P r) (hcmd : ∀ r, combinedMaxDegree (P r) ≤ d)
    (hE : E ⊆ P ⟨0, hm⟩) :
    HasMDProperty (multiECMcCallumSet A E) (11 * m / 4) (2 * d ^ 2) := by
  classical
  have hne_P (r : Fin m) : ∀ f ∈ P r, f ≠ 0 := fun f hf ↦ hne f ((hmem f).mpr ⟨r, hf⟩)
  have hdeg_P (r : Fin m) : ∀ f ∈ P r, 0 < (toPolyLast f).natDegree := fun f hf ↦
    hdeg f ((hmem f).mpr ⟨r, hf⟩)
  -- `m` buckets for `singleECBucket`, `m - 1` for `lc/tc/disc(P r)` (`r ≥ 1`), plus `(m + 1) / 2`
  -- paired non-leading-coefficient buckets (`d² + d² = 2d²`). Total `2m - 1 + (m + 1)/2 ≤ 11m/4`.
  let Q2 : Fin (m - 1) → Finset (MvPolynomial (Fin n) R) := fun s ↦
    lcTcDiscSet (P ⟨s.1 + 1, by omega⟩)
  let e1 : Fin (m + (m - 1) + (m + 1) / 2) ≃ (Fin m ⊕ Fin (m - 1)) ⊕ Fin ((m + 1) / 2) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let Q : Fin (m + (m - 1) + (m + 1) / 2) → Finset (MvPolynomial (Fin n) R) := fun k ↦
    Sum.elim (Sum.elim (singleECBucket hm P E) Q2) (pairNonLeadBucket P) (e1 k)
  have hmd_raw :
      HasMDProperty (multiECMcCallumSet A E) (m + (m - 1) + (m + 1) / 2) (2 * d ^ 2) := by
    refine hasMDProperty_of_cover Q ?_ ?_
    · intro p hp
      simp only [multiECMcCallumSet, Finset.mem_union] at hp
      rcases hp with ((hcoeff | hdi) | hresE) | hcross
      · obtain ⟨f, hfA, hpf⟩ := Finset.mem_biUnion.mp hcoeff
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hpf
        obtain ⟨r, hfr⟩ := (hmem f).mp hfA
        have hi_le : i ≤ (toPolyLast f).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases eq_or_lt_of_le hi_le with rfl | hlt
        · by_cases hr0 : r.1 = 0
          · refine ⟨e1.symm (Sum.inl (Sum.inl ⟨0, hm⟩)), ?_⟩
            simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
              lcTcDiscSet, ↓reduceIte]
            have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
            rw [hr_eq] at hfr
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, hfr, rfl⟩))))
          · refine ⟨e1.symm (Sum.inl (Sum.inr ⟨r.1 - 1, by omega⟩)), ?_⟩
            simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Q2, lcTcDiscSet]
            have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
            rw [hr_eq]
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨f, hfr, rfl⟩))
        · obtain ⟨t, ht⟩ := mem_pairNonLeadBucket hfr hlt
          exact ⟨e1.symm (Sum.inr t), by
            simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inr] using ht⟩
      · obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hdi
        obtain ⟨r, hfr⟩ := (hmem f).mp hfA
        by_cases hr0 : r.1 = 0
        · refine ⟨e1.symm (Sum.inl (Sum.inl ⟨0, hm⟩)), ?_⟩
          simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
            lcTcDiscSet, ↓reduceIte]
          have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
          rw [hr_eq] at hfr
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hfr)))
        · refine ⟨e1.symm (Sum.inl (Sum.inr ⟨r.1 - 1, by omega⟩)), ?_⟩
          simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Q2, lcTcDiscSet]
          have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
          rw [hr_eq]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hfr)
      · refine ⟨e1.symm (Sum.inl (Sum.inl ⟨0, hm⟩)), ?_⟩
        simp only [Q, Equiv.apply_symm_apply, Sum.elim_inl, singleECBucket, singleECHeadSet,
          ↓reduceIte]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hresE)
      · obtain ⟨r, hr⟩ := mem_singleECBucket_of_mem hm hmem hE (Finset.mem_union_right _ hcross)
        exact ⟨e1.symm (Sum.inl (Sum.inl r)),
          by simpa only [Q, Equiv.apply_symm_apply, Sum.elim_inl] using hr⟩
    · intro k j
      dsimp only [Q]
      cases hk : e1 k with
      | inl lr =>
        cases lr with
        | inl r =>
          rw [Sum.elim_inl, Sum.elim_inl]
          exact sum_degreeOf_singleECBucket_le hm hne_P hdeg_P hcmd hE r j
        | inr s =>
          dsimp only [Sum.elim_inl, Sum.elim_inr, Q2]
          exact sum_degreeOf_lc_tc_disc_bucket (hne_P _) (hdeg_P _) (hcmd _) j
      | inr t =>
        rw [Sum.elim_inr]
        exact sum_degreeOf_pairNonLeadBucket_le hne_P hcmd t j
  exact hmd_raw.mono (by omega) (le_refl _)

end Table1Sets

end Papers.arxiv_2302_05813
