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

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.Polynomial.CyclicInvariants.Basic

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.TFAE

/-!
# Affine-Cyclic Polynomial Invariance over Integral Domains

This module develops the core polynomial-invariance theory from "The variation" of Haddad and
Helou (`arXiv:2303.12523v1`) in one variable `Z` over an arbitrary integral domain `R` (intended
to be specialized to `R = K[x₁, …, xₙ]`). Given `p ∈ R[X]`, we define the `R`-algebra
endomorphism `T(F) = F.comp p`, its invariant subalgebra `B = {F ∈ R[X] | T F = F}`, and the
non-constant invariants `C = B \ range C`.

## Main declarations

* `Papers.arxiv_2303_12523.varTransform`: the `R`-algebra endomorphism `F ↦ F.comp p`.
* `Papers.arxiv_2303_12523.invariantSubalgebra`: the invariant subalgebra `B = equalizer T id`.
* `Papers.arxiv_2303_12523.properInvariants`: the set `C = B \ Set.range Polynomial.C`.
* `Papers.arxiv_2303_12523.IsAlaGranville`, `Papers.arxiv_2303_12523.IsAdequateOfOrder`,
  `Papers.arxiv_2303_12523.IsAdequate`: affine involution and `m`-adequacy predicates.
* `Papers.arxiv_2303_12523.iterPoly`, `Papers.arxiv_2303_12523.invariantGenerator`:
  iterated polynomials `p_k = T^k X` and generating product `b = ∏ k < m, p_k`.
* `Papers.arxiv_2303_12523.mem_invariantSubalgebra_iff_exists_comp`: characterization of `B`
  as `R[b]` for `m`-adequate `p`.
* `Papers.arxiv_2303_12523.tfae_invariant_conditions`: equivalence of `C.Nonempty`, periodicity
  of `T`, and adequacy of `p` when `[CharZero R]`.

## Source correspondence

* `main.tex` (`arXiv:2303.12523v1`):
  - Equations (1)–(4), Section 1 (`Preparation`): `varTransform`, `invariantSubalgebra`,
    `properInvariants`, `IsAlaGranville`, `iterPoly`, `IsAdequateOfOrder`, `IsAdequate`.
  - Section 2 (`Remark`): `iterPoly_eq_of_isAdequateOfOrder`,
    `iterPoly_period_of_isAdequateOfOrder`, `varTransform_iterate_eq_id_of_isAdequateOfOrder`,
    `pairwise_isRelPrime_iterPoly`.
  - Section 3 (`Theorem`), `Lemma 1`: `iterPoly_dvd_sub_C_coeff_zero`,
    `mem_invariantSubalgebra_iff_exists_comp`, `invariantSubalgebra_eq_adjoin`,
    `invariantGeneratorEquiv`.
  - `Lemma 2`, `Lemma 3`, `Lemma 4`, `Complement`: `natDegree_varTransform`,
    `invariantSubalgebra_eq_bot_of_natDegree_ne_one`,
    `invariantGenerator_mem_properInvariants_of_iterate_eq_id`,
    `isAdequate_of_properInvariants_nonempty`, `tfae_invariant_conditions`.

## Formalization Notes

Lemma 3 and Complement (i)→(iii), (ii)→(iii) fail in positive characteristic (e.g., `p = X + 1`
over `𝔽_ℓ`), and Eq. (9) omits the leading coefficient `u` of `F`; see `Errata.lean` and
`README.md#formalization-notes`. Here `isAdequate_of_properInvariants_nonempty` and
`tfae_invariant_conditions` carry
the repaired `[CharZero R]` hypothesis, while `(i) ↔ (ii)` is proved in arbitrary characteristic.
-/

public section

namespace Papers.arxiv_2303_12523

open Polynomial

section Definitions

variable {R : Type*} [CommRing R]

/-- The `R`-algebra endomorphism `T : R[X] →ₐ[R] R[X]` mapping `F(Z)` to `F(p(Z))` (Eq. 1). -/
noncomputable def varTransform (p : R[X]) : R[X] →ₐ[R] R[X] :=
  Polynomial.aeval p

theorem varTransform_def (p : R[X]) : varTransform p = Polynomial.aeval p := by
  rfl

@[simp]
theorem varTransform_apply (p F : R[X]) : varTransform p F = F.comp p := by
  rw [varTransform_def, Polynomial.comp_eq_aeval]

theorem varTransform_X (p : R[X]) : varTransform p Polynomial.X = p := by
  simp

theorem varTransform_C (p : R[X]) (r : R) : varTransform p (Polynomial.C r) = Polynomial.C r := by
  simp

/-- The `R`-subalgebra `B = {F ∈ R[X] | T F = F}` of `T`-invariant polynomials (Eq. 2). -/
noncomputable def invariantSubalgebra (p : R[X]) : Subalgebra R R[X] :=
  AlgHom.equalizer (varTransform p) (AlgHom.id R R[X])

theorem invariantSubalgebra_def (p : R[X]) :
    invariantSubalgebra p = AlgHom.equalizer (varTransform p) (AlgHom.id R R[X]) := by
  rfl

@[simp]
theorem mem_invariantSubalgebra_iff (p F : R[X]) :
    F ∈ invariantSubalgebra p ↔ F.comp p = F := by
  simp [invariantSubalgebra_def, AlgHom.mem_equalizer]

/-- The set `C = B \ R` of non-constant `T`-invariant polynomials (Eq. 3). -/
noncomputable def properInvariants (p : R[X]) : Set R[X] :=
  (invariantSubalgebra p : Set R[X]) \ Set.range Polynomial.C

theorem properInvariants_def (p : R[X]) :
    properInvariants p = (invariantSubalgebra p : Set R[X]) \ Set.range Polynomial.C := by
  rfl

@[simp]
theorem mem_properInvariants_iff (p F : R[X]) :
    F ∈ properInvariants p ↔ F.comp p = F ∧ F ∉ Set.range Polynomial.C := by
  simp [properInvariants_def]

/-- A polynomial `p` is *à la Granville* if `p(Z) = -Z + r` for some `r ∈ R` (Eq. 4). -/
def IsAlaGranville (p : R[X]) : Prop :=
  ∃ r : R, p = -Polynomial.X + Polynomial.C r

theorem isAlaGranville_def (p : R[X]) :
    IsAlaGranville p ↔ ∃ r : R, p = -Polynomial.X + Polynomial.C r := by
  rfl

/-- The iterated polynomials `p_k = T^k Z` (`p_0 = Z`, `p_1 = p`). -/
noncomputable def iterPoly (p : R[X]) (k : ℕ) : R[X] :=
  (varTransform p)^[k] Polynomial.X

theorem iterPoly_def (p : R[X]) (k : ℕ) :
    iterPoly p k = (varTransform p)^[k] Polynomial.X := by
  rfl

@[simp]
theorem iterPoly_zero (p : R[X]) : iterPoly p 0 = Polynomial.X := by
  rw [iterPoly_def]; rfl

theorem iterPoly_one (p : R[X]) : iterPoly p 1 = p := by
  simp [iterPoly_def]

@[simp]
theorem iterPoly_succ (p : R[X]) (k : ℕ) :
    iterPoly p (k + 1) = (iterPoly p k).comp p := by
  rw [iterPoly_def, Function.iterate_succ_apply', varTransform_apply, iterPoly_def]

theorem varTransform_iterPoly (p : R[X]) (k : ℕ) :
    varTransform p (iterPoly p k) = iterPoly p (k + 1) := by
  simp

/-- The product `b = ∏ k ∈ Finset.range m, p_k` used in Theorem 3 and Lemma 4. -/
noncomputable def invariantGenerator (p : R[X]) (m : ℕ) : R[X] :=
  ∏ k ∈ Finset.range m, iterPoly p k

theorem invariantGenerator_def (p : R[X]) (m : ℕ) :
    invariantGenerator p m = ∏ k ∈ Finset.range m, iterPoly p k := by
  rfl

/-- A polynomial `p ∈ R[X]` is `m`-adequate (`m ≥ 1`): `1`-adequate means `p = X`, and for
`m > 1`, `p = C q * X + C r` where `q ∈ R` is a primitive `m`-th root of unity. -/
def IsAdequateOfOrder (p : R[X]) (m : ℕ) : Prop :=
  (m = 1 ∧ p = Polynomial.X) ∨
    (1 < m ∧ ∃ q r : R, IsPrimitiveRoot q m ∧ p = Polynomial.C q * Polynomial.X + Polynomial.C r)

theorem isAdequateOfOrder_def (p : R[X]) (m : ℕ) :
    IsAdequateOfOrder p m ↔
      (m = 1 ∧ p = Polynomial.X) ∨
        (1 < m ∧ ∃ q r : R, IsPrimitiveRoot q m ∧
          p = Polynomial.C q * Polynomial.X + Polynomial.C r) := by
  rfl

/-- A polynomial `p ∈ R[X]` is adequate if it is `m`-adequate for some `m ≥ 1`. -/
def IsAdequate (p : R[X]) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsAdequateOfOrder p m

theorem isAdequate_def (p : R[X]) :
    IsAdequate p ↔ ∃ m : ℕ, 1 ≤ m ∧ IsAdequateOfOrder p m := by
  rfl

end Definitions

section BasicProperties

variable {R : Type*} [CommRing R]

theorem IsAdequateOfOrder.pos {p : R[X]} {m : ℕ} (h : IsAdequateOfOrder p m) : 1 ≤ m := by
  rcases (isAdequateOfOrder_def p m).mp h with ⟨rfl, _⟩ | ⟨hm, _⟩
  · exact le_rfl
  · exact hm.le

theorem IsAdequateOfOrder.isAdequate {p : R[X]} {m : ℕ} (h : IsAdequateOfOrder p m) :
    IsAdequate p :=
  (isAdequate_def p).mpr ⟨m, h.pos, h⟩

@[simp]
theorem isAdequateOfOrder_one_iff {p : R[X]} :
    IsAdequateOfOrder p 1 ↔ p = Polynomial.X := by
  simp [isAdequateOfOrder_def]

theorem varTransform_iterate_apply (p F : R[X]) (k : ℕ) :
    (varTransform p)^[k] F = F.comp (iterPoly p k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', varTransform_apply, ih, iterPoly_succ, comp_assoc]

theorem varTransform_iterate_eq_id_iff {p : R[X]} {m : ℕ} :
    (varTransform p)^[m] = id ↔ iterPoly p m = Polynomial.X := by
  constructor
  · intro h
    simpa [iterPoly_def] using congrFun h Polynomial.X
  · intro h
    ext F
    rw [varTransform_iterate_apply, h, comp_X, id_eq]

theorem varTransform_sq_eq_id_of_isAlaGranville {p : R[X]} (hp : IsAlaGranville p) :
    (varTransform p)^[2] = id := by
  rcases (isAlaGranville_def p).mp hp with ⟨r, rfl⟩
  rw [varTransform_iterate_eq_id_iff]
  simp [iterPoly_succ]

theorem isAlaGranville_iff_isAdequateOfOrder_two [IsDomain R] (h2 : (2 : R) ≠ 0) {p : R[X]} :
    IsAlaGranville p ↔ IsAdequateOfOrder p 2 := by
  rw [isAlaGranville_def, isAdequateOfOrder_def]
  constructor
  · rintro ⟨r, rfl⟩
    refine Or.inr ⟨by decide, -1, r, ?_, ?_⟩
    · rw [IsPrimitiveRoot.iff (by decide)]
      refine ⟨by norm_num, fun l hl0 hl2 ↦ ?_⟩
      interval_cases l
      simp only [pow_one]
      intro hneg
      apply h2
      have : (2 : R) = 1 - (-1 : R) := by ring
      rw [this, hneg, sub_self]
    · rw [map_neg, map_one, neg_one_mul]
  · rintro (⟨h1, _⟩ | ⟨_, q, r, hq, rfl⟩)
    · omega
    · refine ⟨r, ?_⟩
      rw [hq.eq_neg_one_of_two_right, map_neg, map_one, neg_one_mul]

end BasicProperties

section RemarkTwo

variable {R : Type*} [CommRing R] [IsDomain R]

private lemma geomSum_eq_zero_of_isPrimitiveRoot {q : R} {m : ℕ}
    (hm : 1 < m) (hq : IsPrimitiveRoot q m) :
    ∑ i ∈ Finset.range m, q ^ i = 0 := by
  have hmul : (∑ i ∈ Finset.range m, q ^ i) * (q - 1) = q ^ m - 1 := geom_sum_mul q m
  rw [hq.pow_eq_one, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (hq.sub_one_ne_zero hm)

omit [IsDomain R] in
/-- Explicit formula for `iterPoly p k` when `p = C q * X + C r` (Section 2, Remark). -/
theorem iterPoly_eq_of_linear {q r : R} (k : ℕ) :
    iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) k =
      Polynomial.C (q ^ k) * Polynomial.X +
        Polynomial.C ((∑ i ∈ Finset.range k, q ^ i) * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterPoly_succ, ih]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← mul_assoc, ← map_mul, ← pow_succ, add_assoc, ← map_mul, ← map_add,
      Finset.sum_range_succ, add_mul, add_comm ((∑ i ∈ Finset.range k, q ^ i) * r)]

omit [IsDomain R] in
/-- Explicit formula for `iterPoly p k` when `p` is `m`-adequate (Section 2, Remark). -/
theorem iterPoly_eq_of_isAdequateOfOrder {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) (k : ℕ) :
    ∃ q r : R, IsPrimitiveRoot q m ∧ p = Polynomial.C q * Polynomial.X + Polynomial.C r ∧
      iterPoly p k = Polynomial.C (q ^ k) * Polynomial.X +
        Polynomial.C ((∑ i ∈ Finset.range k, q ^ i) * r) := by
  rcases (isAdequateOfOrder_def p m).mp hp with ⟨rfl, rfl⟩ | ⟨_, q, r, hq, rfl⟩
  · refine ⟨1, 0, IsPrimitiveRoot.one, by simp, ?_⟩
    have hiter : iterPoly (Polynomial.X : R[X]) k = Polynomial.X := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterPoly_succ, ih, comp_X]
    simp [hiter]
  · exact ⟨q, r, hq, rfl, iterPoly_eq_of_linear k⟩

/-- Periodicity `p_m = X` for an `m`-adequate polynomial (Section 2, Remark). -/
theorem iterPoly_period_of_isAdequateOfOrder {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) : iterPoly p m = Polynomial.X := by
  rcases (isAdequateOfOrder_def p m).mp hp with ⟨rfl, rfl⟩ | ⟨hm, q, r, hq, rfl⟩
  · simp
  · rw [iterPoly_eq_of_linear, hq.pow_eq_one, geomSum_eq_zero_of_isPrimitiveRoot hm hq]
    simp

/-- Periodicity `T^m = id` for an `m`-adequate polynomial (Section 2, Remark). -/
theorem varTransform_iterate_eq_id_of_isAdequateOfOrder {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) : (varTransform p)^[m] = id :=
  varTransform_iterate_eq_id_iff.mpr (iterPoly_period_of_isAdequateOfOrder hp)

omit [IsDomain R] in
private lemma linear_coeff_diff_ne_zero {q : R} {m i j : ℕ}
    (hq : IsPrimitiveRoot q m) (hi : i < j) (hj : j < m) :
    q ^ j * (∑ t ∈ Finset.range i, q ^ t) - q ^ i * (∑ t ∈ Finset.range j, q ^ t) ≠ 0 := by
  intro hzero
  have h1 : (q - 1) * (q ^ j * (∑ t ∈ Finset.range i, q ^ t) -
      q ^ i * (∑ t ∈ Finset.range j, q ^ t)) = q ^ i - q ^ j := by
    have hsi : (∑ t ∈ Finset.range i, q ^ t) * (q - 1) = q ^ i - 1 := geom_sum_mul q i
    have hsj : (∑ t ∈ Finset.range j, q ^ t) * (q - 1) = q ^ j - 1 := geom_sum_mul q j
    calc
      (q - 1) * (q ^ j * (∑ t ∈ Finset.range i, q ^ t) -
          q ^ i * (∑ t ∈ Finset.range j, q ^ t))
          = q ^ j * ((∑ t ∈ Finset.range i, q ^ t) * (q - 1)) -
              q ^ i * ((∑ t ∈ Finset.range j, q ^ t) * (q - 1)) := by ring
      _ = q ^ j * (q ^ i - 1) - q ^ i * (q ^ j - 1) := by rw [hsi, hsj]
      _ = q ^ i - q ^ j := by ring
  rw [hzero, mul_zero] at h1
  have hij : q ^ i = q ^ j := sub_eq_zero.mp h1.symm
  exact hi.ne (hq.pow_inj (lt_trans hi hj) hj hij)

/-- For `p(Z) = q Z + r` with `q` a primitive `m`-th root of unity, each `p_k` is irreducible in
`R[Z]`. -/
theorem irreducible_iterPoly_of_isPrimitiveRoot {q r : R} {m : ℕ}
    (hm : 0 < m) (hq : IsPrimitiveRoot q m) (k : ℕ) :
    Irreducible (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) k) := by
  rw [iterPoly_eq_of_linear]
  have hunit : IsUnit (q ^ k) := (hq.isUnit hm.ne').pow k
  exact Polynomial.irreducible_C_mul_X_add_C hunit.ne_zero hunit.isRelPrime_left

/-- When `r ≠ 0`, the polynomials `p_0, ..., p_{m-1}` are pairwise relatively prime in `R[Z]`
(Section 2, Remark). -/
theorem pairwise_isRelPrime_iterPoly {q r : R} {m : ℕ}
    (hm : 0 < m) (hq : IsPrimitiveRoot q m) (hr : r ≠ 0) :
    Pairwise (fun i j : Fin m ↦
      IsRelPrime (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i)
        (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) j)) := by
  suffices h : ∀ i j : ℕ, i < j → j < m →
      IsRelPrime (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i)
        (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) j) by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact h i.1 j.1 hlt j.2
    · exact (h j.1 i.1 hgt i.2).symm
  intro i j hij hjm d hdi hdj
  have hdiv : d ∣ Polynomial.C (q ^ j) *
      iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i -
      Polynomial.C (q ^ i) *
      iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) j :=
    dvd_sub (dvd_mul_of_dvd_right hdi _) (dvd_mul_of_dvd_right hdj _)
  have hcomb : Polynomial.C (q ^ j) *
      iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i -
      Polynomial.C (q ^ i) *
      iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) j =
      Polynomial.C ((q ^ j * (∑ t ∈ Finset.range i, q ^ t) -
        q ^ i * (∑ t ∈ Finset.range j, q ^ t)) * r) := by
    simp only [iterPoly_eq_of_linear, map_sub, map_mul, map_sum, map_pow]
    ring
  rw [hcomb] at hdiv
  have hc0 : (q ^ j * (∑ t ∈ Finset.range i, q ^ t) -
      q ^ i * (∑ t ∈ Finset.range j, q ^ t)) * r ≠ 0 :=
    mul_ne_zero (linear_coeff_diff_ne_zero hq hij hjm) hr
  have hddeg : d.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdiv (C_ne_zero.mpr hc0)
    rw [natDegree_C] at hle
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hddeg] at hdi ⊢
  have hcoeff1 : d.coeff 0 ∣
      (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i).coeff 1 := by
    rcases hdi with ⟨u, hu⟩
    refine ⟨u.coeff 1, ?_⟩
    have := congrArg (fun f : R[X] ↦ f.coeff 1) hu
    simpa [coeff_C_mul] using this
  rw [iterPoly_eq_of_linear, coeff_add, coeff_C_mul_X, coeff_C, ite_eq_right one_ne_zero,
    add_zero] at hcoeff1
  exact isUnit_C.mpr (isUnit_of_dvd_unit hcoeff1 ((hq.isUnit hm.ne').pow i))

end RemarkTwo

section TheoremThreeAndLemmaOne

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- **Lemma 1** (first statement): If `F ∈ B`, then each `p_k` (`k ≥ 0`) divides
`W = F(Z) - F(0)` in `R[Z]`. -/
theorem iterPoly_dvd_sub_C_coeff_zero {p F : R[X]} (hF : F ∈ invariantSubalgebra p) (k : ℕ) :
    iterPoly p k ∣ F - Polynomial.C (F.coeff 0) := by
  have hW_mem : F - Polynomial.C (F.coeff 0) ∈ invariantSubalgebra p :=
    (invariantSubalgebra p).sub_mem hF ((invariantSubalgebra p).algebraMap_mem (F.coeff 0))
  have hW_eval0 : (F - Polynomial.C (F.coeff 0)).eval 0 = 0 := by
    rw [eval_sub, eval_C, ← Polynomial.coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hW_eval0
  have hWU : Polynomial.X * U = F - Polynomial.C (F.coeff 0) := by
    simpa [sub_zero] using hU.symm
  have hiter_W : (varTransform p)^[k] (F - Polynomial.C (F.coeff 0)) =
      F - Polynomial.C (F.coeff 0) := by
    have hstep : ∀ n : ℕ, (varTransform p)^[n] (F - Polynomial.C (F.coeff 0)) =
        F - Polynomial.C (F.coeff 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, varTransform_apply]
        exact (mem_invariantSubalgebra_iff p _).mp hW_mem
    exact hstep k
  have hiter_mul : ∀ (A B : R[X]) (n : ℕ),
      (varTransform p)^[n] (A * B) = (varTransform p)^[n] A * (varTransform p)^[n] B := by
    intro A B n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_mul]
  rw [← hiter_W, ← hWU, hiter_mul, ← iterPoly_def]
  exact ⟨(varTransform p)^[k] U, rfl⟩

omit [IsDomain R] in
/-- The generating product `b = ∏ k < m, p_k` is `T`-invariant whenever `p_m = X`. -/
theorem invariantGenerator_mem_of_iterPoly_period {p : R[X]} {m : ℕ}
    (hm : iterPoly p m = Polynomial.X) :
    invariantGenerator p m ∈ invariantSubalgebra p := by
  rw [mem_invariantSubalgebra_iff, ← varTransform_apply, invariantGenerator_def, map_prod]
  rcases m with _ | n
  · simp
  · have hsucc := (Finset.prod_range_succ' (iterPoly p) n).symm
    calc
      ∏ k ∈ Finset.range (n + 1), varTransform p (iterPoly p k)
          = ∏ k ∈ Finset.range (n + 1), iterPoly p (k + 1) := by
              refine Finset.prod_congr rfl fun k _ ↦ ?_
              simp
      _ = (∏ k ∈ Finset.range n, iterPoly p (k + 1)) * iterPoly p (n + 1) :=
            Finset.prod_range_succ _ n
      _ = (∏ k ∈ Finset.range n, iterPoly p (k + 1)) * iterPoly p 0 := by
            rw [hm, iterPoly_zero]
      _ = ∏ k ∈ Finset.range (n + 1), iterPoly p k := hsucc

/-- If `p` is `m`-adequate, then the generating product `b` belongs to `B`. -/
theorem invariantGenerator_mem_invariantSubalgebra {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) :
    invariantGenerator p m ∈ invariantSubalgebra p :=
  invariantGenerator_mem_of_iterPoly_period (iterPoly_period_of_isAdequateOfOrder hp)

theorem natDegree_invariantGenerator_of_isAdequateOfOrder {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) :
    (invariantGenerator p m).natDegree = m := by
  have hk_deg : ∀ k : ℕ, (iterPoly p k).natDegree = 1 ∧ (iterPoly p k).leadingCoeff ≠ 0 := by
    intro k
    obtain ⟨q, r, hq, _, heq⟩ := iterPoly_eq_of_isAdequateOfOrder hp k
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hp.pos
    have hq0 : q ^ k ≠ 0 := ((hq.isUnit hm_ne).pow k).ne_zero
    rw [heq]
    have hdeg : (Polynomial.C (q ^ k) * Polynomial.X +
        Polynomial.C ((∑ i ∈ Finset.range k, q ^ i) * r)).natDegree = 1 := by
      rw [natDegree_add_C, natDegree_C_mul_X _ hq0]
    refine ⟨hdeg, ?_⟩
    rw [Polynomial.leadingCoeff, hdeg, coeff_add, coeff_C_mul_X, coeff_C,
      ite_eq_right one_ne_zero, add_zero]
    exact hq0
  have hne : ∀ k ∈ Finset.range m, iterPoly p k ≠ 0 := fun k _ h0 ↦ by
    have := (hk_deg k).2
    rw [h0, Polynomial.leadingCoeff_zero] at this
    exact this rfl
  rw [invariantGenerator_def, Polynomial.natDegree_prod _ _ hne]
  simp [fun k ↦ (hk_deg k).1]

private lemma linear_root_eval_ne_zero {q r : R} {m i t : ℕ}
    (hq : IsPrimitiveRoot q m) (hr : r ≠ 0) (hi : i < t) (ht : t < m) :
    (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) i).eval
      (-(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)) ≠ 0 := by
  intro hev
  rw [iterPoly_eq_of_linear] at hev
  simp only [eval_add, eval_mul, eval_C, eval_X] at hev
  have hmul : q ^ t * (q ^ i * (-(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)) +
      (∑ s ∈ Finset.range i, q ^ s) * r) = 0 := by
    rw [hev, mul_zero]
  have hpow : q ^ t * q ^ (m - t) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le ht.le, hq.pow_eq_one]
  have hstep : (q ^ t * (∑ s ∈ Finset.range i, q ^ s) -
      q ^ i * (∑ s ∈ Finset.range t, q ^ s)) * r = 0 := by
    calc
      (q ^ t * (∑ s ∈ Finset.range i, q ^ s) - q ^ i * (∑ s ∈ Finset.range t, q ^ s)) * r
          = q ^ t * (q ^ i * (-(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)) +
              (∑ s ∈ Finset.range i, q ^ s) * r) +
              (q ^ t * q ^ (m - t) - 1) * q ^ i * (∑ s ∈ Finset.range t, q ^ s) * r := by ring
      _ = 0 := by rw [hmul, hpow]; ring
  exact (mul_ne_zero (linear_coeff_diff_ne_zero hq hi ht) hr) hstep

omit [IsDomain R] in
private lemma linear_dvd_of_eval_root_eq_zero {q r : R} {m t : ℕ}
    (hq : IsPrimitiveRoot q m) (ht : t < m) {Q : R[X]}
    (hQ : Q.eval (-(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)) = 0) :
    iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) t ∣ Q := by
  set α := -(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)
  obtain ⟨U, hU⟩ := Polynomial.dvd_iff_isRoot.mpr hQ
  refine ⟨Polynomial.C (q ^ (m - t)) * U, ?_⟩
  have hpow : q ^ t * q ^ (m - t) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le ht.le, hq.pow_eq_one]
  have hfactor : iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) t *
      Polynomial.C (q ^ (m - t)) = Polynomial.X - Polynomial.C α := by
    rw [iterPoly_eq_of_linear]
    calc
      (Polynomial.C (q ^ t) * Polynomial.X +
          Polynomial.C ((∑ s ∈ Finset.range t, q ^ s) * r)) * Polynomial.C (q ^ (m - t))
          = Polynomial.C (q ^ t * q ^ (m - t)) * Polynomial.X +
              Polynomial.C (q ^ (m - t) * ((∑ s ∈ Finset.range t, q ^ s) * r)) := by
            rw [add_mul,
              mul_right_comm (Polynomial.C (q ^ t)) Polynomial.X (Polynomial.C (q ^ (m - t))),
              ← map_mul, ← map_mul, mul_comm ((∑ s ∈ Finset.range t, q ^ s) * r)]
      _ = Polynomial.X - Polynomial.C α := by
            rw [hpow, map_one, one_mul]
            simp only [α, neg_mul, map_neg, sub_neg_eq_add]
  calc
    Q = (Polynomial.X - Polynomial.C α) * U := hU
    _ = (iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) t *
          Polynomial.C (q ^ (m - t))) * U := by rw [hfactor]
    _ = iterPoly (Polynomial.C q * Polynomial.X + Polynomial.C r) t *
          (Polynomial.C (q ^ (m - t)) * U) := mul_assoc _ _ _

/-- **Lemma 1** (second statement): When `p` is `m`-adequate (`p = C q * X + C r` with `r ≠ 0`),
the generating product `b` divides `W = F(Z) - F(0)` in `R[Z]` for every `F ∈ B`. -/
theorem invariantGenerator_dvd_sub_C_coeff_zero {q r : R} {m : ℕ}
    (hq : IsPrimitiveRoot q m) (hr : r ≠ 0) {F : R[X]}
    (hF : F ∈ invariantSubalgebra (Polynomial.C q * Polynomial.X + Polynomial.C r)) :
    invariantGenerator (Polynomial.C q * Polynomial.X + Polynomial.C r) m ∣
      F - Polynomial.C (F.coeff 0) := by
  set p := Polynomial.C q * Polynomial.X + Polynomial.C r
  set W := F - Polynomial.C (F.coeff 0)
  have hprefix : ∀ t ≤ m, (∏ k ∈ Finset.range t, iterPoly p k) ∣ W := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨Q, hQ⟩ := ih (Nat.le_of_succ_le ht)
      have hpt : iterPoly p t ∣ W := iterPoly_dvd_sub_C_coeff_zero hF t
      set α := -(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)
      have hpt_eval : (iterPoly p t).eval α = 0 := by
        rw [iterPoly_eq_of_linear]
        simp only [eval_add, eval_mul, eval_C, eval_X, α]
        have hpow : q ^ t * q ^ (m - t) = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_of_succ_le ht).le, hq.pow_eq_one]
        calc
          q ^ t * (-(q ^ (m - t)) * ((∑ s ∈ Finset.range t, q ^ s) * r)) +
              (∑ s ∈ Finset.range t, q ^ s) * r
              = (-(q ^ t * q ^ (m - t)) + 1) * ((∑ s ∈ Finset.range t, q ^ s) * r) := by ring
          _ = 0 := by rw [hpow]; ring
      have hW_eval : W.eval α = 0 := by
        rcases hpt with ⟨U, hU⟩
        rw [hU, eval_mul, hpt_eval, zero_mul]
      have hprod_eval : (∏ k ∈ Finset.range t, iterPoly p k).eval α * Q.eval α = 0 := by
        simpa [hQ, eval_mul] using hW_eval
      have hprod_ne : (∏ k ∈ Finset.range t, iterPoly p k).eval α ≠ 0 := by
        rw [eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
        exact linear_root_eval_ne_zero hq hr (Finset.mem_range.mp hk) (Nat.lt_of_succ_le ht)
      have hQ_eval : Q.eval α = 0 := (mul_eq_zero.mp hprod_eval).resolve_left hprod_ne
      obtain ⟨Q', hQ'⟩ := linear_dvd_of_eval_root_eq_zero hq (Nat.lt_of_succ_le ht) hQ_eval
      refine ⟨Q', ?_⟩
      rw [Finset.prod_range_succ, mul_assoc, ← hQ', ← hQ]
  rw [invariantGenerator_def]
  exact hprefix m le_rfl

/-- **Theorem 3** (`B = R[b]`): For `m ≥ 1` and `m`-adequate `p`, a polynomial `F ∈ R[Z]` is
invariant under `T` if and only if `F = G(b)` for some `G ∈ R[Y]`. -/
theorem mem_invariantSubalgebra_iff_exists_comp {p : R[X]} {m : ℕ}
    (hp : IsAdequateOfOrder p m) (F : R[X]) :
    F ∈ invariantSubalgebra p ↔ ∃ G : R[X], G.comp (invariantGenerator p m) = F := by
  constructor
  · rcases (isAdequateOfOrder_def p m).mp hp with ⟨rfl, rfl⟩ | ⟨hm, q, r, hq, rfl⟩
    · intro _
      refine ⟨F, ?_⟩
      simp [invariantGenerator_def]
    · by_cases hr : r = 0
      · subst hr
        simp only [map_zero, add_zero]
        intro hF
        have hfix : F.comp (Polynomial.C q * Polynomial.X) = F :=
          (mem_invariantSubalgebra_iff _ _).mp hF
        obtain ⟨G₀, hG₀, _⟩ :=
          (Polynomial.comp_C_mul_X_eq_self_iff_existsUnique F (zero_lt_one.trans hm) hq).1 hfix
        set c : R := ∏ k ∈ Finset.range m, q ^ k
        have hcu : IsUnit c := Finset.prod_induction _ IsUnit
          (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun k _ ↦
            (hq.isUnit (zero_lt_one.trans hm).ne').pow k
        obtain ⟨cu, hcu_eq⟩ := hcu
        have hb_eq : invariantGenerator (Polynomial.C q * Polynomial.X) m =
            Polynomial.C c * Polynomial.X ^ m := by
          rw [invariantGenerator_def]
          have hiter : ∀ k ∈ Finset.range m,
              iterPoly (Polynomial.C q * Polynomial.X) k = Polynomial.C (q ^ k) * Polynomial.X := by
            intro k _
            have := iterPoly_eq_of_linear (q := q) (r := (0 : R)) k
            simpa using this
          calc
            ∏ k ∈ Finset.range m, iterPoly (Polynomial.C q * Polynomial.X) k
                = ∏ k ∈ Finset.range m, (Polynomial.C (q ^ k) * Polynomial.X) :=
                  Finset.prod_congr rfl hiter
            _ = (∏ k ∈ Finset.range m, Polynomial.C (q ^ k)) *
                  ∏ _k ∈ Finset.range m, Polynomial.X := Finset.prod_mul_distrib
            _ = Polynomial.C c * Polynomial.X ^ m := by
                  simp [c, map_prod]
        refine ⟨G₀.comp (Polynomial.C (cu⁻¹ : Rˣ).val * Polynomial.X), ?_⟩
        rw [hb_eq, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, ← hcu_eq,
          Units.inv_mul, map_one, one_mul, ← Polynomial.expand_eq_comp_X_pow, hG₀]
      · set p' := Polynomial.C q * Polynomial.X + Polynomial.C r
        have hp' : IsAdequateOfOrder p' m :=
          (isAdequateOfOrder_def p' m).mpr (Or.inr ⟨hm, q, r, hq, rfl⟩)
        have hb_mem : invariantGenerator p' m ∈ invariantSubalgebra p' :=
          invariantGenerator_mem_invariantSubalgebra hp'
        have hb_deg : (invariantGenerator p' m).natDegree = m :=
          natDegree_invariantGenerator_of_isAdequateOfOrder hp'
        have hb_ne : invariantGenerator p' m ≠ 0 := by
          intro h0
          rw [h0, natDegree_zero] at hb_deg
          omega
        intro hF
        induction hdeg : F.natDegree using Nat.strong_induction_on generalizing F with
        | _ d ih =>
          by_cases hd0 : d = 0
          · subst hd0
            refine ⟨Polynomial.C (F.coeff 0), ?_⟩
            rw [C_comp]
            exact (Polynomial.eq_C_of_natDegree_eq_zero hdeg).symm
          · have hF0 : F - Polynomial.C (F.coeff 0) ≠ 0 := by
              intro hsub
              have := congrArg Polynomial.natDegree (sub_eq_zero.mp hsub)
              rw [natDegree_C] at this
              exact hd0 (hdeg.symm.trans this)
            obtain ⟨V, hV⟩ := invariantGenerator_dvd_sub_C_coeff_zero hq hr hF
            have hV0 : V ≠ 0 := fun h0 ↦ by
              apply hF0
              rw [hV, h0, mul_zero]
            have hV_mem : V ∈ invariantSubalgebra p' := by
              rw [mem_invariantSubalgebra_iff]
              have hW : (F - Polynomial.C (F.coeff 0)).comp p' = F - Polynomial.C (F.coeff 0) :=
                (mem_invariantSubalgebra_iff p' _).mp
                  ((invariantSubalgebra p').sub_mem hF ((invariantSubalgebra p').algebraMap_mem _))
              have hb_fix : (invariantGenerator p' m).comp p' = invariantGenerator p' m :=
                (mem_invariantSubalgebra_iff p' _).mp hb_mem
              have hmul : invariantGenerator p' m * (V.comp p') = invariantGenerator p' m * V := by
                calc
                  invariantGenerator p' m * (V.comp p')
                      = (invariantGenerator p' m).comp p' * V.comp p' := by rw [hb_fix]
                  _ = (invariantGenerator p' m * V).comp p' := by rw [mul_comp]
                  _ = (F - Polynomial.C (F.coeff 0)).comp p' := by rw [← hV]
                  _ = F - Polynomial.C (F.coeff 0) := hW
                  _ = invariantGenerator p' m * V := hV
              exact mul_left_cancel₀ hb_ne hmul
            have hW_deg : (F - Polynomial.C (F.coeff 0)).natDegree = d := by
              rw [← hdeg]
              exact Polynomial.natDegree_sub_C
            have hV_lt : V.natDegree < d := by
              have hprod_deg : (invariantGenerator p' m * V).natDegree =
                  (invariantGenerator p' m).natDegree + V.natDegree :=
                Polynomial.natDegree_mul hb_ne hV0
              rw [← hV, hW_deg, hb_deg] at hprod_deg
              omega
            obtain ⟨G₁, hG₁⟩ := ih V.natDegree hV_lt V hV_mem rfl
            refine ⟨Polynomial.X * G₁ + Polynomial.C (F.coeff 0), ?_⟩
            rw [add_comp, mul_comp, X_comp, C_comp, hG₁, ← hV, sub_add_cancel]
  · rintro ⟨G, rfl⟩
    rw [mem_invariantSubalgebra_iff, comp_assoc,
      (mem_invariantSubalgebra_iff p _).mp (invariantGenerator_mem_invariantSubalgebra hp)]

/-- The invariant subalgebra `B` equals `R[b]` when `p` is `m`-adequate (`m ≥ 1`). -/
theorem invariantSubalgebra_eq_adjoin {p : R[X]} {m : ℕ} (hp : IsAdequateOfOrder p m) :
    invariantSubalgebra p = Algebra.adjoin R {invariantGenerator p m} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  ext F
  rw [mem_invariantSubalgebra_iff_exists_comp hp]
  simp [AlgHom.mem_range, ← Polynomial.comp_eq_aeval]

/-- The unique `R`-algebra isomorphism `R[Y] ≃ₐ[R] B` mapping `Y ↦ b` for `m`-adequate `p`. -/
noncomputable def invariantGeneratorEquiv {p : R[X]} {m : ℕ} (hp : IsAdequateOfOrder p m) :
    R[X] ≃ₐ[R] invariantSubalgebra p :=
  AlgEquiv.ofBijective
    ((Polynomial.aeval (invariantGenerator p m)).codRestrict (invariantSubalgebra p) fun G ↦
      (mem_invariantSubalgebra_iff_exists_comp hp _).mpr ⟨G, (Polynomial.comp_eq_aeval).symm⟩)
    ⟨fun G₁ G₂ h ↦ by
      have hcomp : (G₁ - G₂).comp (invariantGenerator p m) = 0 := by
        have hsub : G₁.comp (invariantGenerator p m) = G₂.comp (invariantGenerator p m) := by
          simpa [Polynomial.comp_eq_aeval] using congrArg Subtype.val h
        rw [sub_comp, hsub, sub_self]
      have hdeg0 : (G₁ - G₂).natDegree = 0 := by
        by_contra hne
        have hpos : 0 < (G₁ - G₂).natDegree := Nat.pos_of_ne_zero hne
        have hbpos : 0 < (invariantGenerator p m).natDegree := by
          rw [natDegree_invariantGenerator_of_isAdequateOfOrder hp]
          exact hp.pos
        have hmul := congrArg Polynomial.natDegree hcomp
        rw [Polynomial.natDegree_comp, natDegree_zero] at hmul
        exact (Nat.mul_pos hpos hbpos).ne' hmul
      have hc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      rw [hc, C_comp] at hcomp
      exact sub_eq_zero.mp (hc.trans hcomp),
    fun ⟨F, hF⟩ ↦ by
      obtain ⟨G, hG⟩ := (mem_invariantSubalgebra_iff_exists_comp hp F).mp hF
      exact ⟨G, Subtype.ext (by simpa [Polynomial.comp_eq_aeval] using hG)⟩⟩

@[simp]
theorem coe_invariantGeneratorEquiv {p : R[X]} {m : ℕ} (hp : IsAdequateOfOrder p m) (G : R[X]) :
    (invariantGeneratorEquiv hp G : R[X]) = G.comp (invariantGenerator p m) := by
  rw [invariantGeneratorEquiv]
  exact (Polynomial.comp_eq_aeval).symm

end TheoremThreeAndLemmaOne

section ComplementAndLemmas

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Lemma 2** (degree law): `d(TF) = d(F) * d(p)`. -/
theorem natDegree_varTransform (p F : R[X]) :
    (varTransform p F).natDegree = F.natDegree * p.natDegree := by
  rw [varTransform_apply, Polynomial.natDegree_comp]

/-- **Lemma 2**: If `d(p) ≠ 1`, then `B = R` (every `T`-invariant polynomial lies in `R`). -/
theorem invariantSubalgebra_eq_bot_of_natDegree_ne_one {p : R[X]} (hp : p.natDegree ≠ 1) :
    invariantSubalgebra p = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  have hcomp : F.comp p = F := (mem_invariantSubalgebra_iff p F).mp hF
  have hdeg : F.natDegree * p.natDegree = F.natDegree := by
    simpa [Polynomial.natDegree_comp] using congrArg Polynomial.natDegree hcomp
  have hF0 : F.natDegree = 0 := by
    by_contra hne
    have h1 : F.natDegree * p.natDegree = F.natDegree * 1 := by simpa using hdeg
    exact hp (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) h1)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hF0]
  exact Subalgebra.algebraMap_mem _ _

theorem properInvariants_eq_empty_of_natDegree_ne_one {p : R[X]} (hp : p.natDegree ≠ 1) :
    properInvariants p = ∅ := by
  ext F
  simp only [Set.mem_empty_iff_false, iff_false, mem_properInvariants_iff]
  rintro ⟨hF, hnot⟩
  have hmem : F ∈ (⊥ : Subalgebra R R[X]) := by
    rw [← invariantSubalgebra_eq_bot_of_natDegree_ne_one hp, mem_invariantSubalgebra_iff]
    exact hF
  exact hnot ((Algebra.mem_bot.mp hmem).imp fun r hr ↦ hr)

private lemma natDegree_eq_one_of_iterate_eq_id {p : R[X]} {m : ℕ} (hm : 0 < m)
    (hT : (varTransform p)^[m] = id) : p.natDegree = 1 := by
  have hpm : iterPoly p m = Polynomial.X := varTransform_iterate_eq_id_iff.mp hT
  have hdeg_iter : ∀ k : ℕ, (iterPoly p k).natDegree = p.natDegree ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterPoly_succ, Polynomial.natDegree_comp, ih, pow_succ]
  have hpow : p.natDegree ^ m = 1 := by
    have := congrArg Polynomial.natDegree hpm
    simpa [hdeg_iter m] using this
  rcases eq_or_ne p.natDegree 0 with h0 | hpos
  · rw [h0, zero_pow hm.ne'] at hpow
    exact absurd hpow zero_ne_one
  · by_contra hne1
    have hgt : 1 < p.natDegree := by omega
    have : 1 < p.natDegree ^ m := one_lt_pow₀ hgt hm.ne'
    omega

private lemma iterPoly_natDegree_of_iterate_eq_id {p : R[X]} {m : ℕ} (hm : 0 < m)
    (hT : (varTransform p)^[m] = id) (k : ℕ) : (iterPoly p k).natDegree = 1 := by
  have hp1 : p.natDegree = 1 := natDegree_eq_one_of_iterate_eq_id hm hT
  induction k with
  | zero => simp
  | succ k ih => rw [iterPoly_succ, Polynomial.natDegree_comp, ih, hp1, one_mul]

/-- **Lemma 4** (indexed product `b = ∏ k < m, p_k`): If `T^m = id` (`m ≥ 1`), then `b ∈ B`,
`d(b) ≥ 1`, and `b ∈ C` (arbitrary characteristic). -/
theorem invariantGenerator_mem_properInvariants_of_iterate_eq_id {p : R[X]} {m : ℕ}
    (hm : 0 < m) (hT : (varTransform p)^[m] = id) :
    invariantGenerator p m ∈ invariantSubalgebra p ∧ 1 ≤ (invariantGenerator p m).natDegree ∧
      invariantGenerator p m ∈ properInvariants p := by
  have hpm : iterPoly p m = Polynomial.X := varTransform_iterate_eq_id_iff.mp hT
  have hb_mem : invariantGenerator p m ∈ invariantSubalgebra p :=
    invariantGenerator_mem_of_iterPoly_period hpm
  have hne : ∀ k ∈ Finset.range m, iterPoly p k ≠ 0 := fun k _ h0 ↦ by
    have := iterPoly_natDegree_of_iterate_eq_id hm hT k
    rw [h0, natDegree_zero] at this
    exact one_ne_zero this.symm
  have hb_deg : (invariantGenerator p m).natDegree = m := by
    rw [invariantGenerator_def, Polynomial.natDegree_prod _ _ hne]
    simp [iterPoly_natDegree_of_iterate_eq_id hm hT]
  have hb_notC : invariantGenerator p m ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [natDegree_C, hb_deg] at this
    omega
  exact ⟨hb_mem, by rw [hb_deg]; exact hm, hb_mem, hb_notC⟩

/-- **Lemma 4** (set product `∏ g ∈ {p_k : 0 ≤ k < m}, g`): If `T^m = id` (`m ≥ 1`), then the
product of the distinct elements of `{p_k : 0 ≤ k < m}` is also `T`-invariant of degree `≥ 1`. -/
theorem setProd_iterPoly_mem_properInvariants_of_iterate_eq_id {p : R[X]} {m : ℕ}
    (hm : 0 < m) (hT : (varTransform p)^[m] = id) :
    let _inst := Classical.decEq R[X]
    let S : Finset R[X] := (Finset.range m).image (iterPoly p)
    (∏ g ∈ S, g) ∈ invariantSubalgebra p ∧ 1 ≤ (∏ g ∈ S, g).natDegree ∧
      (∏ g ∈ S, g) ∈ properInvariants p := by
  classical
  intro _inst S
  have hpm : iterPoly p m = Polynomial.X := varTransform_iterate_eq_id_iff.mp hT
  have hinj : Function.Injective (varTransform p) := by
    intro a b hab
    have hstep : ∀ n : ℕ, 1 ≤ n → (varTransform p)^[n] a = (varTransform p)^[n] b := by
      intro n hn
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hab]
    have hEq := hstep m hm
    simpa [hT] using hEq
  have hbij : Finset.image (varTransform p) S = S := by
    ext g
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨f, ⟨k, hk, rfl⟩, rfl⟩
      rw [varTransform_iterPoly]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
      · exact ⟨k + 1, hk1, rfl⟩
      · exact ⟨0, hm, by rw [← Nat.succ_eq_add_one, hk1, hpm, iterPoly_zero]⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · refine ⟨iterPoly p (m - 1), ⟨m - 1, Nat.sub_lt hm one_pos, rfl⟩, ?_⟩
        rw [varTransform_iterPoly, Nat.sub_add_cancel hm, hpm, iterPoly_zero]
      · refine ⟨iterPoly p (k - 1), ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hkpos one_pos) hk.le,
          rfl⟩, ?_⟩
        rw [varTransform_iterPoly, Nat.sub_add_cancel hkpos]
  have hinv_T : varTransform p (∏ g ∈ S, g) = ∏ g ∈ S, g := by
    have hprod : ∏ g ∈ Finset.image (varTransform p) S, g = ∏ g ∈ S, varTransform p g :=
      Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)
    rw [map_prod, ← hprod, hbij]
  have hb_mem : (∏ g ∈ S, g) ∈ invariantSubalgebra p := by
    rw [mem_invariantSubalgebra_iff, ← varTransform_apply]
    exact hinv_T
  have hne : ∀ g ∈ S, g ≠ 0 := by
    rintro g hg rfl
    simp only [S, Finset.mem_image, Finset.mem_range] at hg
    obtain ⟨k, _, hk⟩ := hg
    have := iterPoly_natDegree_of_iterate_eq_id hm hT k
    rw [hk, natDegree_zero] at this
    exact one_ne_zero this.symm
  have hdeg : (∏ g ∈ S, g).natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ hne]
    have hdeg1 : ∀ g ∈ S, g.natDegree = 1 := by
      intro g hg
      simp only [S, Finset.mem_image, Finset.mem_range] at hg
      obtain ⟨k, _, rfl⟩ := hg
      exact iterPoly_natDegree_of_iterate_eq_id hm hT k
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr
    ⟨iterPoly p 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩⟩
  have hb_notC : (∏ g ∈ S, g) ∉ Set.range Polynomial.C := by
    rintro ⟨c, hc⟩
    have := congrArg Polynomial.natDegree hc
    rw [natDegree_C, hdeg] at this
    omega
  exact ⟨hb_mem, by rw [hdeg]; exact hcard, hb_mem, hb_notC⟩

private lemma coeff_comp_linear_top_two {q r : R} {m : ℕ} (hm : 1 ≤ m) (F : R[X])
    (hFm : F.natDegree = m) :
    (F.comp (Polynomial.C q * Polynomial.X + Polynomial.C r)).coeff m = F.coeff m * q ^ m ∧
      (F.comp (Polynomial.C q * Polynomial.X + Polynomial.C r)).coeff (m - 1) =
        F.coeff m * ((m : R) * q ^ (m - 1) * r) + F.coeff (m - 1) * q ^ (m - 1) := by
  have hd1 : (Polynomial.C q * Polynomial.X + Polynomial.C r).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by
      rw [natDegree_C]
      exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (Nat.zero_le 1))
  have hdeg_term : ∀ (c : R) (i : ℕ),
      (Polynomial.C c * (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).natDegree ≤ i := by
    intro c i
    calc
      (Polynomial.C c * (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).natDegree
          ≤ (Polynomial.C c).natDegree +
              ((Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).natDegree :=
            natDegree_mul_le
      _ ≤ 0 + i * (Polynomial.C q * Polynomial.X + Polynomial.C r).natDegree := by
            rw [natDegree_C]
            exact add_le_add le_rfl natDegree_pow_le
      _ ≤ i := by nlinarith
  have hq_exp : ∀ k : ℕ, ((Polynomial.C q * Polynomial.X + Polynomial.C r) ^ k).coeff k = q ^ k :=
    fun k ↦ by
      rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
      · simp [mul_pow, ← map_pow]
      · intro i hi hik
        have hi_lt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
        have hdeg : ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i) *
            (k.choose i : R[X])).natDegree ≤ i := by
          calc
            ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i) *
                (k.choose i : R[X])).natDegree
                ≤ ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i)).natDegree +
                  ((k.choose i : R[X])).natDegree := natDegree_mul_le
            _ ≤ ((Polynomial.C q * Polynomial.X) ^ i).natDegree +
                  (Polynomial.C r ^ (k - i)).natDegree + 0 := by
                    gcongr
                    · exact natDegree_mul_le
                    · simp [natDegree_natCast]
            _ ≤ i * (Polynomial.C q * Polynomial.X).natDegree + 0 + 0 := by
                    gcongr
                    · exact natDegree_pow_le
                    · rw [← map_pow, natDegree_C]
            _ ≤ i := by
                    have : (Polynomial.C q * Polynomial.X).natDegree ≤ 1 :=
                      (natDegree_C_mul_le _ _).trans (by simp)
                    nlinarith
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hi_lt)
      · intro hnk
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnk
  have hq_pred : ∀ k : ℕ, 1 ≤ k →
      ((Polynomial.C q * Polynomial.X + Polynomial.C r) ^ k).coeff (k - 1) =
        (k : R) * q ^ (k - 1) * r := fun k hk ↦ by
    rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single (k - 1)]
    · have hsub : k - (k - 1) = 1 := by omega
      rw [hsub, pow_one, mul_pow, ← map_pow, Nat.choose_symm hk, Nat.choose_one_right]
      have hc : Polynomial.C (q ^ (k - 1)) * Polynomial.X ^ (k - 1) * Polynomial.C r *
          (k : R[X]) = Polynomial.C ((k : R) * q ^ (k - 1) * r) * Polynomial.X ^ (k - 1) := by
        rw [← map_natCast Polynomial.C k]
        rw [mul_right_comm (Polynomial.C (q ^ (k - 1))) (Polynomial.X ^ (k - 1)) (Polynomial.C r),
          mul_right_comm _ (Polynomial.X ^ (k - 1)) (Polynomial.C (k : R)), ← map_mul, ← map_mul]
        congr 2
        ring
      rw [hc]
      simp only [coeff_C_mul_X_pow, ↓reduceIte]
    · intro i hi hik
      rcases lt_or_gt_of_ne hik with hi_lt | hi_gt
      · have hdeg : ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i) *
            (k.choose i : R[X])).natDegree ≤ i := by
          calc
            ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i) *
                (k.choose i : R[X])).natDegree
                ≤ ((Polynomial.C q * Polynomial.X) ^ i * Polynomial.C r ^ (k - i)).natDegree +
                    ((k.choose i : R[X])).natDegree := natDegree_mul_le
            _ ≤ ((Polynomial.C q * Polynomial.X) ^ i).natDegree +
                  (Polynomial.C r ^ (k - i)).natDegree + 0 := by
                    gcongr
                    · exact natDegree_mul_le
                    · simp [natDegree_natCast]
            _ ≤ i * (Polynomial.C q * Polynomial.X).natDegree + 0 + 0 := by
                    gcongr
                    · exact natDegree_pow_le
                    · rw [← map_pow, natDegree_C]
            _ ≤ i := by
                    have : (Polynomial.C q * Polynomial.X).natDegree ≤ 1 :=
                      (natDegree_C_mul_le _ _).trans (by simp)
                    nlinarith
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
      · have hik_eq : i = k := by
          have := Finset.mem_range.mp hi
          omega
        subst hik_eq
        rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, mul_pow,
          ← map_pow, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
    · intro hnk
      exact absurd (Finset.mem_range.mpr (by omega)) hnk
  have hsum : F.comp (Polynomial.C q * Polynomial.X + Polynomial.C r) =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (F.coeff i) * (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i := by
    rw [Polynomial.comp_eq_aeval, aeval_eq_sum_range' (hFm ▸ Nat.lt_succ_self m), hFm]
    simp [Polynomial.smul_eq_C_mul]
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · rw [coeff_C_mul, hq_exp m]
    · intro i hi him
      have hi_lt : i < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) him
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_term _ i) hi_lt)
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem
  · rw [hsum, Polynomial.finsetSum_coeff]
    have hm_eq : m + 1 = (m - 1) + 1 + 1 := by omega
    have hm1 : m - 1 + 1 = m := by omega
    have hsplit : ∑ i ∈ Finset.range (m + 1),
        (Polynomial.C (F.coeff i) *
          (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).coeff (m - 1) =
        ∑ i ∈ Finset.range (m - 1),
          (Polynomial.C (F.coeff i) *
            (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).coeff (m - 1) +
        (Polynomial.C (F.coeff (m - 1)) *
            (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ (m - 1)).coeff (m - 1) +
        (Polynomial.C (F.coeff m) *
            (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ m).coeff (m - 1) := by
      rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ, hm1]
    rw [hsplit]
    have hlow : ∑ i ∈ Finset.range (m - 1),
        (Polynomial.C (F.coeff i) *
          (Polynomial.C q * Polynomial.X + Polynomial.C r) ^ i).coeff (m - 1) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hdeg_term _ i) (Finset.mem_range.mp hi))
    rw [hlow, zero_add, coeff_C_mul, coeff_C_mul, hq_exp (m - 1), hq_pred m hm]
    ring

/-- **Leading-coefficient identity (Eqs. 7, 8, and corrected Eq. 9)**: If `F ∈ C`, then
`p = C q * X + C r` where `q ^ d(F) = 1` and `q ^ (d(F) - 1) * (u * d(F) * r + v) = v`
(`u = F.leadingCoeff`, `v = F.coeff (d(F) - 1)`). -/
theorem linear_coeffs_of_mem_properInvariants {p F : R[X]} (hF : F ∈ properInvariants p) :
    1 ≤ F.natDegree ∧
      ∃ q r : R, p = Polynomial.C q * Polynomial.X + Polynomial.C r ∧ q ≠ 0 ∧
        q ^ F.natDegree = 1 ∧
        q ^ (F.natDegree - 1) * (F.leadingCoeff * (F.natDegree : R) * r +
          F.coeff (F.natDegree - 1)) = F.coeff (F.natDegree - 1) := by
  have hF_fix : F.comp p = F := (mem_properInvariants_iff p F).mp hF |>.1
  have hF_notC : F ∉ Set.range Polynomial.C := (mem_properInvariants_iff p F).mp hF |>.2
  have hp1 : p.natDegree = 1 := by
    by_contra hne
    have hempty := properInvariants_eq_empty_of_natDegree_ne_one hne
    rw [hempty] at hF
    exact hF
  have hm : 1 ≤ F.natDegree := by
    by_contra hm0
    have h0 : F.natDegree = 0 := by omega
    exact hF_notC ⟨F.coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩
  set q := p.coeff 1
  set r := p.coeff 0
  have hp_eq : p = Polynomial.C q * Polynomial.X + Polynomial.C r := by
    ext k
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      simp [r]
    · simp [q]
    · have hp_k : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp1 ▸ hk1)
      have hdeg : (Polynomial.C q * Polynomial.X + Polynomial.C r).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by
          rw [natDegree_C]
          exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (Nat.zero_le 1))
      rw [hp_k, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk1)]
  have hq0 : q ≠ 0 := by
    intro h0
    have hp_C : p = Polynomial.C r := by simpa [h0] using hp_eq
    have := congrArg Polynomial.natDegree hp_C
    rw [hp1, natDegree_C] at this
    exact one_ne_zero this
  rw [hp_eq] at hF_fix
  obtain ⟨htop, hpred⟩ := coeff_comp_linear_top_two hm F rfl
  have hqm : q ^ F.natDegree = 1 := by
    have hc : F.coeff F.natDegree * q ^ F.natDegree = F.coeff F.natDegree := by
      rw [← htop, hF_fix]
    have hlead : F.coeff F.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
        rw [h0, natDegree_zero] at hm
        omega)
    exact (mul_eq_left₀ hlead).mp hc
  have hpred' : q ^ (F.natDegree - 1) *
      (F.leadingCoeff * (F.natDegree : R) * r + F.coeff (F.natDegree - 1)) =
      F.coeff (F.natDegree - 1) := by
    have hc : (F.comp (Polynomial.C q * Polynomial.X + Polynomial.C r)).coeff (F.natDegree - 1) =
        F.coeff (F.natDegree - 1) := by rw [hF_fix]
    rw [hpred] at hc
    rw [Polynomial.leadingCoeff]
    calc
      q ^ (F.natDegree - 1) *
          (F.coeff F.natDegree * (F.natDegree : R) * r + F.coeff (F.natDegree - 1))
          = F.coeff F.natDegree * ((F.natDegree : R) * q ^ (F.natDegree - 1) * r) +
              F.coeff (F.natDegree - 1) * q ^ (F.natDegree - 1) := by ring
      _ = F.coeff (F.natDegree - 1) := hc
  exact ⟨hm, q, r, hp_eq, hq0, hqm, hpred'⟩

/-- **Unconditional `(i) ↔ (ii)` of Complement**: Over any integral domain `R` (any
characteristic), `C` is nonempty if and only if `T^m = id` for some `m ≥ 1`. -/
theorem properInvariants_nonempty_iff_exists_iterate_eq_id {p : R[X]} :
    (properInvariants p).Nonempty ↔ ∃ m : ℕ, 1 ≤ m ∧ (varTransform p)^[m] = id := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨hm, q, r, hp_eq, _, hqm, hpred⟩ := linear_coeffs_of_mem_properInvariants hF
    have hq_fin : IsOfFinOrder q :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨F.natDegree, hm, hqm⟩
    set d := orderOf q
    have hd_pos : 0 < d := orderOf_pos_iff.mpr hq_fin
    have hqd : IsPrimitiveRoot q d := IsPrimitiveRoot.orderOf q
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hd_pos.ne') with hd1 | hd_gt
    · have hqd1 : IsPrimitiveRoot q 1 := hd1 ▸ hqd
      have hq1 : q = 1 := IsPrimitiveRoot.one_right_iff.mp hqd1
      subst hq1
      have hp_eq' : p = Polynomial.C 1 * Polynomial.X + Polynomial.C r := hp_eq
      obtain ⟨c, hc⟩ := CharP.exists R
      rcases CharP.char_is_prime_or_zero R c with hc_prime | rfl
      · refine ⟨c, hc_prime.one_lt.le, ?_⟩
        rw [varTransform_iterate_eq_id_iff, hp_eq', iterPoly_eq_of_linear]
        have hsum : (∑ _i ∈ Finset.range c, (1 : R)) = (c : R) := by simp
        simp [hsum, CharP.cast_eq_zero]
      · have hchar : CharZero R := CharP.charP_to_charZero R
        have hr0 : r = 0 := by
          simp only [one_pow, one_mul] at hpred
          have hzero : F.leadingCoeff * (F.natDegree : R) * r = 0 := add_eq_right.mp hpred
          have hlead : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
            rw [h0, natDegree_zero] at hm; omega)
          have hm0 : (F.natDegree : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
          exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hlead hm0)
        refine ⟨1, le_rfl, ?_⟩
        rw [varTransform_iterate_eq_id_iff, hp_eq', hr0]
        simp
    · refine ⟨d, hd_pos, varTransform_iterate_eq_id_of_isAdequateOfOrder ?_⟩
      exact (isAdequateOfOrder_def p d).mpr (Or.inr ⟨hd_gt, q, r, hqd, hp_eq⟩)
  · rintro ⟨m, hm, hT⟩
    obtain ⟨_, _, hb⟩ := invariantGenerator_mem_properInvariants_of_iterate_eq_id hm hT
    exact ⟨invariantGenerator p m, hb⟩

/-- **Lemma 3 (repaired with `[CharZero R]`)**: If `C` is nonempty and `char(R) = 0`, then `p` is
adequate. -/
theorem isAdequate_of_properInvariants_nonempty [CharZero R] {p : R[X]}
    (hC : (properInvariants p).Nonempty) : IsAdequate p := by
  obtain ⟨F, hF⟩ := hC
  obtain ⟨hm, q, r, hp_eq, _, hqm, hpred⟩ := linear_coeffs_of_mem_properInvariants hF
  have hq_fin : IsOfFinOrder q :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨F.natDegree, hm, hqm⟩
  set d := orderOf q
  have hd_pos : 0 < d := orderOf_pos_iff.mpr hq_fin
  have hqd : IsPrimitiveRoot q d := IsPrimitiveRoot.orderOf q
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hd_pos.ne') with hd1 | hd_gt
  · have hqd1 : IsPrimitiveRoot q 1 := hd1 ▸ hqd
    have hq1 : q = 1 := IsPrimitiveRoot.one_right_iff.mp hqd1
    subst hq1
    have hr0 : r = 0 := by
      simp only [one_pow, one_mul] at hpred
      have hzero : F.leadingCoeff * (F.natDegree : R) * r = 0 := add_eq_right.mp hpred
      have hlead : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
        rw [h0, natDegree_zero] at hm; omega)
      have hm0 : (F.natDegree : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hlead hm0)
    refine ⟨1, le_rfl, (isAdequateOfOrder_def p 1).mpr (Or.inl ⟨rfl, ?_⟩)⟩
    simpa [hr0] using hp_eq
  · exact ⟨d, hd_pos, (isAdequateOfOrder_def p d).mpr (Or.inr ⟨hd_gt, q, r, hqd, hp_eq⟩)⟩

/-- **Complement (repaired with `[CharZero R]`)**: When `char(R) = 0`, the three conditions
(i) `C ≠ ∅`, (ii) `∃ m ≥ 1, T^m = id`, and (iii) `p` is adequate are equivalent. -/
theorem tfae_invariant_conditions [CharZero R] (p : R[X]) :
    List.TFAE
      [ (properInvariants p).Nonempty
      , ∃ m : ℕ, 1 ≤ m ∧ (varTransform p)^[m] = id
      , IsAdequate p
      ] := by
  tfae_have 1 ↔ 2 := properInvariants_nonempty_iff_exists_iterate_eq_id
  tfae_have 1 → 3 := isAdequate_of_properInvariants_nonempty
  tfae_have 3 → 2 := by
    rintro ⟨m, hm, hp⟩
    exact ⟨m, hm, varTransform_iterate_eq_id_of_isAdequateOfOrder hp⟩
  tfae_finish

end ComplementAndLemmas

end Papers.arxiv_2303_12523
