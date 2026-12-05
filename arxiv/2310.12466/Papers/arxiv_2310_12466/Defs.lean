module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rajagopal, P. Vanchinathan, "Higher
   Level Completeness for Permutation Polynomials", arXiv:2310.12466,
   https://arxiv.org/abs/2310.12466. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.CompletePermutation
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Additive and Multiplicative Permutation Polynomial Families and Middle Subfields

This module defines the base parameter, the additive and multiplicative permutation polynomial
families, their evaluation formulas, degree and non-affinity bounds, permutation cycle
structures, and the middle-subfield predicate for finite field extensions $L / K$, formalizing
the foundational constructions of Rajagopal and Vanchinathan (`arXiv:2310.12466`) in Lean with
standard axioms.

1. **Extension parameter (`mParam`)**: for a field extension $L / K$ of degree $n = [L : K]$
   with $q = |K|$, $m = \sum_{i = 1}^{n - 1} q^i$. When $n = 1$, $m = 0$; when $L$ is finite and
   $n \ge 2$, $m > 0$; $(m + 1)(q - 1) = |L| - 1$; and $q \mid m$ as well as
   $\mathrm{char}(K) \mid m$, so $(m : L) = 0$.
2. **Polynomial families (`addPoly`, `mulPoly`)**: for $c \in K$,
   $f_{c+}(X) = X + c \sum_{j = 1}^m X^{j(q - 1)}$ and
   $f_{c*}(X) = X + c X \sum_{j = 1}^m X^{j(q - 1)}$ in $L[X]$, satisfying the algebraic
   relation $X (f_{c+}(X) - X + 1) = f_{c*}(X)$, exact piecewise evaluations on $K$ and
   $L \setminus K$, exact degrees $|L| - q$ and $|L| - q + 1$ when $n \ge 2$ and $c \ne 0$, and
   non-affinity over $L$.
3. **Permutation property and cycle structure**: $f_{c+}$ permutes $L$ for all $c \in K$, and
   $f_{c*}$ permutes $L$ for all $c \in K \setminus \{1\}$. For $n \ge 2$, $f_{c+}$ ($c \ne 0$)
   induces a permutation of order $\mathrm{char}(L)$ fixing $K$ pointwise ($q$ fixed points), and
   $f_{c*}$ ($c \ne 1$) induces a permutation whose order equals the multiplicative order of
   $1 - c$ in $K^\times$.
4. **Middle subfields (`IsMiddleSubfield`)**: an intermediate field $E$ of $L / F$ satisfying
   $E \ne \perp$ and $E \ne \top$. Over a finite field $L$, this is equivalent to
   $1 < [E : F] < [L : F]$, and middle subfields exist if and only if $[L : F] > 1$ is
   composite.

## Main declarations

- `Papers.arxiv_2310_12466.mParam`, `Papers.arxiv_2310_12466.mParam_def`,
  `Papers.arxiv_2310_12466.mParam_eq_zero_of_finrank_eq_one`,
  `Papers.arxiv_2310_12466.mParam_pos`,
  `Papers.arxiv_2310_12466.mParam_add_one_mul_card_sub_one`,
  `Papers.arxiv_2310_12466.mParam_add_one_ne_card_sub_one_example`,
  `Papers.arxiv_2310_12466.card_dvd_mParam`,
  `Papers.arxiv_2310_12466.ringChar_dvd_mParam`,
  `Papers.arxiv_2310_12466.natCast_mParam_eq_zero`: extension parameter and divisibility laws.
- `Papers.arxiv_2310_12466.addPoly`, `Papers.arxiv_2310_12466.mulPoly`,
  `Papers.arxiv_2310_12466.addPoly_def`, `Papers.arxiv_2310_12466.mulPoly_def`,
  `Papers.arxiv_2310_12466.addPoly_zero`, `Papers.arxiv_2310_12466.mulPoly_zero`,
  `Papers.arxiv_2310_12466.X_mul_addPoly_sub_X_add_one`: additive and multiplicative families.
- `Papers.arxiv_2310_12466.eval_addPoly_mem`, `Papers.arxiv_2310_12466.eval_addPoly_notMem`,
  `Papers.arxiv_2310_12466.eval_addPoly_ite`, `Papers.arxiv_2310_12466.eval_mulPoly_mem`,
  `Papers.arxiv_2310_12466.eval_mulPoly_notMem`, `Papers.arxiv_2310_12466.eval_mulPoly_ite`,
  `Papers.arxiv_2310_12466.natDegree_addPoly`, `Papers.arxiv_2310_12466.natDegree_mulPoly`,
  `Papers.arxiv_2310_12466.not_eval_eq_affine_addPoly`: piecewise evaluation, degrees, and
  non-affinity.
- `Papers.arxiv_2310_12466.addPoly_isPermutation`,
  `Papers.arxiv_2310_12466.mulPoly_isPermutation`,
  `Papers.arxiv_2310_12466.addPoly_iterate_eval`,
  `Papers.arxiv_2310_12466.orderOf_addPoly_toEquiv`,
  `Papers.arxiv_2310_12466.natCard_fixedPoints_addPoly`,
  `Papers.arxiv_2310_12466.mulPoly_iterate_eval`,
  `Papers.arxiv_2310_12466.orderOf_mulPoly_toEquiv`: permutation criteria and cycle structure.
- `Papers.arxiv_2310_12466.IsMiddleSubfield`,
  `Papers.arxiv_2310_12466.isMiddleSubfield_def`,
  `Papers.arxiv_2310_12466.isMiddleSubfield_iff`,
  `Papers.arxiv_2310_12466.isMiddleSubfield_iff_finrank`,
  `Papers.arxiv_2310_12466.exists_isMiddleSubfield_iff_composite`: middle subfields.

## Source correspondence

- `main.tex` (`arXiv:2310.12466`, Section 2):
  - Parameter $m = q + q^2 + \cdots + q^{n - 1}$: `mParam`, `mParam_add_one_mul_card_sub_one`,
    `mParam_add_one_ne_card_sub_one_example`, `card_dvd_mParam`, `ringChar_dvd_mParam`,
    `natCast_mParam_eq_zero`.
  - `\label{addpp}`: `addPoly`, `eval_addPoly_mem`, `eval_addPoly_notMem`,
    `addPoly_isPermutation`, `orderOf_addPoly_toEquiv`, `natCard_fixedPoints_addPoly`.
  - `\label{multpp}`: `mulPoly`, `eval_mulPoly_mem`, `eval_mulPoly_notMem`,
    `mulPoly_isPermutation`, `orderOf_mulPoly_toEquiv`.
  - Identity $x(f_{c+}(x) - x + 1) = f_{c*}(x)$ (`\label{groupstructure}`, part (iii)):
    `X_mul_addPoly_sub_X_add_one`.
  - Middle subfields (`main.tex`, Section 2): `IsMiddleSubfield`,
    `isMiddleSubfield_iff_finrank`, `exists_isMiddleSubfield_iff_composite`.

## Formalization Notes

- `main.tex`, Section 2, line 132: prints `$m + 1 = q^n - 1$`, omitting the factor $(q - 1)$
  used in line 164's `(m + 1)(q - 1) = q^n - 1`. Formalized via the true identity
  `mParam_add_one_mul_card_sub_one` and refuted over $\mathbb{F}_{25} / \mathbb{F}_5$ in
  `mParam_add_one_ne_card_sub_one_example`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2310_12466

/-! ### 1. The Extension Parameter `mParam` -/

section MParam

/-- For an extension $L / K$, the geometric-sum parameter $m = \sum_{i = 1}^{[L : K] - 1} |K|^i$.
-/
noncomputable def mParam (K L : Type*) [Field K] [AddCommMonoid L] [Module K L] : ℕ :=
  ∑ i ∈ Finset.Ico 1 (Module.finrank K L), Nat.card K ^ i

/-- Definitional unfolding of `mParam`. -/
theorem mParam_def (K L : Type*) [Field K] [AddCommMonoid L] [Module K L] :
    mParam K L = ∑ i ∈ Finset.Ico 1 (Module.finrank K L), Nat.card K ^ i :=
  rfl

/-- When `[L : K] = 1`, the parameter `mParam K L` is `0`. -/
theorem mParam_eq_zero_of_finrank_eq_one {K L : Type*} [Field K] [AddCommMonoid L] [Module K L]
    (h : Module.finrank K L = 1) : mParam K L = 0 := by
  simp [mParam, h]

/-- For a finite extension $L / K$ of degree at least $2$, `mParam K L` is positive. -/
theorem mParam_pos {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (h : 2 ≤ Module.finrank K L) : 0 < mParam K L := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hmem : 1 ∈ Finset.Ico 1 (Module.finrank K L) := Finset.mem_Ico.mpr ⟨le_rfl, h⟩
  calc
    0 < Nat.card K ^ 1 := pow_pos Nat.card_pos 1
    _ ≤ ∑ i ∈ Finset.Ico 1 (Module.finrank K L), Nat.card K ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    _ = mParam K L := rfl

/-- Geometric-sum identity $(m + 1)(|K| - 1) = |L| - 1$ for finite field extensions $L / K$. -/
theorem mParam_add_one_mul_card_sub_one {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] :
    (mParam K L + 1) * (Nat.card K - 1) = Nat.card L - 1 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hK1 : 1 ≤ Nat.card K := Finite.card_pos
  have hL1 : 1 ≤ Nat.card L := Finite.card_pos
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hsum : ∑ i ∈ Finset.range (Module.finrank K L), (Nat.card K : ℤ) ^ i =
      ((mParam K L + 1 : ℕ) : ℤ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hpos, pow_zero]
    push_cast [mParam]
    ring
  have hgeom := geom_sum_mul (Nat.card K : ℤ) (Module.finrank K L)
  rw [hsum] at hgeom
  have hcard : (Nat.card K : ℤ) ^ Module.finrank K L = (Nat.card L : ℤ) := by
    exact_mod_cast (Module.natCard_eq_pow_finrank (K := K) (V := L)).symm
  rw [hcard] at hgeom
  zify [hK1, hL1]
  exact hgeom

/-- The cardinality of $K$ divides `mParam K L`. -/
theorem card_dvd_mParam {K L : Type*} [Field K] [AddCommMonoid L] [Module K L] :
    Nat.card K ∣ mParam K L := by
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  exact dvd_pow_self (Nat.card K) (by omega)

/-- The characteristic of $K$ divides `mParam K L`. -/
theorem ringChar_dvd_mParam {K L : Type*} [Field K] [AddCommMonoid L] [Module K L] :
    ringChar K ∣ mParam K L := by
  refine dvd_trans ?_ card_dvd_mParam
  by_cases hK : Finite K
  · let _ := Fintype.ofFinite K
    rw [← ringChar.spec, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  · rw [not_finite_iff_infinite] at hK
    rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _

/-- Casting `mParam K L` to $L$ yields `0`. -/
@[simp]
theorem natCast_mParam_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L] :
    (mParam K L : L) = 0 := by
  have hm : (mParam K L : K) = 0 := (ringChar.spec K (mParam K L)).mpr ringChar_dvd_mParam
  have halg : (mParam K L : L) = algebraMap K L (mParam K L : K) := by simp
  rw [halg, hm, map_zero]

private lemma mParam_mul_card_sub_one {K L : Type*} [Field K] [Field L] [Finite L]
    [Algebra K L] :
    mParam K L * (Nat.card K - 1) = Nat.card L - Nat.card K := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hgeom := mParam_add_one_mul_card_sub_one (K := K) (L := L)
  rw [add_mul, one_mul] at hgeom
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hle : Nat.card K ≤ Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
    exact Nat.le_self_pow hpos.ne' (Nat.card K)
  have hK1 : 1 ≤ Nat.card K := Finite.card_pos
  omega

private lemma card_le_mParam {K L : Type*} [Field K] [AddCommMonoid L] [Module K L]
    (h : 2 ≤ Module.finrank K L) : Nat.card K ≤ mParam K L := by
  have hmem : 1 ∈ Finset.Ico 1 (Module.finrank K L) := Finset.mem_Ico.mpr ⟨le_rfl, h⟩
  calc
    Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
    _ ≤ ∑ i ∈ Finset.Ico 1 (Module.finrank K L), Nat.card K ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    _ = mParam K L := rfl

end MParam

section MParamCounterexample

local instance instFactPrimeFiveDefs : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample to the printed note `$m + 1 = q^n - 1$` in `main.tex:132` (corrected at
`main.tex:164` to $(m + 1)(q - 1) = q^n - 1$): over $\mathbb{F}_{25} / \mathbb{F}_5$,
$m + 1 = 6 \ne 24 = |\mathbb{F}_{25}| - 1$. -/
theorem mParam_add_one_ne_card_sub_one_example :
    mParam (ZMod 5) (GaloisField 5 2) + 1 ≠ Nat.card (GaloisField 5 2) - 1 := by
  have hcard : Nat.card (GaloisField 5 2) = 25 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5) (V := GaloisField 5 2),
      Nat.card_zmod, GaloisField.finrank 5 two_ne_zero]
    norm_num
  rw [mParam_def, GaloisField.finrank 5 two_ne_zero, Nat.card_zmod, hcard]
  have hm : ∑ i ∈ Finset.Ico 1 2, 5 ^ i = 5 := by norm_num
  rw [hm]
  decide

end MParamCounterexample

/-! ### 2. The Polynomial Families `addPoly` and `mulPoly` -/

section PolyDefs

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The additive-family permutation polynomial
$f_{c+}(X) = X + c \sum_{j = 1}^m X^{j(|K| - 1)} \in L[X]$ attached to $c \in K$. -/
noncomputable def addPoly (c : K) : L[X] :=
  X + C (algebraMap K L c) * ∑ j ∈ Finset.Icc 1 (mParam K L), X ^ (j * (Nat.card K - 1))

/-- Definitional unfolding of `addPoly`. -/
theorem addPoly_def (c : K) :
    addPoly K L c =
      X + C (algebraMap K L c) * ∑ j ∈ Finset.Icc 1 (mParam K L), X ^ (j * (Nat.card K - 1)) :=
  rfl

/-- The multiplicative-family permutation polynomial
$f_{c*}(X) = X + c X \sum_{j = 1}^m X^{j(|K| - 1)} \in L[X]$ attached to $c \in K$. -/
noncomputable def mulPoly (c : K) : L[X] :=
  X + C (algebraMap K L c) * X * ∑ j ∈ Finset.Icc 1 (mParam K L), X ^ (j * (Nat.card K - 1))

/-- Definitional unfolding of `mulPoly`. -/
theorem mulPoly_def (c : K) :
    mulPoly K L c =
      X + C (algebraMap K L c) * X *
        ∑ j ∈ Finset.Icc 1 (mParam K L), X ^ (j * (Nat.card K - 1)) :=
  rfl

/-- At $c = 0$, `addPoly K L 0` simplifies to `X`. -/
@[simp]
theorem addPoly_zero : addPoly K L 0 = X := by
  simp [addPoly]

/-- At $c = 0$, `mulPoly K L 0` simplifies to `X`. -/
@[simp]
theorem mulPoly_zero : mulPoly K L 0 = X := by
  simp [mulPoly]

end PolyDefs

/-- Polynomial identity relating the additive and multiplicative families:
$X (f_{c+}(X) - X + 1) = f_{c*}(X)$. -/
theorem X_mul_addPoly_sub_X_add_one {K L : Type*} [Field K] [Field L] [Algebra K L] (c : K) :
    X * (addPoly K L c - X + 1) = mulPoly K L c := by
  simp only [addPoly, mulPoly]
  ring

/-! ### 3. Evaluation Formulas, Degrees, and Non-Affinity -/

section EvalAndDegree

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

private lemma sum_Icc_pow_eq_zero_of_mem {a : L} (ha : a ∈ Set.range (algebraMap K L)) :
    ∑ j ∈ Finset.Icc 1 (mParam K L), a ^ (j * (Nat.card K - 1)) = 0 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  by_cases ha0 : a = 0
  · subst ha0
    have hK : 1 < Nat.card K := Finite.one_lt_card
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hexp : j * (Nat.card K - 1) ≠ 0 := by
      have : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt hK
      exact Nat.mul_ne_zero (by omega) this.ne'
    exact zero_pow hexp
  · have hpow : a ^ Nat.card K = a :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap a).mpr ha
    have hq1 : a ^ (Nat.card K - 1) = 1 := by
      apply mul_right_cancel₀ ha0
      rw [← pow_succ, Nat.sub_add_cancel Finite.card_pos, hpow, one_mul]
    have hterm : ∀ j ∈ Finset.Icc 1 (mParam K L), a ^ (j * (Nat.card K - 1)) = (1 : L) := by
      intro j _
      rw [mul_comm, pow_mul, hq1, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
      show mParam K L + 1 - 1 = mParam K L by omega, nsmul_one, natCast_mParam_eq_zero]

private lemma sum_Icc_pow_eq_neg_one_of_notMem {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    ∑ j ∈ Finset.Icc 1 (mParam K L), a ^ (j * (Nat.card K - 1)) = -1 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  let _ := Fintype.ofFinite L
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, map_zero _⟩
  let r : L := a ^ (Nat.card K - 1)
  have hr1 : r ≠ 1 := by
    intro h
    apply ha
    rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap]
    calc
      a ^ Nat.card K = a ^ (Nat.card K - 1 + 1) := by rw [Nat.sub_add_cancel Finite.card_pos]
      _ = r * a := by rw [pow_succ]
      _ = a := by rw [h, one_mul]
  have hrm : r ^ (mParam K L + 1) = 1 := by
    calc
      r ^ (mParam K L + 1) = a ^ ((Nat.card K - 1) * (mParam K L + 1)) := by rw [pow_mul]
      _ = a ^ (Nat.card L - 1) := by rw [mul_comm, mParam_add_one_mul_card_sub_one]
      _ = a ^ (Fintype.card L - 1) := by rw [Nat.card_eq_fintype_card]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one a ha0
  have hgeom : ∑ j ∈ Finset.range (mParam K L + 1), r ^ j = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hr1)
    rw [geom_sum_mul, hrm, sub_self, zero_mul]
  have hIco : Finset.Ico 1 (mParam K L + 1) = Finset.Icc 1 (mParam K L) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hsplit : 1 + ∑ j ∈ Finset.Icc 1 (mParam K L), r ^ j =
      ∑ j ∈ Finset.range (mParam K L + 1), r ^ j := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _), pow_zero,
      hIco]
  have hsum : 1 + ∑ j ∈ Finset.Icc 1 (mParam K L), r ^ j = 0 := hsplit.trans hgeom
  have heq : ∑ j ∈ Finset.Icc 1 (mParam K L), a ^ (j * (Nat.card K - 1)) =
      ∑ j ∈ Finset.Icc 1 (mParam K L), r ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, pow_mul]
  rw [heq]
  exact eq_neg_of_add_eq_zero_right hsum

/-- On elements of the base field image, `addPoly K L c` evaluates to the identity. -/
theorem eval_addPoly_mem (c : K) {a : L} (ha : a ∈ Set.range (algebraMap K L)) :
    (addPoly K L c).eval a = a := by
  simp only [addPoly, eval_add, eval_X, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  rw [sum_Icc_pow_eq_zero_of_mem ha, mul_zero, add_zero]

/-- On elements outside the base field image, `addPoly K L c` translates by `-c`. -/
theorem eval_addPoly_notMem (c : K) {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    (addPoly K L c).eval a = a - algebraMap K L c := by
  simp only [addPoly, eval_add, eval_X, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  rw [sum_Icc_pow_eq_neg_one_of_notMem ha, mul_neg_one, ← sub_eq_add_neg]

/-- Piecewise evaluation formula for `addPoly K L c`. -/
theorem eval_addPoly_ite (c : K) (a : L) [Decidable (a ∈ Set.range (algebraMap K L))] :
    (addPoly K L c).eval a =
      if a ∈ Set.range (algebraMap K L) then a else a - algebraMap K L c := by
  split_ifs with ha
  · exact eval_addPoly_mem c ha
  · exact eval_addPoly_notMem c ha

/-- On elements of the base field image, `mulPoly K L c` evaluates to the identity. -/
theorem eval_mulPoly_mem (c : K) {a : L} (ha : a ∈ Set.range (algebraMap K L)) :
    (mulPoly K L c).eval a = a := by
  simp only [mulPoly, eval_add, eval_X, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  rw [sum_Icc_pow_eq_zero_of_mem ha, mul_zero, add_zero]

/-- On elements outside the base field image, `mulPoly K L c` scales by `1 - c`. -/
theorem eval_mulPoly_notMem (c : K) {a : L} (ha : a ∉ Set.range (algebraMap K L)) :
    (mulPoly K L c).eval a = a * (1 - algebraMap K L c) := by
  simp only [mulPoly, eval_add, eval_X, eval_mul, eval_C]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_pow, eval_X]
  rw [sum_Icc_pow_eq_neg_one_of_notMem ha]
  ring

/-- Piecewise evaluation formula for `mulPoly K L c`. -/
theorem eval_mulPoly_ite (c : K) (a : L) [Decidable (a ∈ Set.range (algebraMap K L))] :
    (mulPoly K L c).eval a =
      if a ∈ Set.range (algebraMap K L) then a else a * (1 - algebraMap K L c) := by
  split_ifs with ha
  · exact eval_mulPoly_mem c ha
  · exact eval_mulPoly_notMem c ha

private lemma monic_sum_Icc_X_pow (hm : 0 < mParam K L) :
    (∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).Monic ∧
      (∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).natDegree =
        mParam K L * (Nat.card K - 1) := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hq : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hIco : Finset.Ico 1 (mParam K L + 1) = Finset.Icc 1 (mParam K L) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hsplit : ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1)) =
      (∑ j ∈ Finset.Ico 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))) +
        (X : L[X]) ^ (mParam K L * (Nat.card K - 1)) := by
    rw [← hIco, Finset.sum_Ico_succ_top hm]
  have hlt : (∑ j ∈ Finset.Ico 1 (mParam K L),
      (X : L[X]) ^ (j * (Nat.card K - 1))).degree <
        ((X : L[X]) ^ (mParam K L * (Nat.card K - 1))).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    have hjlt : j < mParam K L := (Finset.mem_Ico.mp hj).2
    rw [degree_X_pow, Nat.cast_lt]
    exact Nat.mul_lt_mul_of_pos_right hjlt hq
  rw [hsplit]
  refine ⟨(monic_X_pow (mParam K L * (Nat.card K - 1))).add_of_right hlt, ?_⟩
  rw [natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

/-- Degree of `addPoly K L c` when `[L : K] ≥ 2` and `c ≠ 0`. -/
theorem natDegree_addPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (addPoly K L c).natDegree = mParam K L * (Nat.card K - 1) := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hm : 0 < mParam K L := mParam_pos hdeg
  obtain ⟨hmonic, hsum_deg⟩ := monic_sum_Icc_X_pow (K := K) (L := L) hm
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  have hmul_ne : C (algebraMap K L c) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1)) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hcL) hmonic.ne_zero
  have hmul_natDeg : (C (algebraMap K L c) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).natDegree =
        mParam K L * (Nat.card K - 1) := by
    rw [natDegree_C_mul hcL, hsum_deg]
  have hm_ge : 2 ≤ mParam K L * (Nat.card K - 1) := by
    have h1 : 2 ≤ mParam K L := Finite.one_lt_card.trans_le (card_le_mParam hdeg)
    have h2 : 1 ≤ Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    calc
      2 = 2 * 1 := (mul_one 2).symm
      _ ≤ mParam K L * (Nat.card K - 1) := Nat.mul_le_mul h1 h2
  have hlt : (X : L[X]).degree < (C (algebraMap K L c) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).degree := by
    rw [degree_X, degree_eq_natDegree hmul_ne, hmul_natDeg]
    exact_mod_cast (by omega : 1 < mParam K L * (Nat.card K - 1))
  rw [addPoly, natDegree_add_eq_right_of_degree_lt hlt, hmul_natDeg]

/-- Degree of `addPoly K L c` in cardinality form: `|L| - |K|`. -/
theorem natDegree_addPoly_eq_sub (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (addPoly K L c).natDegree = Nat.card L - Nat.card K :=
  (natDegree_addPoly hdeg hc).trans mParam_mul_card_sub_one

/-- When `[L : K] ≥ 2` and `c ≠ 0`, `addPoly K L c` is nonlinear (`1 < natDegree`). -/
theorem one_lt_natDegree_addPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    1 < (addPoly K L c).natDegree := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have h1 : 2 ≤ mParam K L := Finite.one_lt_card.trans_le (card_le_mParam hdeg)
  have h2 : 1 ≤ Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [natDegree_addPoly hdeg hc]
  calc
    1 < 2 * 1 := by decide
    _ ≤ mParam K L * (Nat.card K - 1) := Nat.mul_le_mul h1 h2

/-- When `[L : K] ≥ 2` and `c ≠ 0`, the degree of `addPoly K L c` is strictly less than `|L|`.
-/
theorem natDegree_addPoly_lt_card (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (addPoly K L c).natDegree < Nat.card L := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  rw [natDegree_addPoly_eq_sub hdeg hc]
  have hK : 0 < Nat.card K := Finite.card_pos
  have hle : Nat.card K ≤ Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
    exact Nat.le_self_pow (by omega) (Nat.card K)
  omega

/-- Degree of `mulPoly K L c` when `[L : K] ≥ 2` and `c ≠ 0`. -/
theorem natDegree_mulPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (mulPoly K L c).natDegree = mParam K L * (Nat.card K - 1) + 1 := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hm : 0 < mParam K L := mParam_pos hdeg
  obtain ⟨hmonic, hsum_deg⟩ := monic_sum_Icc_X_pow (K := K) (L := L) hm
  have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
  have hCX_ne : (C (algebraMap K L c) * X : L[X]) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hcL) X_ne_zero
  have hmul_ne : (C (algebraMap K L c) * X) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1)) ≠ 0 :=
    mul_ne_zero hCX_ne hmonic.ne_zero
  have hmul_natDeg : ((C (algebraMap K L c) * X) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).natDegree =
        mParam K L * (Nat.card K - 1) + 1 := by
    rw [natDegree_mul hCX_ne hmonic.ne_zero, natDegree_C_mul_X _ hcL, hsum_deg, add_comm]
  have hm_pos : 0 < mParam K L * (Nat.card K - 1) :=
    Nat.mul_pos hm (Nat.sub_pos_of_lt Finite.one_lt_card)
  have hlt : (X : L[X]).degree < ((C (algebraMap K L c) * X) *
      ∑ j ∈ Finset.Icc 1 (mParam K L), (X : L[X]) ^ (j * (Nat.card K - 1))).degree := by
    rw [degree_X, degree_eq_natDegree hmul_ne, hmul_natDeg]
    exact_mod_cast (by omega : 1 < mParam K L * (Nat.card K - 1) + 1)
  rw [mulPoly, natDegree_add_eq_right_of_degree_lt hlt, hmul_natDeg]

/-- Degree of `mulPoly K L c` in cardinality form: `|L| - |K| + 1`. -/
theorem natDegree_mulPoly_eq_sub_add_one (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (mulPoly K L c).natDegree = Nat.card L - Nat.card K + 1 := by
  rw [natDegree_mulPoly hdeg hc, mParam_mul_card_sub_one]

/-- When `[L : K] ≥ 2` and `c ≠ 0`, `mulPoly K L c` is nonlinear (`1 < natDegree`). -/
theorem one_lt_natDegree_mulPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    1 < (mulPoly K L c).natDegree := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  have hm : 0 < mParam K L := mParam_pos hdeg
  have hq : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [natDegree_mulPoly hdeg hc]
  have : 0 < mParam K L * (Nat.card K - 1) := Nat.mul_pos hm hq
  omega

/-- When `[L : K] ≥ 2` and `c ≠ 0`, the degree of `mulPoly K L c` is strictly less than `|L|`.
-/
theorem natDegree_mulPoly_lt_card (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    (mulPoly K L c).natDegree < Nat.card L := by
  have _ : Finite K := Finite.of_injective _ (algebraMap K L).injective
  rw [natDegree_mulPoly_eq_sub_add_one hdeg hc]
  have hK : 2 ≤ Nat.card K := Finite.one_lt_card
  have hle : Nat.card K ≤ Nat.card L := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L)]
    exact Nat.le_self_pow (by omega) (Nat.card K)
  omega

private lemma not_eval_eq_affine_of_natDegree_bounds {f : L[X]}
    (h1 : 1 < f.natDegree) (hlt : f.natDegree < Nat.card L) :
    ¬ ∃ u v : L, ∀ x : L, f.eval x = u * x + v := by
  let _ := Fintype.ofFinite L
  rintro ⟨u, v, huv⟩
  have heval : ∀ x : L, f.eval x = (C u * X + C v).eval x := fun x ↦ by
    simpa using huv x
  rw [FiniteField.eval_eq_iff_modByMonic_eq] at heval
  have hmonic : (X ^ Fintype.card L - X : L[X]).Monic :=
    monic_X_pow_sub (by simp [Fintype.one_lt_card])
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h1
    omega
  have hdeg_f : f.degree < (X ^ Fintype.card L - X : L[X]).degree := by
    rw [degree_eq_natDegree hf_ne, degree_X_pow_sub_X Fintype.one_lt_card,
      ← Nat.card_eq_fintype_card]
    exact_mod_cast hlt
  have hdeg_aff : (C u * X + C v).degree < (X ^ Fintype.card L - X : L[X]).degree := by
    rw [degree_X_pow_sub_X Fintype.one_lt_card]
    have hdeg_le : (C u * X + C v).degree ≤ (1 : WithBot ℕ) :=
      (degree_add_le _ _).trans
        (max_le (degree_C_mul_X_le u) (degree_C_le.trans (WithBot.coe_le_coe.mpr zero_le_one)))
    have hcard : 1 < Fintype.card L := Fintype.one_lt_card
    exact lt_of_le_of_lt hdeg_le (WithBot.coe_lt_coe.mpr hcard)
  rw [(modByMonic_eq_self_iff hmonic).mpr hdeg_f,
    (modByMonic_eq_self_iff hmonic).mpr hdeg_aff] at heval
  have hnatDeg : f.natDegree = (C u * X + C v).natDegree := congrArg natDegree heval
  have hle1 : (C u * X + C v).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans
      (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
  omega

/-- When `[L : K] ≥ 2` and `c ≠ 0`, `addPoly K L c` does not agree as a function $L \to L$ with
any affine polynomial $u X + v$. -/
theorem not_eval_eq_affine_addPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    ¬ ∃ u v : L, ∀ x : L, (addPoly K L c).eval x = u * x + v :=
  not_eval_eq_affine_of_natDegree_bounds
    (one_lt_natDegree_addPoly hdeg hc) (natDegree_addPoly_lt_card hdeg hc)

/-- When `[L : K] ≥ 2` and `c ≠ 0`, `mulPoly K L c` does not agree as a function $L \to L$ with
any affine polynomial $u X + v$. -/
theorem not_eval_eq_affine_mulPoly (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    ¬ ∃ u v : L, ∀ x : L, (mulPoly K L c).eval x = u * x + v :=
  not_eval_eq_affine_of_natDegree_bounds
    (one_lt_natDegree_mulPoly hdeg hc) (natDegree_mulPoly_lt_card hdeg hc)

end EvalAndDegree

/-! ### 4. Permutation Property and Cycle Structure -/

section PermutationAndCycles

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

private lemma eval_addPoly_mem_range_iff (c : K) (a : L) :
    (addPoly K L c).eval a ∈ Set.range (algebraMap K L) ↔ a ∈ Set.range (algebraMap K L) := by
  by_cases ha : a ∈ Set.range (algebraMap K L)
  · rw [eval_addPoly_mem c ha]
  · rw [eval_addPoly_notMem c ha]
    refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ (ha h).elim⟩
    exfalso
    apply ha
    refine ⟨d + c, ?_⟩
    rw [map_add, hd, sub_add_cancel]

private lemma eval_mulPoly_mem_range_iff {c : K} (hc : c ≠ 1) (a : L) :
    (mulPoly K L c).eval a ∈ Set.range (algebraMap K L) ↔ a ∈ Set.range (algebraMap K L) := by
  by_cases ha : a ∈ Set.range (algebraMap K L)
  · rw [eval_mulPoly_mem c ha]
  · rw [eval_mulPoly_notMem c ha]
    refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ (ha h).elim⟩
    exfalso
    apply ha
    have hc1 : 1 - algebraMap K L c ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hc ((algebraMap K L).injective (by simpa using h.symm))
    refine ⟨d * (1 - c)⁻¹, ?_⟩
    rw [map_mul, hd, map_inv₀, map_sub, map_one, mul_assoc, mul_inv_cancel₀ hc1, mul_one]

variable (K L)

/-- For every $c \in K$, `addPoly K L c` is a permutation polynomial of $L$. -/
theorem addPoly_isPermutation (c : K) : (addPoly K L c).IsPermutation := by
  rw [Polynomial.isPermutation_iff_injective]
  intro x y hxy
  dsimp only at hxy
  have hmem : x ∈ Set.range (algebraMap K L) ↔ y ∈ Set.range (algebraMap K L) := by
    rw [← eval_addPoly_mem_range_iff c x, hxy, eval_addPoly_mem_range_iff]
  by_cases hx : x ∈ Set.range (algebraMap K L)
  · have hy : y ∈ Set.range (algebraMap K L) := hmem.mp hx
    rwa [eval_addPoly_mem c hx, eval_addPoly_mem c hy] at hxy
  · have hy : y ∉ Set.range (algebraMap K L) := fun h ↦ hx (hmem.mpr h)
    rw [eval_addPoly_notMem c hx, eval_addPoly_notMem c hy] at hxy
    exact sub_left_inj.mp hxy

/-- For every $c \in K \setminus \{1\}$, `mulPoly K L c` is a permutation polynomial of $L$. -/
theorem mulPoly_isPermutation (c : K) (hc : c ≠ 1) : (mulPoly K L c).IsPermutation := by
  rw [Polynomial.isPermutation_iff_injective]
  intro x y hxy
  dsimp only at hxy
  have hmem : x ∈ Set.range (algebraMap K L) ↔ y ∈ Set.range (algebraMap K L) := by
    rw [← eval_mulPoly_mem_range_iff hc x, hxy, eval_mulPoly_mem_range_iff hc]
  by_cases hx : x ∈ Set.range (algebraMap K L)
  · have hy : y ∈ Set.range (algebraMap K L) := hmem.mp hx
    rwa [eval_mulPoly_mem c hx, eval_mulPoly_mem c hy] at hxy
  · have hy : y ∉ Set.range (algebraMap K L) := fun h ↦ hx (hmem.mpr h)
    rw [eval_mulPoly_notMem c hx, eval_mulPoly_notMem c hy] at hxy
    have hc1L : 1 - algebraMap K L c ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hc ((algebraMap K L).injective (by simpa using h.symm))
    exact mul_right_cancel₀ hc1L hxy

variable {K L}

/-- Iterated action of the permutation induced by `addPoly K L c`. -/
theorem addPoly_iterate_eval (c : K) (r : ℕ) (a : L)
    [Decidable (a ∈ Set.range (algebraMap K L))] :
    ((addPoly_isPermutation K L c).toEquiv ^ r) a =
      if a ∈ Set.range (algebraMap K L) then a else a - (r : L) * algebraMap K L c := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Polynomial.IsPermutation.toEquiv_apply]
    split_ifs with ha
    · exact eval_addPoly_mem c ha
    · have hnot : a - (r : L) * algebraMap K L c ∉ Set.range (algebraMap K L) := by
        rintro ⟨d, hd⟩
        apply ha
        refine ⟨d + (r : K) * c, ?_⟩
        rw [map_add, map_mul, map_natCast, hd, sub_add_cancel]
      rw [eval_addPoly_notMem c hnot, Nat.cast_succ]
      ring

omit [Finite L] in
private lemma exists_notMem_range_of_two_le_finrank (hdeg : 2 ≤ Module.finrank K L) :
    ∃ a : L, a ∉ Set.range (algebraMap K L) := by
  by_contra h
  push Not at h
  have hbot : (⊥ : IntermediateField K L) = ⊤ := by
    ext x
    simp [IntermediateField.mem_bot, h x]
  have hfin : Module.finrank K ↥(⊥ : IntermediateField K L) =
      Module.finrank K ↥(⊤ : IntermediateField K L) := by
    rw [hbot]
  rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at hfin
  omega

/-- For `[L : K] ≥ 2` and `c ≠ 0`, the permutation induced by `addPoly K L c` has order
`ringChar L`. -/
theorem orderOf_addPoly_toEquiv (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 0) :
    orderOf (addPoly_isPermutation K L c).toEquiv = ringChar L := by
  classical
  have hp : (ringChar L).Prime := CharP.char_is_prime L (ringChar L)
  have hpow : (addPoly_isPermutation K L c).toEquiv ^ ringChar L = 1 := by
    ext a
    rw [addPoly_iterate_eval, ringChar.Nat.cast_ringChar, zero_mul, sub_zero, ite_self]
    rfl
  have hdvd : orderOf (addPoly_isPermutation K L c).toEquiv ∣ ringChar L :=
    orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨a, ha⟩ := exists_notMem_range_of_two_le_finrank hdeg
  have hne : (addPoly_isPermutation K L c).toEquiv ≠ 1 := by
    intro h1
    have ha1 := congrArg (fun σ : Equiv.Perm L ↦ σ a) h1
    rw [Equiv.Perm.one_apply, Polynomial.IsPermutation.toEquiv_apply,
      eval_addPoly_notMem c ha] at ha1
    have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
    exact hcL (sub_eq_self.mp ha1)
  have hne1 : orderOf (addPoly_isPermutation K L c).toEquiv ≠ 1 :=
    fun h ↦ hne (orderOf_eq_one_iff.mp h)
  exact ((Nat.dvd_prime hp).mp hdvd).resolve_left hne1

/-- For `c ≠ 0`, the fixed-point set of `addPoly K L c` in `L` has cardinality `|K|`. -/
theorem natCard_fixedPoints_addPoly {c : K} (hc : c ≠ 0) :
    Nat.card {a : L // (addPoly K L c).eval a = a} = Nat.card K := by
  have hiff : ∀ a : L, (addPoly K L c).eval a = a ↔ a ∈ Set.range (algebraMap K L) := by
    intro a
    refine ⟨fun h ↦ ?_, fun ha ↦ eval_addPoly_mem c ha⟩
    by_contra ha
    rw [eval_addPoly_notMem c ha] at h
    have hcL : algebraMap K L c ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc
    exact hcL (sub_eq_self.mp h)
  have heq : {a : L // (addPoly K L c).eval a = a} ≃ K :=
    (Equiv.subtypeEquivRight hiff).trans
      (Equiv.ofInjective (algebraMap K L) (algebraMap K L).injective).symm
  exact Nat.card_congr heq

/-- Iterated action of the permutation induced by `mulPoly K L c`. -/
theorem mulPoly_iterate_eval {c : K} (hc : c ≠ 1) (r : ℕ) (a : L)
    [Decidable (a ∈ Set.range (algebraMap K L))] :
    ((mulPoly_isPermutation K L c hc).toEquiv ^ r) a =
      if a ∈ Set.range (algebraMap K L) then a else a * (1 - algebraMap K L c) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Polynomial.IsPermutation.toEquiv_apply]
    split_ifs with ha
    · exact eval_mulPoly_mem c ha
    · have hc1L : 1 - algebraMap K L c ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hc ((algebraMap K L).injective (by simpa using h.symm))
      have hnot : a * (1 - algebraMap K L c) ^ r ∉ Set.range (algebraMap K L) := by
        rintro ⟨d, hd⟩
        apply ha
        refine ⟨d * ((1 - c) ^ r)⁻¹, ?_⟩
        rw [map_mul, hd, map_inv₀, map_pow, map_sub, map_one, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero r hc1L), mul_one]
      rw [eval_mulPoly_notMem c hnot, pow_succ, mul_assoc]

/-- For `[L : K] ≥ 2` and `c ≠ 1`, the permutation induced by `mulPoly K L c` has order equal
to the multiplicative order of `1 - c` in `Kˣ`. -/
theorem orderOf_mulPoly_toEquiv (hdeg : 2 ≤ Module.finrank K L) {c : K} (hc : c ≠ 1) :
    orderOf (mulPoly_isPermutation K L c hc).toEquiv =
      orderOf (Units.mk0 (1 - c) (sub_ne_zero.mpr hc.symm)) := by
  classical
  let e : Equiv.Perm L := (mulPoly_isPermutation K L c hc).toEquiv
  let u : Kˣ := Units.mk0 (1 - c) (sub_ne_zero.mpr hc.symm)
  have hpow_iff : ∀ r : ℕ, e ^ r = 1 ↔ u ^ r = 1 := by
    intro r
    refine ⟨fun he ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨a, ha⟩ := exists_notMem_range_of_two_le_finrank hdeg
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact ha ⟨0, map_zero _⟩
      have hea := congrArg (fun σ : Equiv.Perm L ↦ σ a) he
      rw [Equiv.Perm.one_apply, mulPoly_iterate_eval hc, ite_eq_right ha] at hea
      have hpow1 : (1 - algebraMap K L c) ^ r = 1 :=
        mul_left_cancel₀ ha0 (hea.trans (mul_one a).symm)
      apply Units.ext
      apply (algebraMap K L).injective
      simpa [u] using hpow1
    · ext a
      have hpow1 : (1 - algebraMap K L c) ^ r = 1 := by
        have := congrArg (fun v : Kˣ ↦ algebraMap K L (v : K)) hu
        simpa [u] using this
      rw [Equiv.Perm.one_apply, mulPoly_iterate_eval hc, hpow1, mul_one, ite_self]
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, hpow_iff, pow_orderOf_eq_one]
  · rw [orderOf_dvd_iff_pow_eq_one, ← hpow_iff, pow_orderOf_eq_one]

/-- For `c ≠ 0` and `c ≠ 1`, the fixed-point set of `mulPoly K L c` in `L` has cardinality `|K|`.
-/
theorem natCard_fixedPoints_mulPoly {c : K} (hc : c ≠ 0) :
    Nat.card {a : L // (mulPoly K L c).eval a = a} = Nat.card K := by
  have hiff : ∀ a : L, (mulPoly K L c).eval a = a ↔ a ∈ Set.range (algebraMap K L) := by
    intro a
    refine ⟨fun h ↦ ?_, fun ha ↦ eval_mulPoly_mem c ha⟩
    by_contra ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha ⟨0, map_zero _⟩
    rw [eval_mulPoly_notMem c ha] at h
    have hmul : a * (1 - algebraMap K L c) = a * 1 := h.trans (mul_one a).symm
    have hc1 : 1 - algebraMap K L c = 1 := mul_left_cancel₀ ha0 hmul
    have hcL : algebraMap K L c = 0 := sub_eq_self.mp hc1
    exact hc ((algebraMap K L).injective (hcL.trans (map_zero _).symm))
  have heq : {a : L // (mulPoly K L c).eval a = a} ≃ K :=
    (Equiv.subtypeEquivRight hiff).trans
      (Equiv.ofInjective (algebraMap K L) (algebraMap K L).injective).symm
  exact Nat.card_congr heq

end PermutationAndCycles

/-! ### 5. Middle Subfields -/

section MiddleSubfields

/-- An intermediate field $E$ of $L / F$ is a *middle subfield* if it is strictly larger than
the base field (`E ≠ ⊥`) and strictly smaller than the ambient field (`E ≠ ⊤`). -/
def IsMiddleSubfield {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) : Prop :=
  E ≠ ⊥ ∧ E ≠ ⊤

/-- Definitional unfolding of `IsMiddleSubfield`. -/
theorem isMiddleSubfield_def {F L : Type*} [Field F] [Field L] [Algebra F L]
    (E : IntermediateField F L) :
    IsMiddleSubfield E = (E ≠ ⊥ ∧ E ≠ ⊤) :=
  rfl

/-- Equivalence characterization of `IsMiddleSubfield`. -/
@[simp, grind =]
theorem isMiddleSubfield_iff {F L : Type*} [Field F] [Field L] [Algebra F L]
    {E : IntermediateField F L} :
    IsMiddleSubfield E ↔ E ≠ ⊥ ∧ E ≠ ⊤ :=
  Iff.rfl

/-- Over a finite field $L$, an intermediate field $E$ of $L / F$ is a middle subfield if and
only if $1 < [E : F] < [L : F]$. -/
theorem isMiddleSubfield_iff_finrank {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    (E : IntermediateField F L) :
    IsMiddleSubfield E ↔ 1 < Module.finrank F E ∧ Module.finrank F E < Module.finrank F L := by
  have hposE : 0 < Module.finrank F E := Module.finrank_pos
  have hdvd : Module.finrank F E ∣ Module.finrank F L :=
    (IntermediateField.le_iff_finrank_dvd E ⊤).mp le_top |>.trans
      (by rw [IntermediateField.finrank_top'])
  have hleL : Module.finrank F E ≤ Module.finrank F L :=
    Nat.le_of_dvd Module.finrank_pos hdvd
  rw [isMiddleSubfield_iff, ne_eq, ne_eq,
    IntermediateField.eq_iff_finrank_eq E ⊥, IntermediateField.eq_iff_finrank_eq E ⊤,
    IntermediateField.finrank_bot, IntermediateField.finrank_top']
  omega

/-- Over a finite field $L$, a field extension $L / F$ admits a middle subfield if and only if
$[L : F] > 1$ is composite. -/
theorem exists_isMiddleSubfield_iff_composite {F L : Type*} [Field F] [Field L] [Finite L]
    [Algebra F L] :
    (∃ E : IntermediateField F L, IsMiddleSubfield E) ↔
      1 < Module.finrank F L ∧ ¬ (Module.finrank F L).Prime := by
  refine ⟨fun ⟨E, hE⟩ ↦ ?_, fun ⟨h1, hnp⟩ ↦ ?_⟩
  · rw [isMiddleSubfield_iff_finrank] at hE
    refine ⟨hE.1.trans hE.2, fun hp ↦ ?_⟩
    have hdvd : Module.finrank F E ∣ Module.finrank F L := by
      have h := (IntermediateField.le_iff_finrank_dvd E ⊤).mp le_top
      rwa [IntermediateField.finrank_top'] at h
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
  · set n := Module.finrank F L
    let d := n.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ n := Nat.minFac_dvd n
    have hd_gt : 1 < d := hd_prime.one_lt
    have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) fun h ↦
      hnp (h ▸ hd_prime)
    have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
    let E : IntermediateField F L := (IntermediateField.intermediateFieldEquivDivisors F L).symm
      ⟨d, hd_mem⟩
    have hE_deg : Module.finrank F E = d := by
      rw [← IntermediateField.coe_intermediateFieldEquivDivisors_apply E, Equiv.apply_symm_apply]
    refine ⟨E, (isMiddleSubfield_iff_finrank E).mpr ⟨?_, ?_⟩⟩ <;> omega

end MiddleSubfields

end Papers.arxiv_2310_12466
