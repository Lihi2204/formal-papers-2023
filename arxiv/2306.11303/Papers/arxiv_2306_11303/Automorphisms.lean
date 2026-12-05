module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, Ilia Ilmer, Alexey
   Ovchinnikov, Vladimir Shpilrain, "BASS: Boolean Automorphisms Signature Scheme",
   arXiv:2306.11303 (v1), https://arxiv.org/abs/2306.11303v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Papers.arxiv_2306_11303.Booleanization
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.Perm.Support

/-!
# Boolean Automorphisms of $B(K)$, Permutation Representation, and Triangular Generation

Formalization of Section 4 and the Appendix of `arXiv:2306.11303v1` on the canonical shared
carriers `Fin n → Bool`, `MvPolynomial.BooleanPolynomialRing ℤ n`, `BooleanFunction.flipCoord`,
and `MvPolynomial.BooleanPolynomialRing.ringAutIntEquivPerm`.

## Main declarations

- `autBooleanizationEquivPerm`: $\mathrm{RingAut}(\mathrm{Booleanization}\ n) \simeq_{\ast}
  \mathrm{Equiv.Perm}(\mathrm{Fin}\ n \to \mathrm{Bool})$.
- `positiveCount`, `zeroCount`, `quotientPositiveCount`, `quotientZeroCount`: Boolean-cube value
  counts and automorphism invariance (`quotientPositiveCount_aut`, `positiveCount_elementaryEnd`).
- `IsBooleanValued`, `elementaryEnd`, `elementaryEnd_booleanGenerator_self`, `elementaryAut`,
  `elementaryAutOfBooleanValued`, `elementaryTupleMap`: elementary automorphisms $\alpha_{k, h}$.
- `subgroup_closure_elementaryAutSet_eq_top`, `subgroup_closure_elementaryAutSet_zero`,
  `subgroup_closure_elementaryAutSet_one_ne_top`,
  `subgroup_closure_elementaryAutSetExtended_eq_top`: Prop. 1(b) generation ($n \ge 2$, $n = 0$),
  the $n = 1$ boundary counterexample under $\mathbb{G}$, and the sharp semantic repair.
- `IsUpperTriangularStep`, `IsLowerTriangularStep`, `composeSteps`, `IsUpperTriangularAut`,
  `IsLowerTriangularAut`, `varPermAut`, `composedPrivateAut`: triangular sweeps and composition.

## Source correspondence

- Section 2 (`\label{description}`, lines 75, 144, 157): `positiveCount`, `zeroCount`.
- Section 4 (`\label{automorphism}`, lines 248–264) & Appendix (lines 525–553):
  `autBooleanizationEquivPerm`, `IsBooleanValued`, `elementaryEnd`, `elementaryAut`,
  `elementaryAutOfBooleanValued`, `elementaryTupleMap`, `subgroup_closure_elementaryAutSet_*`,
  `subgroup_closure_elementaryAutSetExtended_eq_top`, `positiveCount_elementaryEnd`.
- Section 4.1 (`\label{triangular}`, lines 270–301): `IsUpperTriangularStep`,
  `IsLowerTriangularStep`, `composeSteps`, `IsUpperTriangularAut`, `IsLowerTriangularAut`,
  `isUpperTriangularStep_last_eq_one`, `isLowerTriangularStep_zero_eq_one`.
- Section 4.2 (`\label{composition}`, lines 303–309): `varPermTupleEquiv`, `varPermAut`,
  `composedPrivateAut`, `positiveCount_composedPrivateAut`.

## Formalization Notes

See `README.md#formalization-notes` for Proposition 1(b) at $n = 1$ under the recursive
definition of $\mathbb{G}$ (`elementaryAutSet_one_eq_empty`,
`subgroup_closure_elementaryAutSet_one_ne_top`) and its sharp semantic repair
(`subgroup_closure_elementaryAutSetExtended_eq_top`).
-/

public section

namespace Papers.arxiv_2306_11303

open MvPolynomial
open MvPolynomial.BooleanPolynomialRing
open PaperLib.MvPolynomial.BooleanPolynomialRing

/-! ### Canonical Automorphism Group Isomorphism and Value Counts -/

/-- Canonical group isomorphism $\mathrm{Aut}(B(K)) \simeq_{\ast}
\mathrm{Equiv.Perm}(\mathrm{Fin}\ n \to \mathrm{Bool})$. -/
noncomputable abbrev autBooleanizationEquivPerm (n : ℕ) :
    RingAut (Booleanization n) ≃* Equiv.Perm (Fin n → Bool) :=
  PaperLib.MvPolynomial.BooleanPolynomialRing.ringAutIntEquivPerm n

/-- Boolean $n$-tuples on which $P \in \mathbb{Z}[x_1, \ldots, x_n]$ takes a positive value. -/
noncomputable def positiveBooleanTuples {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ 0 < MvPolynomial.eval (boolToRing ℤ b) P)

theorem positiveBooleanTuples_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    positiveBooleanTuples P =
      Finset.univ.filter (fun b ↦ 0 < MvPolynomial.eval (boolToRing ℤ b) P) := by rfl

/-- Number of Boolean $n$-tuples on which $P \in \mathbb{Z}[x_1, \ldots, x_n]$ is positive. -/
noncomputable def positiveCount {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ :=
  (positiveBooleanTuples P).card

theorem positiveCount_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    positiveCount P = (positiveBooleanTuples P).card := by rfl

/-- Boolean $n$-tuples on which $P \in \mathbb{Z}[x_1, \ldots, x_n]$ vanishes. -/
noncomputable def zeroBooleanTuples {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ MvPolynomial.eval (boolToRing ℤ b) P = 0)

theorem zeroBooleanTuples_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    zeroBooleanTuples P =
      Finset.univ.filter (fun b ↦ MvPolynomial.eval (boolToRing ℤ b) P = 0) := by rfl

/-- Number of Boolean $n$-tuples on which $P \in \mathbb{Z}[x_1, \ldots, x_n]$ vanishes. -/
noncomputable def zeroCount {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := (zeroBooleanTuples P).card

theorem zeroCount_def {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    zeroCount P = (zeroBooleanTuples P).card := by rfl

/-- Boolean $n$-tuples on which $p \in B(K)$ takes a strictly positive value. -/
noncomputable def quotientPositiveBooleanTuples {n : ℕ} (p : Booleanization n) :
    Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ 0 < evalBool ℤ b p)

theorem quotientPositiveBooleanTuples_def {n : ℕ} (p : Booleanization n) :
    quotientPositiveBooleanTuples p = Finset.univ.filter (fun b ↦ 0 < evalBool ℤ b p) := by rfl

/-- Number of Boolean $n$-tuples on which $p \in B(K)$ is strictly positive. -/
noncomputable def quotientPositiveCount {n : ℕ} (p : Booleanization n) : ℕ :=
  (quotientPositiveBooleanTuples p).card

theorem quotientPositiveCount_def {n : ℕ} (p : Booleanization n) :
    quotientPositiveCount p = (quotientPositiveBooleanTuples p).card := by rfl

/-- Boolean $n$-tuples on which $p \in B(K)$ vanishes. -/
noncomputable def quotientZeroBooleanTuples {n : ℕ} (p : Booleanization n) :
    Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ evalBool ℤ b p = 0)

theorem quotientZeroBooleanTuples_def {n : ℕ} (p : Booleanization n) :
    quotientZeroBooleanTuples p = Finset.univ.filter (fun b ↦ evalBool ℤ b p = 0) := by rfl

/-- Number of Boolean $n$-tuples on which $p \in B(K)$ vanishes. -/
noncomputable def quotientZeroCount {n : ℕ} (p : Booleanization n) : ℕ :=
  (quotientZeroBooleanTuples p).card

theorem quotientZeroCount_def {n : ℕ} (p : Booleanization n) :
    quotientZeroCount p = (quotientZeroBooleanTuples p).card := by rfl

@[simp] theorem quotientPositiveCount_toBooleanization {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    quotientPositiveCount (toBooleanization P) = positiveCount P := by
  rw [quotientPositiveCount_def, quotientPositiveBooleanTuples_def,
    positiveCount_def, positiveBooleanTuples_def]; congr 1; ext b; simp [evalBool_mk]

@[simp] theorem quotientZeroCount_toBooleanization {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    quotientZeroCount (toBooleanization P) = zeroCount P := by
  rw [quotientZeroCount_def, quotientZeroBooleanTuples_def,
    zeroCount_def, zeroBooleanTuples_def]; congr 1; ext b; simp [evalBool_mk]

theorem positiveCount_eq_of_toBooleanization_eq {n : ℕ} {P Q : MvPolynomial (Fin n) ℤ}
    (h : toBooleanization P = toBooleanization Q) : positiveCount P = positiveCount Q := by
  rw [← quotientPositiveCount_toBooleanization P, ← quotientPositiveCount_toBooleanization Q, h]

theorem zeroCount_eq_of_toBooleanization_eq {n : ℕ} {P Q : MvPolynomial (Fin n) ℤ}
    (h : toBooleanization P = toBooleanization Q) : zeroCount P = zeroCount Q := by
  rw [← quotientZeroCount_toBooleanization P, ← quotientZeroCount_toBooleanization Q, h]

private theorem card_filter_evalBool_aut {n : ℕ} (Q : ℤ → Prop) [DecidablePred Q]
    (φ : RingAut (Booleanization n)) (p : Booleanization n) :
    (Finset.univ.filter (fun b ↦ Q (evalBool ℤ b (φ p)))).card =
      (Finset.univ.filter (fun b ↦ Q (evalBool ℤ b p))).card := by
  rw [← Finset.card_map (autBooleanizationEquivPerm n φ).symm.toEmbedding]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    Equiv.symm_symm, evalBool_ringAutInt, Equiv.symm_apply_apply]

/-- Every automorphism $\varphi \in \mathrm{Aut}(B(K))$ preserves positive-value counts. -/
@[simp] theorem quotientPositiveCount_aut {n : ℕ} (φ : RingAut (Booleanization n))
    (p : Booleanization n) : quotientPositiveCount (φ p) = quotientPositiveCount p := by
  simpa [quotientPositiveCount_def, quotientPositiveBooleanTuples_def] using
    card_filter_evalBool_aut (fun z ↦ 0 < z) φ p

/-- Every automorphism $\varphi \in \mathrm{Aut}(B(K))$ preserves zero-value counts. -/
@[simp] theorem quotientZeroCount_aut {n : ℕ} (φ : RingAut (Booleanization n))
    (p : Booleanization n) : quotientZeroCount (φ p) = quotientZeroCount p := by
  simpa [quotientZeroCount_def, quotientZeroBooleanTuples_def] using
    card_filter_evalBool_aut (fun z ↦ z = 0) φ p

/-! ### Semantic Boolean-Valued Polynomials and Elementary Automorphisms $\alpha_{k, h}$ -/

/-- A polynomial $h \in \mathbb{Z}[x_1, \ldots, x_n]$ is semantically Boolean-valued if it takes
values in $\{0, 1\}$ on every Boolean $n$-tuple. -/
def IsBooleanValued {n : ℕ} (h : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ b : Fin n → Bool,
    MvPolynomial.eval (boolToRing ℤ b) h = 0 ∨ MvPolynomial.eval (boolToRing ℤ b) h = 1

theorem isBooleanValued_def {n : ℕ} (h : MvPolynomial (Fin n) ℤ) :
    IsBooleanValued h ↔
      ∀ b : Fin n → Bool,
        MvPolynomial.eval (boolToRing ℤ b) h = 0 ∨ MvPolynomial.eval (boolToRing ℤ b) h = 1 :=
  Iff.rfl

/-- Every polynomial in the recursive set $\mathbb{G}$ is semantically Boolean-valued. -/
theorem isBooleanValued_of_mem_GSet {n : ℕ} {h : MvPolynomial (Fin n) ℤ} (hh : h ∈ GSet n) :
    IsBooleanValued h :=
  eval_mem_zero_one_of_mem_GSet hh

/-- The constant polynomial $1$ is semantically Boolean-valued. -/
theorem isBooleanValued_one (n : ℕ) : IsBooleanValued (1 : MvPolynomial (Fin n) ℤ) :=
  fun _ ↦ Or.inr (map_one _)

private theorem sq_sub_self_mem_booleanIdeal_of_isBooleanValued {n : ℕ}
    {h : MvPolynomial (Fin n) ℤ} (hh : IsBooleanValued h) :
    h ^ 2 - h ∈ booleanIdeal n := by
  rw [mem_fieldEqIdeal_iff_eval_bool_eq_zero]
  intro b; rcases hh b with hv | hv <;> simp [hv]

/-- Variable substitution $x_k \mapsto x_k + h - 2 x_k \cdot h$ fixing $x_i$ ($i \ne k$). -/
noncomputable def elementarySubst {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    Fin n → MvPolynomial (Fin n) ℤ :=
  fun i ↦ if i = k then X k + h - 2 * X k * h else X i

theorem elementarySubst_def {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    elementarySubst k h = fun i ↦ if i = k then X k + h - 2 * X k * h else X i := by rfl

@[simp] theorem elementarySubst_self {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    elementarySubst k h k = X k + h - 2 * X k * h := by simp [elementarySubst_def]

@[simp] theorem elementarySubst_of_ne {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    {i : Fin n} (hi : i ≠ k) : elementarySubst k h i = X i := by simp [elementarySubst_def, hi]

/-- Polynomial ring endomorphism $\alpha_{k, h}$ sending $x_k \mapsto x_k + h - 2 x_k \cdot h$
and fixing $x_i$ for $i \ne k$. -/
noncomputable def elementaryEnd {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
  (aeval (elementarySubst k h)).toRingHom

theorem elementaryEnd_def {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    elementaryEnd k h = (aeval (elementarySubst k h)).toRingHom := by rfl

@[simp] theorem elementaryEnd_X_self {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) :
    elementaryEnd k h (X k) = X k + h - 2 * X k * h := by simp [elementaryEnd_def]

@[simp] theorem elementaryEnd_X_of_ne {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    {i : Fin n} (hi : i ≠ k) : elementaryEnd k h (X i) = X i := by simp [elementaryEnd_def, hi]

theorem elementaryEnd_C {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ) (a : ℤ) :
    elementaryEnd k h (C a) = C a := by simp [elementaryEnd_def]

/-- If $k \notin P.\mathrm{vars}$, then $\alpha_{k, h}(P) = P$. -/
theorem elementaryEnd_eq_self_of_notMem_vars {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) {P : MvPolynomial (Fin n) ℤ} (hk : k ∉ P.vars) :
    elementaryEnd k h P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [elementaryEnd_def]
  refine eval₂Hom_congr' rfl (fun i hi _ ↦ ?_) rfl
  simp [elementarySubst_of_ne k h (fun heq ↦ hk (heq ▸ hi))]

/-- Algebraic expansion of $\alpha_{k, h}(x_k^2 - x_k)$:
$$\alpha_{k, h}(x_k^2 - x_k) = (x_k^2 - x_k) + (h^2 - h) + 4h(x_k - x_k^2) +
4h^2(x_k^2 - x_k).$$ -/
theorem elementaryEnd_booleanGenerator_self {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) :
    elementaryEnd k h (X k ^ 2 - X k) =
      (X k ^ 2 - X k) + (h ^ 2 - h) + 4 * h * (X k - X k ^ 2) + 4 * h ^ 2 * (X k ^ 2 - X k) := by
  simp only [map_sub, map_pow, elementaryEnd_X_self]; ring

private theorem elementaryEnd_booleanGenerator_mem_of_bv {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : IsBooleanValued h) (i : Fin n) :
    elementaryEnd k h (booleanGenerator i) ∈ booleanIdeal n := by
  by_cases hik : i = k
  · subst hik
    rw [booleanGenerator_def, elementaryEnd_booleanGenerator_self]
    have hlin : (X i ^ 2 - X i) + (h ^ 2 - h) + 4 * h * (X i - X i ^ 2) +
        4 * h ^ 2 * (X i ^ 2 - X i) =
        (1 - 4 * h + 4 * h ^ 2) * (X i ^ 2 - X i) + (h ^ 2 - h) := by ring
    rw [hlin]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (X_sq_sub_X_mem_fieldEqIdeal ℤ i))
      (sq_sub_self_mem_booleanIdeal_of_isBooleanValued hh)
  · rw [booleanGenerator_def, map_sub, map_pow, elementaryEnd_X_of_ne k h hik]
    exact X_sq_sub_X_mem_fieldEqIdeal ℤ i

/-- For $h \in \mathbb{G}$, $\alpha_{k, h}$ maps every generator $x_i^2 - x_i$ into $I_n$. -/
theorem elementaryEnd_booleanGenerator_mem_booleanIdeal {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : h ∈ GSet n) (i : Fin n) :
    elementaryEnd k h (booleanGenerator i) ∈ booleanIdeal n :=
  elementaryEnd_booleanGenerator_mem_of_bv k (isBooleanValued_of_mem_GSet hh) i

private theorem elementaryEnd_mem_booleanIdeal_of_bv {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : IsBooleanValued h) {P : MvPolynomial (Fin n) ℤ}
    (hP : P ∈ booleanIdeal n) : elementaryEnd k h P ∈ booleanIdeal n := by
  have hle : booleanIdeal n ≤ Ideal.comap (elementaryEnd k h) (booleanIdeal n) :=
    (fieldEqIdeal_le_iff _).mpr (fun i ↦ by
      simpa [booleanGenerator_def] using elementaryEnd_booleanGenerator_mem_of_bv k hh i)
  exact hle hP

/-- For $h \in \mathbb{G}$, $\alpha_{k, h}$ leaves the Booleanization ideal $I_n$ invariant. -/
theorem elementaryEnd_mem_booleanIdeal {n : ℕ} (k : Fin n) {h : MvPolynomial (Fin n) ℤ}
    (hh : h ∈ GSet n) {P : MvPolynomial (Fin n) ℤ} (hP : P ∈ booleanIdeal n) :
    elementaryEnd k h P ∈ booleanIdeal n :=
  elementaryEnd_mem_booleanIdeal_of_bv k (isBooleanValued_of_mem_GSet hh) hP

private theorem elementaryEnd_sq_sub_self_mem_of_bv {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : IsBooleanValued h) (hk : k ∉ h.vars)
    (P : MvPolynomial (Fin n) ℤ) :
    elementaryEnd k h (elementaryEnd k h P) - P ∈ booleanIdeal n := by
  rw [← mk_eq_iff]
  have hsq : toBooleanization h ^ 2 = toBooleanization h := by
    rw [← map_pow, mk_eq_iff]; exact sq_sub_self_mem_booleanIdeal_of_isBooleanValued hh
  have hcomp : (toBooleanization.comp (elementaryEnd k h)).comp (elementaryEnd k h) =
      toBooleanization := by
    apply MvPolynomial.ringHom_ext (fun a ↦ by simp)
    intro i; simp only [RingHom.comp_apply]
    by_cases hik : i = k
    · subst hik
      have hstep : elementaryEnd i h (elementaryEnd i h (X i)) =
          X i + h - 2 * X i * h + h - 2 * (X i + h - 2 * X i * h) * h := by
        rw [elementaryEnd_X_self, map_sub, map_add, map_mul, map_mul,
          elementaryEnd_X_self, elementaryEnd_eq_self_of_notMem_vars i h hk, map_ofNat]
      rw [hstep]
      have hring :
          toBooleanization (X i + h - 2 * X i * h + h - 2 * (X i + h - 2 * X i * h) * h) =
            toBooleanization (X i) +
              2 * (1 - 2 * toBooleanization (X i)) *
                (toBooleanization h - toBooleanization h ^ 2) := by
        simp only [map_sub, map_add, map_mul, map_ofNat]; ring
      rw [hring, hsq, sub_self, mul_zero, add_zero]
    · simp [hik]
  exact RingHom.congr_fun hcomp P

/-- When $h \in \mathbb{G}$ does not depend on $x_k$, $\alpha_{k, h}^2(P) - P \in I_n$. -/
theorem elementaryEnd_elementaryEnd_sub_self_mem_booleanIdeal {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : h ∈ GSet n) (hk : k ∉ h.vars)
    (P : MvPolynomial (Fin n) ℤ) :
    elementaryEnd k h (elementaryEnd k h P) - P ∈ booleanIdeal n :=
  elementaryEnd_sq_sub_self_mem_of_bv k (isBooleanValued_of_mem_GSet hh) hk P

private noncomputable def elementaryQuotientHomOfBV {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : IsBooleanValued h) :
    Booleanization n →+* Booleanization n :=
  Ideal.Quotient.lift (booleanIdeal n) (toBooleanization.comp (elementaryEnd k h))
    (fun _ hP ↦ (mk_eq_zero_iff _).mpr (elementaryEnd_mem_booleanIdeal_of_bv k hh hP))

/-- The descended ring endomorphism of $B(K)$ induced by $\alpha_{k, h}$ for $h \in \mathbb{G}$. -/
noncomputable def elementaryQuotientHom {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) : Booleanization n →+* Booleanization n :=
  elementaryQuotientHomOfBV k h (isBooleanValued_of_mem_GSet hh)

@[simp] theorem elementaryQuotientHom_toBooleanization {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) (P : MvPolynomial (Fin n) ℤ) :
    elementaryQuotientHom k h hh (toBooleanization P) =
      toBooleanization (elementaryEnd k h P) := by rfl

/-- Involutive automorphism of $B(K)$ induced by a semantically Boolean-valued polynomial $h$
not depending on $x_k$. -/
noncomputable def elementaryAutOfBooleanValued {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : IsBooleanValued h) (hk : k ∉ h.vars) :
    RingAut (Booleanization n) where
  toFun := elementaryQuotientHomOfBV k h hh
  invFun := elementaryQuotientHomOfBV k h hh
  left_inv p := by
    rcases mk_surjective ℤ n p with ⟨P, rfl⟩
    change toBooleanization (elementaryEnd k h (elementaryEnd k h P)) = toBooleanization P
    rw [mk_eq_iff]; exact elementaryEnd_sq_sub_self_mem_of_bv k hh hk P
  right_inv p := by
    rcases mk_surjective ℤ n p with ⟨P, rfl⟩
    change toBooleanization (elementaryEnd k h (elementaryEnd k h P)) = toBooleanization P
    rw [mk_eq_iff]; exact elementaryEnd_sq_sub_self_mem_of_bv k hh hk P
  map_mul' := map_mul (elementaryQuotientHomOfBV k h hh)
  map_add' := map_add (elementaryQuotientHomOfBV k h hh)

@[simp] theorem elementaryAutOfBooleanValued_toBooleanization {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : IsBooleanValued h) (hk : k ∉ h.vars)
    (P : MvPolynomial (Fin n) ℤ) :
    elementaryAutOfBooleanValued k h hh hk (toBooleanization P) =
      toBooleanization (elementaryEnd k h P) := by rfl

@[simp] theorem elementaryAutOfBooleanValued_symm {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : IsBooleanValued h) (hk : k ∉ h.vars) :
    (elementaryAutOfBooleanValued k h hh hk).symm =
      elementaryAutOfBooleanValued k h hh hk := by rfl

/-- Involutive elementary automorphism $\alpha_{k, h} \in \mathrm{RingAut}(B(K))$ for
$h \in \mathbb{G}$ with $k \notin h.\mathrm{vars}$. -/
noncomputable def elementaryAut {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) : RingAut (Booleanization n) :=
  elementaryAutOfBooleanValued k h (isBooleanValued_of_mem_GSet hh) hk

@[simp] theorem elementaryAut_toBooleanization {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) (P : MvPolynomial (Fin n) ℤ) :
    elementaryAut k h hh hk (toBooleanization P) =
      toBooleanization (elementaryEnd k h P) := by rfl

@[simp] theorem elementaryAut_symm {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) :
    (elementaryAut k h hh hk).symm = elementaryAut k h hh hk := by rfl

@[simp] theorem elementaryAut_apply_elementaryAut {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) (p : Booleanization n) :
    elementaryAut k h hh hk (elementaryAut k h hh hk p) = p :=
  (elementaryAut k h hh hk).symm_apply_apply p

/-- Action of $\alpha_{k, h}$ on `Fin n → Bool`, flipping coordinate $k$ iff $h(b) = 1$. -/
noncomputable def elementaryTupleMap {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (b : Fin n → Bool) : Fin n → Bool :=
  if MvPolynomial.eval (boolToRing ℤ b) h = 1 then BooleanFunction.flipCoord k b else b

theorem elementaryTupleMap_def {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (b : Fin n → Bool) :
    elementaryTupleMap k h b =
      if MvPolynomial.eval (boolToRing ℤ b) h = 1 then BooleanFunction.flipCoord k b else b := by
  rfl

private theorem boolToRing_elementaryTupleMap_self_of_bv {n : ℕ} (k : Fin n)
    {h : MvPolynomial (Fin n) ℤ} (hh : IsBooleanValued h) (b : Fin n → Bool) :
    boolToRing ℤ (elementaryTupleMap k h b) k =
      boolToRing ℤ b k + MvPolynomial.eval (boolToRing ℤ b) h -
        2 * boolToRing ℤ b k * MvPolynomial.eval (boolToRing ℤ b) h := by
  rw [elementaryTupleMap_def]
  rcases hh b with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte, add_zero, mul_zero, sub_zero]
  · simp only [h1, ↓reduceIte, boolToRing_apply, BooleanFunction.flipCoord_same]
    cases b k <;> simp

/-- Coordinate-$k$ evaluation formula for `elementaryTupleMap` when $h \in \mathbb{G}$. -/
theorem boolToRing_elementaryTupleMap_self {n : ℕ} (k : Fin n) {h : MvPolynomial (Fin n) ℤ}
    (hh : h ∈ GSet n) (b : Fin n → Bool) :
    boolToRing ℤ (elementaryTupleMap k h b) k =
      boolToRing ℤ b k + MvPolynomial.eval (boolToRing ℤ b) h -
        2 * boolToRing ℤ b k * MvPolynomial.eval (boolToRing ℤ b) h :=
  boolToRing_elementaryTupleMap_self_of_bv k (isBooleanValued_of_mem_GSet hh) b

/-- Off-diagonal coordinates $i \ne k$ are fixed by `elementaryTupleMap`. -/
theorem boolToRing_elementaryTupleMap_of_ne {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (b : Fin n → Bool) {i : Fin n} (hi : i ≠ k) :
    boolToRing ℤ (elementaryTupleMap k h b) i = boolToRing ℤ b i := by
  rw [elementaryTupleMap_def]; split_ifs
  · rw [boolToRing_apply, boolToRing_apply, BooleanFunction.flipCoord_of_ne _ hi]
  · rfl

private theorem eval_elementaryEnd_of_bv {n : ℕ} (k : Fin n) {h : MvPolynomial (Fin n) ℤ}
    (hh : IsBooleanValued h) (P : MvPolynomial (Fin n) ℤ) (b : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) (elementaryEnd k h P) =
      MvPolynomial.eval (boolToRing ℤ (elementaryTupleMap k h b)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P₁ i ih =>
    by_cases hik : i = k
    · subst hik
      simp only [map_mul, map_sub, map_add, elementaryEnd_X_self, eval_X, map_ofNat, ih]
      rw [boolToRing_elementaryTupleMap_self_of_bv i hh b]
    · simp only [map_mul, elementaryEnd_X_of_ne k h hik, eval_X, ih]
      rw [boolToRing_elementaryTupleMap_of_ne k h b hik]

/-- Evaluating $\alpha_{k, h}(P)$ at $b$ equals evaluating $P$ at `elementaryTupleMap k h b`. -/
theorem eval_elementaryEnd {n : ℕ} (k : Fin n) {h : MvPolynomial (Fin n) ℤ}
    (hh : h ∈ GSet n) (P : MvPolynomial (Fin n) ℤ) (b : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ b) (elementaryEnd k h P) =
      MvPolynomial.eval (boolToRing ℤ (elementaryTupleMap k h b)) P :=
  eval_elementaryEnd_of_bv k (isBooleanValued_of_mem_GSet hh) P b

private theorem autPerm_elementaryAutOfBV {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : IsBooleanValued h) (hk : k ∉ h.vars) (b : Fin n → Bool) :
    autBooleanizationEquivPerm n (elementaryAutOfBooleanValued k h hh hk) b =
      elementaryTupleMap k h b := by
  set φ := elementaryAutOfBooleanValued k h hh hk
  have hsymm : (autBooleanizationEquivPerm n φ).symm = autBooleanizationEquivPerm n φ := by
    change (autBooleanizationEquivPerm n φ)⁻¹ = autBooleanizationEquivPerm n φ
    rw [← map_inv]; congr 1
  rw [← hsymm]; ext i
  have hi : boolToRing ℤ ((autBooleanizationEquivPerm n φ).symm b) i =
      boolToRing ℤ (elementaryTupleMap k h b) i := by
    calc boolToRing ℤ ((autBooleanizationEquivPerm n φ).symm b) i
        = evalBool ℤ ((autBooleanizationEquivPerm n φ).symm b) (toBooleanization (X i)) := by
            rw [evalBool_mk, eval_X]
      _ = evalBool ℤ b (φ (toBooleanization (X i))) := (evalBool_ringAutInt φ _ b).symm
      _ = MvPolynomial.eval (boolToRing ℤ b) (elementaryEnd k h (X i)) := by
            rw [elementaryAutOfBooleanValued_toBooleanization, evalBool_mk]
      _ = boolToRing ℤ (elementaryTupleMap k h b) i := by
            rw [eval_elementaryEnd_of_bv k hh, eval_X]
  rw [boolToRing_apply, boolToRing_apply] at hi
  cases h₁ : (autBooleanizationEquivPerm n φ).symm b i <;>
    cases h₂ : elementaryTupleMap k h b i <;> simp [h₁, h₂] at hi ⊢

/-- Under `autBooleanizationEquivPerm`, $\alpha_{k, h}$ acts as `elementaryTupleMap k h`. -/
theorem autBooleanizationEquivPerm_elementaryAut {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) (hk : k ∉ h.vars) (b : Fin n → Bool) :
    autBooleanizationEquivPerm n (elementaryAut k h hh hk) b = elementaryTupleMap k h b :=
  autPerm_elementaryAutOfBV k h (isBooleanValued_of_mem_GSet hh) hk b

/-- Invariance of positive-value counts under $\alpha_{k, h}$. -/
@[simp] theorem positiveCount_elementaryEnd {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) (P : MvPolynomial (Fin n) ℤ) :
    positiveCount (elementaryEnd k h P) = positiveCount P := by
  rw [← quotientPositiveCount_toBooleanization, ← elementaryAut_toBooleanization k h hh hk P,
    quotientPositiveCount_aut, quotientPositiveCount_toBooleanization]

/-- Invariance of zero-value counts under $\alpha_{k, h}$. -/
@[simp] theorem zeroCount_elementaryEnd {n : ℕ} (k : Fin n) (h : MvPolynomial (Fin n) ℤ)
    (hh : h ∈ GSet n) (hk : k ∉ h.vars) (P : MvPolynomial (Fin n) ℤ) :
    zeroCount (elementaryEnd k h P) = zeroCount P := by
  rw [← quotientZeroCount_toBooleanization, ← elementaryAut_toBooleanization k h hh hk P,
    quotientZeroCount_aut, quotientZeroCount_toBooleanization]

/-! ### Generation of $\mathrm{Aut}(B(K))$, Boundary Cases, and Sharp Repair -/

/-- Set of all elementary automorphisms $\alpha_{k, h}$ with $h \in \mathbb{G}$ and
$k \notin h.\mathrm{vars}$. -/
def elementaryAutSet (n : ℕ) : Set (RingAut (Booleanization n)) :=
  {α | ∃ (k : Fin n) (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) (hk : k ∉ h.vars),
    α = elementaryAut k h hh hk}

theorem elementaryAutSet_def (n : ℕ) :
    elementaryAutSet n =
      {α | ∃ (k : Fin n) (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) (hk : k ∉ h.vars),
        α = elementaryAut k h hh hk} := by rfl

theorem elementaryAut_mem_elementaryAutSet {n : ℕ} (k : Fin n)
    (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n) (hk : k ∉ h.vars) :
    elementaryAut k h hh hk ∈ elementaryAutSet n := ⟨k, h, hh, hk, rfl⟩

/-- Extended set of elementary automorphisms $\alpha_{k, h}$ over all semantically
$\{0, 1\}$-valued polynomials $h$ with $k \notin h.\mathrm{vars}$. -/
def elementaryAutSetExtended (n : ℕ) : Set (RingAut (Booleanization n)) :=
  {α | ∃ (k : Fin n) (h : MvPolynomial (Fin n) ℤ) (hh : IsBooleanValued h) (hk : k ∉ h.vars),
    α = elementaryAutOfBooleanValued k h hh hk}

theorem elementaryAutSetExtended_def (n : ℕ) :
    elementaryAutSetExtended n =
      {α | ∃ (k : Fin n) (h : MvPolynomial (Fin n) ℤ) (hh : IsBooleanValued h) (hk : k ∉ h.vars),
        α = elementaryAutOfBooleanValued k h hh hk} := by rfl

private theorem forall_ne_coord_eq_iff {n : ℕ} (k : Fin n) (v u : Fin n → Bool) :
    (∀ i : Fin n, i ≠ k → v i = u i) ↔ v = u ∨ v = BooleanFunction.flipCoord k u := by
  constructor
  · intro h
    by_cases hvk : v k = u k
    · left; ext i; by_cases hik : i = k
      · subst hik; exact hvk
      · exact h i hik
    · right; ext i; by_cases hik : i = k
      · subst hik; rw [BooleanFunction.flipCoord_same]
        cases hv : v i <;> cases hu : u i <;> simp [hv, hu] at hvk ⊢
      · rw [BooleanFunction.flipCoord_of_ne _ hik]; exact h i hik
  · rintro (rfl | rfl)
    · intro _ _; rfl
    · intro i hik; exact BooleanFunction.flipCoord_of_ne u hik

/-- Reduced minterm polynomial $\prod_{i \ne k} \ell_{u, i}(x_i)$ on all coordinates except
$x_k$. -/
noncomputable def erasedMintermPoly {n : ℕ} (k : Fin n) (u : Fin n → Bool) :
    MvPolynomial (Fin n) ℤ :=
  ∏ i ∈ Finset.univ.erase k, literalPoly ℤ u i

theorem erasedMintermPoly_def {n : ℕ} (k : Fin n) (u : Fin n → Bool) :
    erasedMintermPoly k u = ∏ i ∈ Finset.univ.erase k, literalPoly ℤ u i := by rfl

/-- For $n \ge 2$, `erasedMintermPoly k u` belongs to $\mathbb{G}$. -/
theorem erasedMintermPoly_mem_GSet {n : ℕ} (hn : 2 ≤ n) (k : Fin n) (u : Fin n → Bool) :
    erasedMintermPoly k u ∈ GSet n := by
  have hne : (Finset.univ.erase k : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
  rw [erasedMintermPoly_def]
  exact prod_mem_GSet_of_nonempty hne (fun i _ ↦ literalPoly_mem_GSet u i)

/-- The variable $x_k$ does not occur in `erasedMintermPoly k u`. -/
theorem notMem_vars_erasedMintermPoly {n : ℕ} (k : Fin n) (u : Fin n → Bool) :
    k ∉ (erasedMintermPoly k u).vars := by
  intro hk; rw [erasedMintermPoly_def] at hk
  rcases Finset.mem_biUnion.mp (vars_prod (s := Finset.univ.erase k) _ hk) with ⟨i, hi, hik_var⟩
  have hik : i ≠ k := (Finset.mem_erase.mp hi).1
  rw [literalPoly_eq_ite] at hik_var
  split_ifs at hik_var
  · rw [vars_X, Finset.mem_singleton] at hik_var; exact hik hik_var.symm
  · have h1 := vars_one_sub_subset (X i) hik_var
    rw [vars_X, Finset.mem_singleton] at h1; exact hik h1.symm

/-- On any Boolean tuple $v$, `erasedMintermPoly k u` evaluates to $1$ iff
$v = u$ or $v = \mathrm{flipCoord}\ k\ u$. -/
theorem eval_erasedMintermPoly {n : ℕ} (k : Fin n) (u v : Fin n → Bool) :
    MvPolynomial.eval (boolToRing ℤ v) (erasedMintermPoly k u) =
      if v = u ∨ v = BooleanFunction.flipCoord k u then 1 else 0 := by
  rw [erasedMintermPoly_def, map_prod]
  split_ifs with h
  · have hcoord := (forall_ne_coord_eq_iff k v u).mpr h
    refine Finset.prod_eq_one (fun i hi ↦ ?_)
    rw [literalPoly_eq_ite]
    cases hu : u i <;> simp [hcoord i (Finset.mem_erase.mp hi).1, hu]
  · have hnot : ¬ ∀ i : Fin n, i ≠ k → v i = u i :=
      fun hc ↦ h ((forall_ne_coord_eq_iff k v u).mp hc)
    push Not at hnot; rcases hnot with ⟨i, hik, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      (eval_literalPoly_eq_zero_of_ne ℤ hne)

private theorem erasedMintermPoly_isBV {n : ℕ} (k : Fin n) (u : Fin n → Bool) :
    IsBooleanValued (erasedMintermPoly k u) := by
  intro v; rw [eval_erasedMintermPoly]; split_ifs <;> simp

private theorem autPerm_erasedMintermPoly {n : ℕ} (k : Fin n) (u : Fin n → Bool) :
    autBooleanizationEquivPerm n
        (elementaryAutOfBooleanValued k (erasedMintermPoly k u)
          (erasedMintermPoly_isBV k u) (notMem_vars_erasedMintermPoly k u)) =
      Equiv.swap u (BooleanFunction.flipCoord k u) := by
  ext v : 1
  rw [autPerm_elementaryAutOfBV, elementaryTupleMap_def, eval_erasedMintermPoly]
  by_cases hvu : v = u
  · subst hvu; simp [Equiv.swap_apply_left]
  · by_cases hvf : v = BooleanFunction.flipCoord k u
    · subst hvf; simp [Equiv.swap_apply_right, BooleanFunction.flipCoord_flipCoord]
    · simp [hvu, hvf, Equiv.swap_apply_of_ne_of_ne hvu hvf]

private def diffCoords {n : ℕ} (u v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ u i ≠ v i)

private theorem diffCoords_eq_empty_iff {n : ℕ} (u v : Fin n → Bool) :
    diffCoords u v = ∅ ↔ u = v := by
  rw [diffCoords, Finset.filter_eq_empty_iff]; simp [funext_iff]

private theorem diffCoords_flipCoord_of_mem {n : ℕ} {u v : Fin n → Bool} {k : Fin n}
    (hk : k ∈ diffCoords u v) :
    diffCoords (BooleanFunction.flipCoord k u) v = (diffCoords u v).erase k := by
  ext i; simp only [diffCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hik : i = k
  · subst hik; simp only [diffCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [BooleanFunction.flipCoord_same]
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hk ⊢
  · simp [hik, BooleanFunction.flipCoord_of_ne _ hik]

private theorem swap_mem_of_flip_swap_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n → Bool))}
    (hflip : ∀ (k : Fin n) (w : Fin n → Bool), Equiv.swap w (BooleanFunction.flipCoord k w) ∈ H)
    (u v : Fin n → Bool) : Equiv.swap u v ∈ H := by
  suffices ∀ d : ℕ, ∀ u v : Fin n → Bool, (diffCoords u v).card = d → Equiv.swap u v ∈ H from
    this (diffCoords u v).card u v rfl
  intro d; induction d with
  | zero =>
    intro u v hd; rw [Finset.card_eq_zero, diffCoords_eq_empty_iff] at hd
    subst hd; rw [Equiv.swap_self]; exact H.one_mem
  | succ d ih =>
    intro u v hd
    rcases Finset.card_pos.mp (by omega : 0 < (diffCoords u v).card) with ⟨k, hk⟩
    let u' := BooleanFunction.flipCoord k u
    have hcard' : (diffCoords u' v).card = d := by
      rw [diffCoords_flipCoord_of_mem hk, Finset.card_erase_of_mem hk, hd]; rfl
    by_cases hu'v : u' = v
    · rw [← hu'v]; exact hflip k u
    · have huv : u ≠ v := fun heq ↦ by
        rw [← diffCoords_eq_empty_iff] at heq; simp [heq] at hd
      have huu' : u ≠ u' := fun heq ↦ by
        have hku : u k = !u k := by
          simpa [u', BooleanFunction.flipCoord_same] using congrFun heq k
        cases hu : u k <;> simp [hu] at hku
      have hconj : Equiv.swap u u' * Equiv.swap u' v * Equiv.swap u u' = Equiv.swap u v := by
        ext x : 1
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
        split_ifs <;> simp_all
      rw [← hconj]; exact H.mul_mem (H.mul_mem (hflip k u) (ih u' v hcard')) (hflip k u)

private theorem perm_mem_of_swap_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n → Bool))}
    (hswap : ∀ x y : Fin n → Bool, Equiv.swap x y ∈ H)
    (σ : Equiv.Perm (Fin n → Bool)) : σ ∈ H := by
  suffices ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin n → Bool), σ.support.card ≤ m → σ ∈ H from
    this σ.support.card σ le_rfl
  intro m; induction m with
  | zero =>
    intro σ hm; rw [Nat.le_zero, Equiv.Perm.card_support_eq_zero] at hm
    rw [hm]; exact H.one_mem
  | succ m ih =>
    intro σ hm
    by_cases h0 : σ.support.card = 0
    · rw [Equiv.Perm.card_support_eq_zero] at h0; rw [h0]; exact H.one_mem
    · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨x, hx⟩
      let τ := Equiv.swap x (σ x) * σ
      have hlt := Equiv.Perm.card_support_swap_mul (Equiv.Perm.mem_support.mp hx)
      have hσ : Equiv.swap x (σ x) * τ = σ := by
        dsimp [τ]; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
      rw [← hσ]
      exact H.mul_mem (hswap x (σ x)) (ih τ (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hm)))

private theorem closure_eq_top_of_flip_mem {n : ℕ} {S : Set (RingAut (Booleanization n))}
    (hflip : ∀ (k : Fin n) (u : Fin n → Bool),
      ∃ α ∈ S, autBooleanizationEquivPerm n α = Equiv.swap u (BooleanFunction.flipCoord k u)) :
    Subgroup.closure S = ⊤ := by
  rw [eq_top_iff]; intro φ _
  let H := (Subgroup.closure S).map (autBooleanizationEquivPerm n).toMonoidHom
  have hmem : autBooleanizationEquivPerm n φ ∈ H := by
    refine perm_mem_of_swap_mem (swap_mem_of_flip_swap_mem (fun k u ↦ ?_)) _
    rcases hflip k u with ⟨α, hα, hperm⟩
    exact Subgroup.mem_map.mpr ⟨α, Subgroup.subset_closure hα, hperm⟩
  rcases Subgroup.mem_map.mp hmem with ⟨ψ, hψ, hEq⟩
  rwa [← (autBooleanizationEquivPerm n).injective hEq]

/-- For $n \ge 2$, $\mathrm{Aut}(B(K))$ is generated by `elementaryAutSet n`. -/
theorem subgroup_closure_elementaryAutSet_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (elementaryAutSet n) = ⊤ :=
  closure_eq_top_of_flip_mem (fun k u ↦
    ⟨elementaryAut k (erasedMintermPoly k u) (erasedMintermPoly_mem_GSet hn k u)
      (notMem_vars_erasedMintermPoly k u),
      elementaryAut_mem_elementaryAutSet _ _ _ _, autPerm_erasedMintermPoly k u⟩)

/-- For $n = 0$, $\mathrm{Aut}(B(K))$ is trivial and generated by `elementaryAutSet 0`. -/
theorem subgroup_closure_elementaryAutSet_zero : Subgroup.closure (elementaryAutSet 0) = ⊤ :=
  closure_eq_top_of_flip_mem (fun k ↦ k.elim0)

/-- For $n = 1$, every $h \in \mathbb{G}$ depends on $x_0$, so `elementaryAutSet 1 = ∅`. -/
theorem elementaryAutSet_one_eq_empty : elementaryAutSet 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro α ⟨k, h, hh, hk, _⟩
  rcases vars_nonempty_of_mem_GSet hh with ⟨i, hi⟩
  exact hk (Subsingleton.elim i k ▸ hi)

/-- For $n = 1$, the subgroup generated by `elementaryAutSet 1` is trivial. -/
theorem subgroup_closure_elementaryAutSet_one_eq_bot :
    Subgroup.closure (elementaryAutSet 1) = ⊥ := by
  rw [elementaryAutSet_one_eq_empty, Subgroup.closure_empty]

/-- Boundary counterexample at $n = 1$ under the recursive set $\mathbb{G}$:
`Subgroup.closure (elementaryAutSet 1) ≠ ⊤`, omitting the swap $x_0 \mapsto 1 - x_0$. -/
theorem subgroup_closure_elementaryAutSet_one_ne_top :
    Subgroup.closure (elementaryAutSet 1) ≠ ⊤ := by
  rw [subgroup_closure_elementaryAutSet_one_eq_bot]; intro hbot
  let σ : Equiv.Perm (Fin 1 → Bool) := Equiv.swap (fun _ ↦ false) (fun _ ↦ true)
  have hφ1 : (autBooleanizationEquivPerm 1).symm σ = 1 :=
    Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top _)
  have hσ1 : σ = 1 := by simpa using congrArg (autBooleanizationEquivPerm 1) hφ1
  have hEq : (fun _ : Fin 1 ↦ false) = (fun _ ↦ true) := by
    calc (fun _ : Fin 1 ↦ false) = σ (fun _ ↦ false) := by rw [hσ1]; rfl
      _ = (fun _ ↦ true) := Equiv.swap_apply_left _ _
  exact Bool.false_ne_true (congrFun hEq 0)

/-- Sharp repair for all $n \in \mathbb{N}$: allowing all semantically Boolean-valued $h$ with
$k \notin h.\mathrm{vars}$, the elementary automorphisms generate $\mathrm{Aut}(B(K))$. -/
theorem subgroup_closure_elementaryAutSetExtended_eq_top (n : ℕ) :
    Subgroup.closure (elementaryAutSetExtended n) = ⊤ :=
  closure_eq_top_of_flip_mem (fun k u ↦
    ⟨elementaryAutOfBooleanValued k (erasedMintermPoly k u)
      (erasedMintermPoly_isBV k u) (notMem_vars_erasedMintermPoly k u),
      ⟨k, _, _, _, rfl⟩, autPerm_erasedMintermPoly k u⟩)

/-! ### Triangular Sweeps, Variable Permutations, and Private-Key Composition -/

/-- Upper triangular step at $k$: $1$ or $\alpha_{k, h}$ ($h \in \mathbb{G}$,
$\forall j \le k, j \notin h.\mathrm{vars}$). -/
def IsUpperTriangularStep {n : ℕ} (k : Fin n) (α : RingAut (Booleanization n)) : Prop :=
  α = 1 ∨ ∃ (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n)
    (hvars : ∀ j : Fin n, j ≤ k → j ∉ h.vars), α = elementaryAut k h hh (hvars k le_rfl)

theorem isUpperTriangularStep_def {n : ℕ} (k : Fin n) (α : RingAut (Booleanization n)) :
    IsUpperTriangularStep k α ↔
      α = 1 ∨ ∃ (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n)
        (hvars : ∀ j : Fin n, j ≤ k → j ∉ h.vars), α = elementaryAut k h hh (hvars k le_rfl) :=
  Iff.rfl

/-- Lower triangular step at $k$: $1$ or $\alpha_{k, h}$ ($h \in \mathbb{G}$,
$\forall j \ge k, j \notin h.\mathrm{vars}$). -/
def IsLowerTriangularStep {n : ℕ} (k : Fin n) (β : RingAut (Booleanization n)) : Prop :=
  β = 1 ∨ ∃ (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n)
    (hvars : ∀ j : Fin n, k ≤ j → j ∉ h.vars), β = elementaryAut k h hh (hvars k le_rfl)

theorem isLowerTriangularStep_def {n : ℕ} (k : Fin n) (β : RingAut (Booleanization n)) :
    IsLowerTriangularStep k β ↔
      β = 1 ∨ ∃ (h : MvPolynomial (Fin n) ℤ) (hh : h ∈ GSet n)
        (hvars : ∀ j : Fin n, k ≤ j → j ∉ h.vars), β = elementaryAut k h hh (hvars k le_rfl) :=
  Iff.rfl

theorem mem_closure_elementaryAutSet_of_isUpperTriangularStep {n : ℕ} {k : Fin n}
    {α : RingAut (Booleanization n)} (hα : IsUpperTriangularStep k α) :
    α ∈ Subgroup.closure (elementaryAutSet n) := by
  rcases hα with rfl | ⟨h, hh, hvars, rfl⟩
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (elementaryAut_mem_elementaryAutSet k h hh (hvars k le_rfl))

theorem mem_closure_elementaryAutSet_of_isLowerTriangularStep {n : ℕ} {k : Fin n}
    {β : RingAut (Booleanization n)} (hβ : IsLowerTriangularStep k β) :
    β ∈ Subgroup.closure (elementaryAutSet n) := by
  rcases hβ with rfl | ⟨h, hh, hvars, rfl⟩
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (elementaryAut_mem_elementaryAutSet k h hh (hvars k le_rfl))

/-- At `Fin.last m`, the only upper triangular step over $\mathbb{G}$ is the identity. -/
theorem isUpperTriangularStep_last_eq_one {m : ℕ} {α : RingAut (Booleanization (m + 1))}
    (hα : IsUpperTriangularStep (Fin.last m) α) : α = 1 := by
  rcases hα with rfl | ⟨h, hh, hvars, _⟩
  · rfl
  · rcases vars_nonempty_of_mem_GSet hh with ⟨j, hj⟩; exact (hvars j (Fin.le_last j) hj).elim

/-- At `0 : Fin (m + 1)`, the only lower triangular step over $\mathbb{G}$ is the identity. -/
theorem isLowerTriangularStep_zero_eq_one {m : ℕ} {β : RingAut (Booleanization (m + 1))}
    (hβ : IsLowerTriangularStep (0 : Fin (m + 1)) β) : β = 1 := by
  rcases hβ with rfl | ⟨h, hh, hvars, _⟩
  · rfl
  · rcases vars_nonempty_of_mem_GSet hh with ⟨j, hj⟩; exact (hvars j (Fin.zero_le j) hj).elim

/-- Sequential composition of automorphisms of $B(K)$, applying the head of the list first. -/
noncomputable def composeSteps {n : ℕ} :
    List (RingAut (Booleanization n)) → RingAut (Booleanization n) :=
  List.foldl (fun acc step ↦ step * acc) 1

theorem composeSteps_def {n : ℕ} (L : List (RingAut (Booleanization n))) :
    composeSteps L = L.foldl (fun acc step ↦ step * acc) 1 := by rfl

@[simp] theorem composeSteps_nil {n : ℕ} :
    composeSteps ([] : List (RingAut (Booleanization n))) = 1 := by rfl

private theorem foldl_mul_eq {n : ℕ} (L : List (RingAut (Booleanization n)))
    (acc : RingAut (Booleanization n)) :
    L.foldl (fun a step ↦ step * a) acc = L.foldl (fun a step ↦ step * a) 1 * acc := by
  induction L generalizing acc with
  | nil => simp
  | cons s rest ih => simp only [List.foldl_cons, mul_one]; rw [ih (s * acc), ih s, mul_assoc]

theorem composeSteps_cons {n : ℕ} (s : RingAut (Booleanization n))
    (rest : List (RingAut (Booleanization n))) :
    composeSteps (s :: rest) = composeSteps rest * s := by
  rw [composeSteps_def, List.foldl_cons, mul_one, foldl_mul_eq]; rfl

private theorem composeSteps_mem_subgroup {n : ℕ} {H : Subgroup (RingAut (Booleanization n))}
    {L : List (RingAut (Booleanization n))} (hL : ∀ s ∈ L, s ∈ H) : composeSteps L ∈ H := by
  induction L with
  | nil => rw [composeSteps_nil]; exact H.one_mem
  | cons s rest ih =>
    rw [composeSteps_cons]
    exact H.mul_mem (ih (fun t ht ↦ hL t (List.mem_cons_of_mem s ht))) (hL s List.mem_cons_self)

/-- Full upper triangular automorphism composing steps for $k = 0, \ldots, n - 1$. -/
def IsUpperTriangularAut {n : ℕ} (α : RingAut (Booleanization n)) : Prop :=
  ∃ steps : Fin n → RingAut (Booleanization n),
    (∀ k : Fin n, IsUpperTriangularStep k (steps k)) ∧
      α = composeSteps ((List.finRange n).map steps)

theorem isUpperTriangularAut_def {n : ℕ} (α : RingAut (Booleanization n)) :
    IsUpperTriangularAut α ↔
      ∃ steps : Fin n → RingAut (Booleanization n),
        (∀ k : Fin n, IsUpperTriangularStep k (steps k)) ∧
          α = composeSteps ((List.finRange n).map steps) := Iff.rfl

/-- Full lower triangular automorphism composing steps for $k = n - 1, \ldots, 0$. -/
def IsLowerTriangularAut {n : ℕ} (β : RingAut (Booleanization n)) : Prop :=
  ∃ steps : Fin n → RingAut (Booleanization n),
    (∀ k : Fin n, IsLowerTriangularStep k (steps k)) ∧
      β = composeSteps ((List.finRange n).reverse.map steps)

theorem isLowerTriangularAut_def {n : ℕ} (β : RingAut (Booleanization n)) :
    IsLowerTriangularAut β ↔
      ∃ steps : Fin n → RingAut (Booleanization n),
        (∀ k : Fin n, IsLowerTriangularStep k (steps k)) ∧
          β = composeSteps ((List.finRange n).reverse.map steps) := Iff.rfl

/-- Every full upper triangular automorphism lies in `Subgroup.closure (elementaryAutSet n)`. -/
theorem mem_closure_elementaryAutSet_of_isUpperTriangularAut {n : ℕ}
    {α : RingAut (Booleanization n)} (hα : IsUpperTriangularAut α) :
    α ∈ Subgroup.closure (elementaryAutSet n) := by
  rcases hα with ⟨steps, hsteps, rfl⟩
  refine composeSteps_mem_subgroup (fun s hs ↦ ?_)
  rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
  exact mem_closure_elementaryAutSet_of_isUpperTriangularStep (hsteps k)

/-- Every full lower triangular automorphism lies in `Subgroup.closure (elementaryAutSet n)`. -/
theorem mem_closure_elementaryAutSet_of_isLowerTriangularAut {n : ℕ}
    {β : RingAut (Booleanization n)} (hβ : IsLowerTriangularAut β) :
    β ∈ Subgroup.closure (elementaryAutSet n) := by
  rcases hβ with ⟨steps, hsteps, rfl⟩
  refine composeSteps_mem_subgroup (fun s hs ↦ ?_)
  rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
  exact mem_closure_elementaryAutSet_of_isLowerTriangularStep (hsteps k)

/-- Permutation of `Fin n → Bool` induced by permuting variable indices via $\pi$. -/
def varPermTupleEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Bool) where
  toFun b i := b (π.symm i)
  invFun b i := b (π i)
  left_inv b := by ext i; simp
  right_inv b := by ext i; simp

@[simp] theorem varPermTupleEquiv_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (b : Fin n → Bool) (i : Fin n) : varPermTupleEquiv π b i = b (π.symm i) := by rfl

@[simp] theorem varPermTupleEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (b : Fin n → Bool) (i : Fin n) : (varPermTupleEquiv π).symm b i = b (π i) := by rfl

/-- Automorphism of $B(K)$ induced by a variable permutation $\pi$. -/
noncomputable def varPermAut {n : ℕ} (π : Equiv.Perm (Fin n)) : RingAut (Booleanization n) :=
  (autBooleanizationEquivPerm n).symm (varPermTupleEquiv π)

theorem varPermAut_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    varPermAut π = (autBooleanizationEquivPerm n).symm (varPermTupleEquiv π) := by rfl

@[simp] theorem varPermAut_toBooleanization_X {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    varPermAut π (toBooleanization (X i)) = toBooleanization (X (π i)) := by
  apply ext_evalBool ℤ; intro b
  rw [varPermAut_def, evalBool_ringAutIntEquivPerm_symm, evalBool_mk, evalBool_mk,
    eval_X, eval_X, boolToRing_apply, boolToRing_apply, varPermTupleEquiv_symm_apply]

/-- Composed private-key automorphism $\varphi = \alpha \beta \pi$, applying $\alpha$,
then $\beta$, then $\pi$. -/
noncomputable def composedPrivateAut {n : ℕ} (α β : RingAut (Booleanization n))
    (π : Equiv.Perm (Fin n)) : RingAut (Booleanization n) := (varPermAut π) * β * α

theorem composedPrivateAut_def {n : ℕ} (α β : RingAut (Booleanization n))
    (π : Equiv.Perm (Fin n)) : composedPrivateAut α β π = (varPermAut π) * β * α := by rfl

@[simp] theorem composedPrivateAut_apply {n : ℕ} (α β : RingAut (Booleanization n))
    (π : Equiv.Perm (Fin n)) (p : Booleanization n) :
    composedPrivateAut α β π p = varPermAut π (β (α p)) := by rfl

/-- The composed private-key automorphism preserves positive-value counts on Boolean tuples. -/
theorem positiveCount_composedPrivateAut {n : ℕ} (α β : RingAut (Booleanization n))
    (π : Equiv.Perm (Fin n)) (p : Booleanization n) :
    quotientPositiveCount (composedPrivateAut α β π p) = quotientPositiveCount p :=
  quotientPositiveCount_aut (composedPrivateAut α β π) p

/-- The composed private-key automorphism preserves zero-value counts on Boolean tuples. -/
theorem zeroCount_composedPrivateAut {n : ℕ} (α β : RingAut (Booleanization n))
    (π : Equiv.Perm (Fin n)) (p : Booleanization n) :
    quotientZeroCount (composedPrivateAut α β π p) = quotientZeroCount p :=
  quotientZeroCount_aut (composedPrivateAut α β π) p

end Papers.arxiv_2306_11303
