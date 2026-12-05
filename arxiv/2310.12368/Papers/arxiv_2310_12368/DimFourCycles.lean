module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2310_12368.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Cycle Partitions (`μ = {2, 2}` and `μ = {4}`)

Fixed-point characterizations, explicit block and row-circulant decompositions, exact fixed-matrix
counts `b({2, 2}, t)` and `b({4}, t)`, closed-form Burnside contributions `B({2, 2})` and
`B({4})`, and normalized terms `b_3, b_3', b_4, b_4'` from Subsections 6.4 and 6.5 of Yangjiang Wei
and Yi Ming Zou, *Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`,
Linear Algebra Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Partition `μ = {2, 2}` (`part22`)**: `Part22TrivialTuple`, `part22TrivialTuple_def`,
  `Part22CubeRootTuple`, `part22CubeRootTuple_def`, `part22CubeRootTuple_iff_isPrimitiveRoot`,
  `fixedMatrixCount_part22_eq_zero_of_not`, `fixedMatrixCount_part22_of_trivialTuple`,
  `fixedMatrixCount_part22_of_cubeRootTuple`, `fixedMatrixCount_part22_ne_zero_iff`,
  `partitionContribution_part22`, `partitionContribution_part22_div`
- **Partition `μ = {4}` (`part4`)**: `fixedMatrixCount_part4_eq_zero_of_prod_ne_one`,
  `fixedByPart4EquivRowCirculant`, `isUnit_rowCirculant_fin4_iff_char_two`,
  `irreducible_X_sq_add_one_of_not_four_dvd`, `isUnit_rowCirculant_fin4_iff_of_not_four_dvd`,
  `card_isUnit_rowCirculant_fin4`, `fixedMatrixCount_part4_of_prod_eq_one`,
  `fixedMatrixCount_part4_ne_zero_iff`, `partitionContribution_part4`,
  `partitionContribution_part4_div`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Subsection 6.4: `fixedMatrixCount_part22_eq_zero_of_not`.
  - Subsection 6.4, Case (6.4a): `Part22TrivialTuple`, `part22TrivialTuple_def`,
    `fixedMatrixCount_part22_of_trivialTuple`.
  - Subsection 6.4, Case (6.4b): `Part22CubeRootTuple`, `part22CubeRootTuple_def`,
    `part22CubeRootTuple_iff_isPrimitiveRoot`, `fixedMatrixCount_part22_of_cubeRootTuple`,
    `fixedMatrixCount_part22_ne_zero_iff`.
  - Subsection 6.4 & Summary: `partitionContribution_part22`,
    `partitionContribution_part22_div`.
  - Subsection 6.5:
    `fixedMatrixCount_part4_eq_zero_of_prod_ne_one`, `fixedByPart4EquivRowCirculant`,
    `isUnit_rowCirculant_fin4_iff_char_two`, `irreducible_X_sq_add_one_of_not_four_dvd`,
    `isUnit_rowCirculant_fin4_iff_of_not_four_dvd`, `card_isUnit_rowCirculant_fin4`,
    `fixedMatrixCount_part4_of_prod_eq_one`, `fixedMatrixCount_part4_ne_zero_iff`.
  - Subsection 6.5 & Summary: `partitionContribution_part4`,
    `partitionContribution_part4_div`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix Polynomial

/-! ### 1. Finite-field, root-of-unity, and `4 × 4` matrix helpers -/

private lemma card_gt_one (F : Type u) [Field F] [Fintype F] : 1 < Fintype.card F :=
  Fintype.one_lt_card

private lemma card_sub_one_rat_ne_zero (F : Type u) [Field F] [Fintype F] :
    ((Fintype.card F : ℚ) - 1) ≠ 0 := by
  have hq : (1 : ℚ) < Fintype.card F := by exact_mod_cast card_gt_one F
  linarith

private lemma nat_card_units_eq (F : Type u) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical rw [Nat.card_eq_fintype_card, Fintype.card_units]

private lemma two_eq_zero_of_ringChar_eq_two {F : Type u} [Field F]
    (hchar : ringChar F = 2) : (2 : F) = 0 := by
  have h := ringChar.spec F 2; rw [hchar] at h; exact mod_cast h.mpr dvd_rfl

private lemma two_ne_zero_of_ringChar_ne_two {F : Type u} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := fun h0 ↦ by
  let _ := Fintype.ofFinite F
  obtain ⟨p, _, _, hp, _⟩ := FiniteField.card' F
  have hprime : (ringChar F).Prime := by rwa [ringChar.eq F p]
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by exact_mod_cast h0)
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hge := hprime.two_le
  omega

private lemma isPrimitiveRoot_coe_units_iff_orderOf {F : Type u} [Field F] (u : Fˣ) (k : ℕ) :
    IsPrimitiveRoot (u : F) k ↔ orderOf u = k := by
  rw [IsPrimitiveRoot.coe_units_iff]
  refine ⟨fun h ↦ Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr h.pow_eq_one)
    (h.dvd_of_pow_eq_one (orderOf u) (pow_orderOf_eq_one u)), ?_⟩
  rintro rfl; exact ⟨pow_orderOf_eq_one u, fun l hl ↦ orderOf_dvd_iff_pow_eq_one.mpr hl⟩

private lemma orderOf_unit_eq_prime_iff {G : Type*} [Group G] {u : G} {r : ℕ} (hr : r.Prime) :
    orderOf u = r ↔ u ^ r = 1 ∧ u ≠ 1 := by
  have : Fact r.Prime := ⟨hr⟩; exact orderOf_eq_prime_iff

private lemma eq_one_of_eq_sq {G : Type*} [Group G] {u : G} (h : u = u ^ 2) : u = 1 :=
  mul_left_cancel (a := u) (by rw [mul_one, ← sq]; exact h.symm)

private lemma nat_card_orderOf_units_eq (F : Type u) [Field F] [Fintype F] (d : ℕ) :
    Nat.card { u : Fˣ // orderOf u = d } =
      if d ∣ (Fintype.card F - 1) then d.totient else 0 := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units (α := F)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  split_ifs with hdvd
  · rw [← hcard] at hdvd; exact IsCyclic.card_orderOf_eq_totient hdvd
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu; exact hdvd (hcard ▸ hu ▸ orderOf_dvd_card)

private lemma sum_fin4 {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_three]; rfl

private lemma gl_val_det_ne_zero {n : ℕ} {F : Type u} [Field F] (A : GL (Fin n) F) :
    A.val.det ≠ 0 := by
  refine left_ne_zero_of_mul_eq_one (b := A⁻¹.val.det) ?_
  rw [← Matrix.det_mul]; change (A * A⁻¹).val.det = 1; simp

private lemma gl_not_forall_row_eq_zero {n : ℕ} {F : Type u} [Field F]
    (A : GL (Fin n) F) (i : Fin n) (hrow : ∀ j : Fin n, A.val i j = 0) : False := by
  have h1 : (A * A⁻¹).val i i = 1 := by simp
  rw [Units.val_mul, Matrix.mul_apply] at h1
  have h0 : ∑ j : Fin n, A.val i j * A⁻¹.val j i = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]
  rw [h0] at h1; exact zero_ne_one h1

private noncomputable def glOfDetNeZero {n : ℕ} {F : Type u} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) : GL (Fin n) F :=
  Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hdet)

@[simp] private lemma glOfDetNeZero_val {n : ℕ} {F : Type u} [Field F]
    (M : Matrix (Fin n) (Fin n) F) (hdet : M.det ≠ 0) : (glOfDetNeZero M hdet).val = M := rfl

private lemma card_gl2_eq (F : Type u) [Field F] [Fintype F] :
    Nat.card (GL (Fin 2) F) =
      (Fintype.card F ^ 2 - 1) * (Fintype.card F ^ 2 - Fintype.card F) := by
  rw [Matrix.card_GL_field, Fin.prod_univ_two]
  simp [pow_zero, pow_one]

private lemma diagMatrixOfUnits_mul_apply {n : ℕ} {R : Type u} [Semiring R]
    (t : Fin n → Rˣ) (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (diagMatrixOfUnits t * M) i j = (t i : R) * M i j := by
  rw [diagMatrixOfUnits_def, Matrix.diagonal_mul]

private lemma mul_diagMatrixOfUnits_apply {n : ℕ} {R : Type u} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (t : Fin n → Rˣ) (i j : Fin n) :
    (M * diagMatrixOfUnits t) i j = M i j * (t j : R) := by
  rw [diagMatrixOfUnits_def, Matrix.mul_diagonal]

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, sum_fin4]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧ (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
      (Fin.succ (2 : Fin 3) = (3 : Fin 4)) := by decide
  have ha0 : ((0 : Fin 4).succAbove 0 = 1) ∧ ((0 : Fin 4).succAbove 1 = 2) ∧
      ((0 : Fin 4).succAbove 2 = 3) := by decide
  have ha1 : ((1 : Fin 4).succAbove 0 = 0) ∧ ((1 : Fin 4).succAbove 1 = 2) ∧
      ((1 : Fin 4).succAbove 2 = 3) := by decide
  have ha2 : ((2 : Fin 4).succAbove 0 = 0) ∧ ((2 : Fin 4).succAbove 1 = 1) ∧
      ((2 : Fin 4).succAbove 2 = 3) := by decide
  have ha3 : ((3 : Fin 4).succAbove 0 = 0) ∧ ((3 : Fin 4).succAbove 1 = 1) ∧
      ((3 : Fin 4).succAbove 2 = 2) := by decide
  simp only [hs.1, hs.2.1, hs.2.2, ha0.1, ha0.2.1, ha0.2.2, ha1.1, ha1.2.1, ha1.2.2,
    ha2.1, ha2.2.1, ha2.2.2, ha3.1, ha3.2.1, ha3.2.2, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

/-! ### 2. Subsection 6.4: The case `μ = {2, 2}` -/

/-- Trivial cycle-product condition for `μ = {2, 2}`: `t_0 t_1 = 1` and `t_2 t_3 = 1`. -/
def Part22TrivialTuple {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  t 0 * t 1 = 1 ∧ t 2 * t 3 = 1

theorem part22TrivialTuple_def {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    Part22TrivialTuple t = (t 0 * t 1 = 1 ∧ t 2 * t 3 = 1) := by rfl

/-- Primitive cube-root cycle-product condition for `μ = {2, 2}`: `t_0 t_1 ≠ 1` satisfies
`(t_0 t_1)^3 = 1` and `t_2 t_3 = (t_0 t_1)^2`. -/
def Part22CubeRootTuple {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  t 0 * t 1 ≠ 1 ∧ (t 0 * t 1) ^ 3 = 1 ∧ t 2 * t 3 = (t 0 * t 1) ^ 2

theorem part22CubeRootTuple_def {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    Part22CubeRootTuple t =
      (t 0 * t 1 ≠ 1 ∧ (t 0 * t 1) ^ 3 = 1 ∧ t 2 * t 3 = (t 0 * t 1) ^ 2) := by rfl

theorem part22CubeRootTuple_iff_isPrimitiveRoot {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    Part22CubeRootTuple t ↔
      IsPrimitiveRoot ((t 0 * t 1 : Fˣ) : F) 3 ∧ t 2 * t 3 = (t 0 * t 1) ^ 2 := by
  rw [part22CubeRootTuple_def, isPrimitiveRoot_coe_units_iff_orderOf,
    orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)]
  tauto

private lemma permOfPartition_part22_vals :
    let σ := permOfPartition part22
    σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 3 ∧ σ 3 = 2 := by
  dsimp only; rw [permOfPartition_part22]; decide

private lemma part22_block_zero {F : Type u} [Field F] {t : Fin 4 → Fˣ} {A : GL (Fin 4) F}
    (hA : A ∈ MulAction.fixedBy (GL (Fin 4) F)
      (MulOpposite.op (monomialElem (permOfPartition part22) t)))
    (i j : Fin 4) :
    let σ := permOfPartition part22
    (((t i * t (σ i) : Fˣ) : F) - (((t j * t (σ j)) ^ 2 : Fˣ) : F)) * A.val i j = 0 := by
  rw [mem_fixedBy_monomialElem_iff] at hA
  let σ := permOfPartition part22
  have hσ2 : ∀ x : Fin 4, σ (σ x) = x := by
    dsimp only [σ]; rw [permOfPartition_part22]; decide
  have e1 : (t i : F) * A.val i j = A.val (σ i) (σ j) * (t j : F) ^ 2 := hA i j
  have e2 : (t (σ i) : F) * A.val (σ i) (σ j) = A.val i j * (t (σ j) : F) ^ 2 := by
    have h := hA (σ i) (σ j); rwa [hσ2 i, hσ2 j] at h
  dsimp only
  simp only [Units.val_pow_eq_pow_val, Units.val_mul]
  linear_combination (t (σ i) : F) * e1 + (t j : F) ^ 2 * e2

private lemma part22_cycleProd_eq {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    let σ := permOfPartition part22
    (t 0 * t (σ 0) = t 0 * t 1) ∧ (t 1 * t (σ 1) = t 0 * t 1) ∧
    (t 2 * t (σ 2) = t 2 * t 3) ∧ (t 3 * t (σ 3) = t 2 * t 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := permOfPartition_part22_vals
  dsimp only; rw [h0, h1, h2, h3]
  exact ⟨rfl, mul_comm _ _, rfl, mul_comm _ _⟩

/-- Outside `Part22TrivialTuple` and `Part22CubeRootTuple`, the fixed-matrix count `b({2, 2}, t)`
vanishes. -/
theorem fixedMatrixCount_part22_eq_zero_of_not {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    (hna : ¬ Part22TrivialTuple t) (hnb : ¬ Part22CubeRootTuple t) :
    fixedMatrixCount F part22 t = 0 := by
  rw [fixedMatrixCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨A, hA⟩ ↦ ?_⟩)
  obtain ⟨cp0, cp1, cp2, cp3⟩ := part22_cycleProd_eq t
  have hzero_of : ∀ (i j : Fin 4),
      t i * t (permOfPartition part22 i) ≠ (t j * t (permOfPartition part22 j)) ^ 2 →
      A.val i j = 0 := fun i j hne ↦
    (mul_eq_zero.mp (part22_block_zero hA i j)).resolve_left fun hs ↦
      hne (Units.ext (sub_eq_zero.mp hs))
  by_cases hp01 : t 0 * t 1 = 1
  · have hp23 : t 2 * t 3 ≠ 1 := fun h ↦ hna ⟨hp01, h⟩
    refine gl_not_forall_row_eq_zero A 2 fun j ↦ hzero_of 2 j ?_
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [cp2, cp0, hp01, one_pow]; exact hp23
    · rw [cp2, cp1, hp01, one_pow]; exact hp23
    · rw [cp2]; exact fun h ↦ hp23 (eq_one_of_eq_sq h)
    · rw [cp2, cp3]; exact fun h ↦ hp23 (eq_one_of_eq_sq h)
  · by_cases hrel1 : t 0 * t 1 = (t 2 * t 3) ^ 2
    · have hp23_ne1 : t 2 * t 3 ≠ 1 := fun h ↦ hp01 (by rw [hrel1, h, one_pow])
      have hrel2 : t 2 * t 3 ≠ (t 0 * t 1) ^ 2 := fun h2 ↦ hnb ⟨hp01, by
        have h4 : (t 0 * t 1) ^ 4 = t 0 * t 1 := by
          calc (t 0 * t 1) ^ 4 = ((t 0 * t 1) ^ 2) ^ 2 := by group
            _ = t 0 * t 1 := by rw [← h2, ← hrel1]
        exact mul_left_cancel (a := t 0 * t 1) (by
          calc (t 0 * t 1) * (t 0 * t 1) ^ 3 = (t 0 * t 1) ^ 4 := by group
            _ = (t 0 * t 1) * 1 := by rw [h4, mul_one]), h2⟩
      refine gl_not_forall_row_eq_zero A 2 fun j ↦ hzero_of 2 j ?_
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [cp2, cp0]; exact hrel2
      · rw [cp2, cp1]; exact hrel2
      · rw [cp2]; exact fun h ↦ hp23_ne1 (eq_one_of_eq_sq h)
      · rw [cp2, cp3]; exact fun h ↦ hp23_ne1 (eq_one_of_eq_sq h)
    · refine gl_not_forall_row_eq_zero A 0 fun j ↦ hzero_of 0 j ?_
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [cp0]; exact fun h ↦ hp01 (eq_one_of_eq_sq h)
      · rw [cp0, cp1]; exact fun h ↦ hp01 (eq_one_of_eq_sq h)
      · rw [cp0, cp2]; exact hrel1
      · rw [cp0, cp3]; exact hrel1

private def mkPart22BlockMatrix {R : Type u} (p : (R × R × R × R) × (R × R × R × R)) :
    Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦
    if i = 0 then
      (if j = 0 then p.1.1 else if j = 1 then p.1.2.1 else if j = 2 then p.1.2.2.1 else p.1.2.2.2)
    else if i = 1 then
      (if j = 0 then p.1.2.1 else if j = 1 then p.1.1 else if j = 2 then p.1.2.2.2 else p.1.2.2.1)
    else if i = 2 then
      (if j = 0 then p.2.1 else if j = 1 then p.2.2.1 else if j = 2 then p.2.2.2.1 else p.2.2.2.2)
    else
      (if j = 0 then p.2.2.1 else if j = 1 then p.2.1 else if j = 2 then p.2.2.2.2 else p.2.2.2.1)

private lemma det_mkPart22BlockMatrix {R : Type u} [CommRing R]
    (a b c d a' b' c' d' : R) :
    (mkPart22BlockMatrix ((a, b, c, d), (a', b', c', d'))).det =
      ((a - b) * (c' - d') - (a' - b') * (c - d)) *
        ((a + b) * (c' + d') - (a' + b') * (c + d)) := by
  rw [det_fin_four]
  simp only [mkPart22BlockMatrix, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

private lemma det_fin2_of {R : Type u} [CommRing R] (x y z w : R) :
    !![x, y; z, w].det = x * w - y * z := by
  rw [Matrix.det_fin_two]; rfl

private lemma eq_mkPart22BlockMatrix_of_sym {R : Type u} (M : Matrix (Fin 4) (Fin 4) R)
    (hsym : ∀ i j : Fin 4,
      M i j = M (permOfPartition part22 i) (permOfPartition part22 j)) :
    M = mkPart22BlockMatrix
      ((M 0 0, M 0 1, M 0 2, M 0 3), (M 2 0, M 2 1, M 2 2, M 2 3)) := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ := permOfPartition_part22_vals
  have h10 := hsym 1 0; rw [hs1, hs0] at h10
  have h11 := hsym 1 1; rw [hs1] at h11
  have h12 := hsym 1 2; rw [hs1, hs2] at h12
  have h13 := hsym 1 3; rw [hs1, hs3] at h13
  have h30 := hsym 3 0; rw [hs3, hs0] at h30
  have h31 := hsym 3 1; rw [hs3, hs1] at h31
  have h32 := hsym 3 2; rw [hs3, hs2] at h32
  have h33 := hsym 3 3; rw [hs3] at h33
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkPart22BlockMatrix,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
    first | exact h10 | exact h11 | exact h12 | exact h13 |
      exact h30 | exact h31 | exact h32 | exact h33

/-- Fixed-matrix count `b({2, 2}, t)` for `Part22TrivialTuple t`: `q^5 (q - 1)^2 (q + 1)` if
`ringChar F = 2` and `q^2 (q - 1)^4 (q + 1)^2` if `ringChar F ≠ 2`. -/
theorem fixedMatrixCount_part22_of_trivialTuple {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : Part22TrivialTuple t) :
    fixedMatrixCount F part22 t =
      let q := Fintype.card F
      if ringChar F = 2 then q ^ 5 * (q - 1) ^ 2 * (q + 1)
      else q ^ 2 * (q - 1) ^ 4 * (q + 1) ^ 2 := by
  rw [fixedMatrixCount_def]
  obtain ⟨ht01, ht23⟩ := ht
  let σ := permOfPartition part22
  obtain ⟨hs0, hs1, hs2, hs3⟩ := permOfPartition_part22_vals
  let r : Fin 4 → Fˣ := ![1, t 0, 1, t 2]
  let c : Fin 4 → Fˣ := fun j ↦ (r j ^ 2)⁻¹
  let L : GL (Fin 4) F := diagGL 4 F r
  let R : GL (Fin 4) F := diagGL 4 F c
  have hr_rel : ∀ i : Fin 4, t i * r i = r (σ i) := fun i ↦ by
    fin_cases i
    · change t 0 * r 0 = r (σ 0); rw [hs0]; dsimp [r]; exact mul_one _
    · change t 1 * r 1 = r (σ 1); rw [hs1]; dsimp [r]; rw [mul_comm, ht01]
    · change t 2 * r 2 = r (σ 2); rw [hs2]; dsimp [r]; exact mul_one _
    · change t 3 * r 3 = r (σ 3); rw [hs3]; dsimp [r]; rw [mul_comm, ht23]
  have hc_rel : ∀ j : Fin 4, c j = c (σ j) * t j ^ 2 := fun j ↦ by
    dsimp only [c]; rw [← hr_rel j, mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hLR_apply : ∀ (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4),
      (L.val * M * R.val) i j = (r i : F) * M i j * (c j : F) := fun M i j ↦ by
    dsimp only [L, R]
    rw [diagGL_val, diagGL_val, mul_diagMatrixOfUnits_apply, diagMatrixOfUnits_mul_apply]
  let P8 := { p : (F × F × F × F) × (F × F × F × F) // (mkPart22BlockMatrix p).det ≠ 0 }
  have hmk_sym : ∀ p : (F × F × F × F) × (F × F × F × F), ∀ i j : Fin 4,
      mkPart22BlockMatrix p (σ i) (σ j) = mkPart22BlockMatrix p i j := by
    intro p i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, σ, hs0, hs1, hs2, hs3,
        mkPart22BlockMatrix, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hB_eq : ∀ A : GL (Fin 4) F,
      A ∈ MulAction.fixedBy (GL (Fin 4) F) (MulOpposite.op (monomialElem σ t)) →
      (L⁻¹ * A * R⁻¹).val = mkPart22BlockMatrix
        (((L⁻¹ * A * R⁻¹).val 0 0, (L⁻¹ * A * R⁻¹).val 0 1,
          (L⁻¹ * A * R⁻¹).val 0 2, (L⁻¹ * A * R⁻¹).val 0 3),
         ((L⁻¹ * A * R⁻¹).val 2 0, (L⁻¹ * A * R⁻¹).val 2 1,
          (L⁻¹ * A * R⁻¹).val 2 2, (L⁻¹ * A * R⁻¹).val 2 3)) := by
    intro A hA; rw [mem_fixedBy_monomialElem_iff] at hA
    let B : GL (Fin 4) F := L⁻¹ * A * R⁻¹
    have hAB : A.val = L.val * B.val * R.val :=
      congrArg Units.val (show A = L * B * R by dsimp [B]; group)
    refine eq_mkPart22BlockMatrix_of_sym B.val fun i j ↦ ?_
    have eq1 := hA i j; rw [hAB, hLR_apply, hLR_apply] at eq1
    have htr : (t i : F) * (r i : F) = (r (σ i) : F) := by
      simpa [Units.val_mul] using congrArg Units.val (hr_rel i)
    have hct : (c j : F) = (c (σ j) : F) * (t j : F) ^ 2 := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val (hc_rel j)
    have eq2 : (r (σ i) : F) * B.val i j * ((c (σ j) : F) * (t j : F) ^ 2) =
        (r (σ i) : F) * B.val (σ i) (σ j) * ((c (σ j) : F) * (t j : F) ^ 2) := by
      calc (r (σ i) : F) * B.val i j * ((c (σ j) : F) * (t j : F) ^ 2)
          = ((t i : F) * (r i : F)) * B.val i j * (c j : F) := by rw [htr, ← hct]
        _ = (r (σ i) : F) * B.val (σ i) (σ j) * ((c (σ j) : F) * (t j : F) ^ 2) := by
            linear_combination eq1
    exact mul_left_cancel₀ (r (σ i)).ne_zero
      (mul_right_cancel₀ (mul_ne_zero (c (σ j)).ne_zero (pow_ne_zero 2 (t j).ne_zero)) eq2)
  let eFixed : P8 ≃ MulAction.fixedBy (GL (Fin 4) F) (MulOpposite.op (monomialElem σ t)) :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨L * glOfDetNeZero (mkPart22BlockMatrix p) hp * R, by
          rw [mem_fixedBy_monomialElem_iff]; intro i j
          change (t i : F) * (L.val * (mkPart22BlockMatrix p) * R.val) i j =
            (L.val * (mkPart22BlockMatrix p) * R.val) (σ i) (σ j) * (t j : F) ^ 2
          rw [hLR_apply, hLR_apply, hmk_sym p i j]
          have htr : (t i : F) * (r i : F) = (r (σ i) : F) := by
            simpa [Units.val_mul] using congrArg Units.val (hr_rel i)
          have hct : (c j : F) = (c (σ j) : F) * (t j : F) ^ 2 := by
            simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val (hc_rel j)
          calc (t i : F) * ((r i : F) * mkPart22BlockMatrix p i j * (c j : F))
              = ((t i : F) * (r i : F)) * mkPart22BlockMatrix p i j * (c j : F) := by ring
            _ = (r (σ i) : F) * mkPart22BlockMatrix p i j *
                  ((c (σ j) : F) * (t j : F) ^ 2) := by rw [htr, ← hct]
            _ = (r (σ i) : F) * mkPart22BlockMatrix p i j * (c (σ j) : F) * (t j : F) ^ 2 := by
                  ring⟩
      invFun := fun ⟨A, hA⟩ ↦
        ⟨(((L⁻¹ * A * R⁻¹).val 0 0, (L⁻¹ * A * R⁻¹).val 0 1,
            (L⁻¹ * A * R⁻¹).val 0 2, (L⁻¹ * A * R⁻¹).val 0 3),
          ((L⁻¹ * A * R⁻¹).val 2 0, (L⁻¹ * A * R⁻¹).val 2 1,
            (L⁻¹ * A * R⁻¹).val 2 2, (L⁻¹ * A * R⁻¹).val 2 3)),
          hB_eq A hA ▸ gl_val_det_ne_zero (L⁻¹ * A * R⁻¹)⟩
      left_inv := fun ⟨⟨⟨a, b, c₀, d⟩, ⟨a', b', c', d'⟩⟩, hp⟩ ↦ by
        have hsimp : L⁻¹ * (L * glOfDetNeZero
            (mkPart22BlockMatrix ((a, b, c₀, d), (a', b', c', d'))) hp * R) * R⁻¹ =
            glOfDetNeZero (mkPart22BlockMatrix ((a, b, c₀, d), (a', b', c', d'))) hp := by group
        ext <;>
          (dsimp only; rw [hsimp, glOfDetNeZero_val]; rfl)
      right_inv := fun ⟨A, hA⟩ ↦ by
        ext1; dsimp only
        have hunit : ∀ hd : (mkPart22BlockMatrix
            (((L⁻¹ * A * R⁻¹).val 0 0, (L⁻¹ * A * R⁻¹).val 0 1,
              (L⁻¹ * A * R⁻¹).val 0 2, (L⁻¹ * A * R⁻¹).val 0 3),
             ((L⁻¹ * A * R⁻¹).val 2 0, (L⁻¹ * A * R⁻¹).val 2 1,
              (L⁻¹ * A * R⁻¹).val 2 2, (L⁻¹ * A * R⁻¹).val 2 3))).det ≠ 0,
            glOfDetNeZero _ hd = L⁻¹ * A * R⁻¹ := fun hd ↦
          Units.ext (hB_eq A hA).symm
        rw [hunit]; group }
  rw [Nat.card_congr eFixed.symm]
  have hq : 1 < Fintype.card F := card_gt_one F
  have hle1 : 1 ≤ Fintype.card F := by omega
  have hle2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hle1
  have hle3 : Fintype.card F ≤ Fintype.card F ^ 2 :=
    Nat.le_of_lt (by simpa using Nat.pow_lt_pow_right hq (by decide : 1 < 2))
  dsimp only; split_ifs with hchar
  · have htwo : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
    let eChar2 : (GL (Fin 2) F × F × F × F × F) ≃ P8 :=
      { toFun := fun ⟨M, a, c₀, a', c'⟩ ↦
          ⟨((a, M.val 0 0 - a, c₀, M.val 0 1 - c₀),
            (a', M.val 1 0 - a', c', M.val 1 1 - c')), by
            rw [det_mkPart22BlockMatrix]
            have hdetM : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 ≠ 0 := by
              rw [← Matrix.det_fin_two]; exact gl_val_det_ne_zero M
            have hsub2 : ∀ x y : F, x - (y - x) = -y := fun x y ↦ by
              linear_combination x * htwo
            have hsq : ((a - (M.val 0 0 - a)) * (c' - (M.val 1 1 - c')) -
                (a' - (M.val 1 0 - a')) * (c₀ - (M.val 0 1 - c₀))) *
                ((a + (M.val 0 0 - a)) * (c' + (M.val 1 1 - c')) -
                  (a' + (M.val 1 0 - a')) * (c₀ + (M.val 0 1 - c₀))) =
                (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0) ^ 2 := by
              rw [hsub2, hsub2, hsub2, hsub2]; ring
            rw [hsq]; exact pow_ne_zero 2 hdetM⟩
        invFun := fun ⟨⟨⟨a, b, c₀, d⟩, ⟨a', b', c', d'⟩⟩, hp⟩ ↦
          have hdet2 : !![a + b, c₀ + d; a' + b', c' + d'].det ≠ 0 := by
            rw [det_fin2_of, mul_comm (c₀ + d) (a' + b')]
            rw [det_mkPart22BlockMatrix] at hp
            exact right_ne_zero_of_mul hp
          ⟨glOfDetNeZero !![a + b, c₀ + d; a' + b', c' + d'] hdet2, a, c₀, a', c'⟩
        left_inv := fun ⟨M, a, c₀, a', c'⟩ ↦ by
          ext
          · rename_i i j; fin_cases i <;> fin_cases j <;>
              (dsimp only [glOfDetNeZero_val]; dsimp; ring)
          · rfl
          · rfl
          · rfl
          · rfl
        right_inv := fun ⟨⟨⟨a, b, c₀, d⟩, ⟨a', b', c', d'⟩⟩, _⟩ ↦ by
          ext <;> (try rfl) <;> (dsimp only [glOfDetNeZero_val]; dsimp; ring) }
    rw [Nat.card_congr eChar2.symm]
    simp only [Nat.card_prod, card_gl2_eq, Nat.card_eq_fintype_card, Fintype.card_prod]
    zify [hle1, hle2, hle3]; ring
  · have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    let eOdd : (GL (Fin 2) F × GL (Fin 2) F) ≃ P8 :=
      { toFun := fun ⟨M₁, M₂⟩ ↦
          ⟨(((M₂.val 0 0 + M₁.val 0 0) * 2⁻¹, (M₂.val 0 0 - M₁.val 0 0) * 2⁻¹,
              (M₂.val 0 1 + M₁.val 0 1) * 2⁻¹, (M₂.val 0 1 - M₁.val 0 1) * 2⁻¹),
            ((M₂.val 1 0 + M₁.val 1 0) * 2⁻¹, (M₂.val 1 0 - M₁.val 1 0) * 2⁻¹,
              (M₂.val 1 1 + M₁.val 1 1) * 2⁻¹, (M₂.val 1 1 - M₁.val 1 1) * 2⁻¹)), by
            rw [det_mkPart22BlockMatrix]
            have h1 : M₁.val 0 0 * M₁.val 1 1 - M₁.val 1 0 * M₁.val 0 1 ≠ 0 := by
              have h := gl_val_det_ne_zero M₁; rw [Matrix.det_fin_two] at h
              rwa [mul_comm (M₁.val 0 1) (M₁.val 1 0)] at h
            have h2 : M₂.val 0 0 * M₂.val 1 1 - M₂.val 1 0 * M₂.val 0 1 ≠ 0 := by
              have h := gl_val_det_ne_zero M₂; rw [Matrix.det_fin_two] at h
              rwa [mul_comm (M₂.val 0 1) (M₂.val 1 0)] at h
            have heq : (((M₂.val 0 0 + M₁.val 0 0) * 2⁻¹ - (M₂.val 0 0 - M₁.val 0 0) * 2⁻¹) *
                ((M₂.val 1 1 + M₁.val 1 1) * 2⁻¹ - (M₂.val 1 1 - M₁.val 1 1) * 2⁻¹) -
                ((M₂.val 1 0 + M₁.val 1 0) * 2⁻¹ - (M₂.val 1 0 - M₁.val 1 0) * 2⁻¹) *
                ((M₂.val 0 1 + M₁.val 0 1) * 2⁻¹ - (M₂.val 0 1 - M₁.val 0 1) * 2⁻¹)) *
                (((M₂.val 0 0 + M₁.val 0 0) * 2⁻¹ + (M₂.val 0 0 - M₁.val 0 0) * 2⁻¹) *
                ((M₂.val 1 1 + M₁.val 1 1) * 2⁻¹ + (M₂.val 1 1 - M₁.val 1 1) * 2⁻¹) -
                ((M₂.val 1 0 + M₁.val 1 0) * 2⁻¹ + (M₂.val 1 0 - M₁.val 1 0) * 2⁻¹) *
                ((M₂.val 0 1 + M₁.val 0 1) * 2⁻¹ + (M₂.val 0 1 - M₁.val 0 1) * 2⁻¹)) =
                (M₁.val 0 0 * M₁.val 1 1 - M₁.val 1 0 * M₁.val 0 1) *
                (M₂.val 0 0 * M₂.val 1 1 - M₂.val 1 0 * M₂.val 0 1) := by
              field_simp [htwo]; ring
            rw [heq]; exact mul_ne_zero h1 h2⟩
        invFun := fun ⟨⟨⟨a, b, c₀, d⟩, ⟨a', b', c', d'⟩⟩, hp⟩ ↦
          have hp' : ((a - b) * (c' - d') - (a' - b') * (c₀ - d)) *
              ((a + b) * (c' + d') - (a' + b') * (c₀ + d)) ≠ 0 := by
            rwa [det_mkPart22BlockMatrix] at hp
          ⟨glOfDetNeZero !![a - b, c₀ - d; a' - b', c' - d'] (by
              rw [det_fin2_of, mul_comm (c₀ - d) (a' - b')]; exact left_ne_zero_of_mul hp'),
           glOfDetNeZero !![a + b, c₀ + d; a' + b', c' + d'] (by
              rw [det_fin2_of, mul_comm (c₀ + d) (a' + b')]; exact right_ne_zero_of_mul hp')⟩
        left_inv := fun ⟨M₁, M₂⟩ ↦ by
          ext i j
          · fin_cases i <;> fin_cases j <;>
              (dsimp only [glOfDetNeZero_val]; dsimp; field_simp [htwo]; ring)
          · fin_cases i <;> fin_cases j <;>
              (dsimp only [glOfDetNeZero_val]; dsimp; field_simp [htwo]; ring)
        right_inv := fun ⟨⟨⟨a, b, c₀, d⟩, ⟨a', b', c', d'⟩⟩, _⟩ ↦ by
          ext <;> (dsimp only [glOfDetNeZero_val]; dsimp; field_simp [htwo]; ring) }
    rw [Nat.card_congr eOdd.symm, Nat.card_prod, card_gl2_eq]
    zify [hle1, hle2, hle3]; ring

private lemma nat_card_sq_sub_sq_ne_zero (F : Type u) [Field F] [Fintype F] :
    Nat.card { p : F × F // p.2 ^ 2 - p.1 ^ 2 ≠ 0 } =
      if ringChar F = 2 then Fintype.card F * (Fintype.card F - 1)
      else (Fintype.card F - 1) ^ 2 := by
  split_ifs with hchar
  · have htwo : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
    let e : (F × Fˣ) ≃ { p : F × F // p.2 ^ 2 - p.1 ^ 2 ≠ 0 } :=
      { toFun := fun ⟨x, u⟩ ↦ ⟨(x, x + (u : F)), by
          dsimp only
          have h : (x + (u : F)) ^ 2 - x ^ 2 = (u : F) ^ 2 := by
            linear_combination x * (u : F) * htwo
          rw [h]; exact pow_ne_zero 2 u.ne_zero⟩
        invFun := fun ⟨⟨x, y⟩, hp⟩ ↦
          have hyx : y - x ≠ 0 := fun hz ↦ hp (by
            dsimp only; rw [sub_eq_zero.mp hz, sub_self])
          ⟨x, Units.mk0 (y - x) hyx⟩
        left_inv := fun ⟨x, u⟩ ↦ by ext <;> simp
        right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> simp }
    rw [Nat.card_congr e.symm, Nat.card_prod, nat_card_units_eq, Nat.card_eq_fintype_card]
  · have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    let e : (Fˣ × Fˣ) ≃ { p : F × F // p.2 ^ 2 - p.1 ^ 2 ≠ 0 } :=
      { toFun := fun ⟨u, v⟩ ↦ ⟨(((v : F) - (u : F)) * 2⁻¹, ((v : F) + (u : F)) * 2⁻¹), by
          dsimp only
          have h : (((v : F) + (u : F)) * 2⁻¹) ^ 2 - (((v : F) - (u : F)) * 2⁻¹) ^ 2 =
              (u : F) * (v : F) := by field_simp [htwo]; ring
          rw [h]; exact mul_ne_zero u.ne_zero v.ne_zero⟩
        invFun := fun ⟨⟨x, y⟩, hp⟩ ↦
          have hfac : (y - x) * (y + x) ≠ 0 := by dsimp only at hp; convert hp using 1; ring
          ⟨Units.mk0 (y - x) (left_ne_zero_of_mul hfac),
           Units.mk0 (y + x) (right_ne_zero_of_mul hfac)⟩
        left_inv := fun ⟨u, v⟩ ↦ by
          ext <;> (dsimp only [Units.val_mk0]; field_simp [htwo]; ring)
        right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by
          ext <;> (dsimp only [Units.val_mk0]; field_simp [htwo]; ring) }
    rw [Nat.card_congr e.symm, Nat.card_prod, nat_card_units_eq, sq]

private def mkPart22AntiMatrix {F : Type u} [Field F] (t : Fin 4 → Fˣ) (x y z w : F) :
    Matrix (Fin 4) (Fin 4) F :=
  fun i j ↦
    if i = 0 then
      (if j = 2 then (t 2 : F) ^ 2 * y / (t 0 : F)
       else if j = 3 then (t 3 : F) ^ 2 * x / (t 0 : F) else 0)
    else if i = 1 then
      (if j = 2 then x else if j = 3 then y else 0)
    else if i = 2 then
      (if j = 0 then (t 0 : F) ^ 2 * w / (t 2 : F)
       else if j = 1 then (t 1 : F) ^ 2 * z / (t 2 : F) else 0)
    else
      (if j = 0 then z else if j = 1 then w else 0)

private lemma det_mkPart22AntiMatrix {F : Type u} [Field F] (t : Fin 4 → Fˣ) (x y z w : F) :
    (t 0 : F) * (t 2 : F) * (mkPart22AntiMatrix t x y z w).det =
      (((t 2 : F) * y) ^ 2 - ((t 3 : F) * x) ^ 2) *
        (((t 0 : F) * w) ^ 2 - ((t 1 : F) * z) ^ 2) := by
  have h0 : (t 0 : F) ≠ 0 := (t 0).ne_zero
  have h2 : (t 2 : F) ≠ 0 := (t 2).ne_zero
  rw [det_fin_four]
  simp only [mkPart22AntiMatrix, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [h0, h2]; ring

/-- Fixed-matrix count `b({2, 2}, t)` for `Part22CubeRootTuple t`: `q^2 (q - 1)^2` if
`ringChar F = 2` and `(q - 1)^4` if `ringChar F ≠ 2`. -/
theorem fixedMatrixCount_part22_of_cubeRootTuple {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : Part22CubeRootTuple t) :
    fixedMatrixCount F part22 t =
      let q := Fintype.card F
      if ringChar F = 2 then q ^ 2 * (q - 1) ^ 2 else (q - 1) ^ 4 := by
  rw [fixedMatrixCount_def]
  obtain ⟨hp01_ne, hp01_3, hp23_eq⟩ := ht
  have hp23_ne : t 2 * t 3 ≠ 1 := fun h1 ↦ hp01_ne <| by
    calc t 0 * t 1 = (t 0 * t 1) ^ 3 * ((t 0 * t 1) ^ 2)⁻¹ := by group
      _ = 1 := by rw [hp01_3, ← hp23_eq, h1]; simp
  obtain ⟨hs0, hs1, hs2, hs3⟩ := permOfPartition_part22_vals
  obtain ⟨cp0, cp1, cp2, cp3⟩ := part22_cycleProd_eq t
  have h0 : (t 0 : F) ≠ 0 := (t 0).ne_zero; have h1 : (t 1 : F) ≠ 0 := (t 1).ne_zero
  have h2 : (t 2 : F) ≠ 0 := (t 2).ne_zero; have h3 : (t 3 : F) ≠ 0 := (t 3).ne_zero
  have hu23 : (t 2 : F) * (t 3 : F) = (t 0 : F) ^ 2 * (t 1 : F) ^ 2 := by
    have h := congrArg Units.val hp23_eq
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
    linear_combination h
  have h23_sq : (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = (t 0 : F) * (t 1 : F) := by
    have hu01_3 : ((t 0 : F) * (t 1 : F)) ^ 3 = 1 := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val hp01_3
    calc (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = ((t 2 : F) * (t 3 : F)) ^ 2 := by ring
      _ = ((t 0 : F) * (t 1 : F)) ^ 3 * ((t 0 : F) * (t 1 : F)) := by
          rw [show (t 2 : F) * (t 3 : F) = (t 0 : F) ^ 2 * (t 1 : F) ^ 2 from hu23]; ring
      _ = (t 0 : F) * (t 1 : F) := by rw [hu01_3, one_mul]
  have hfixed_mk : ∀ x y z w : F, ∀ i j : Fin 4,
      (t i : F) * mkPart22AntiMatrix t x y z w i j =
        mkPart22AntiMatrix t x y z w (permOfPartition part22 i) (permOfPartition part22 j) *
          (t j : F) ^ 2 := by
    intro x y z w i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs0, hs1, hs2, hs3,
        mkPart22AntiMatrix, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul] <;>
      field_simp [h0, h2]
    · linear_combination -x * h23_sq
    · linear_combination -y * h23_sq
    · linear_combination z * hu23
    · linear_combination w * hu23
  have hdecomp : ∀ A : GL (Fin 4) F,
      A ∈ MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part22) t)) →
      A.val = mkPart22AntiMatrix t (A.val 1 2) (A.val 1 3) (A.val 3 0) (A.val 3 1) := by
    intro A hA
    have hzero_of : ∀ (i j : Fin 4),
        t i * t (permOfPartition part22 i) ≠ (t j * t (permOfPartition part22 j)) ^ 2 →
        A.val i j = 0 := fun i j hne ↦
      (mul_eq_zero.mp (part22_block_zero hA i j)).resolve_left fun hs ↦
        hne (Units.ext (sub_eq_zero.mp hs))
    have hz_tl : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) → A.val i j = 0 := by
      intro i j hi hj; refine hzero_of i j ?_
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp only [cp0, cp1] <;> exact fun h ↦ hp01_ne (eq_one_of_eq_sq h)
    have hz_br : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) → A.val i j = 0 := by
      intro i j hi hj; refine hzero_of i j ?_
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp only [cp2, cp3] <;> exact fun h ↦ hp23_ne (eq_one_of_eq_sq h)
    rw [mem_fixedBy_monomialElem_iff] at hA
    have e02 : A.val 0 2 = (t 2 : F) ^ 2 * A.val 1 3 / (t 0 : F) := mul_left_cancel₀ h0 (by
      have h := hA 0 2; rw [hs0, hs2] at h; field_simp [h0]; linear_combination h)
    have e03 : A.val 0 3 = (t 3 : F) ^ 2 * A.val 1 2 / (t 0 : F) := mul_left_cancel₀ h0 (by
      have h := hA 0 3; rw [hs0, hs3] at h; field_simp [h0]; linear_combination h)
    have e20 : A.val 2 0 = (t 0 : F) ^ 2 * A.val 3 1 / (t 2 : F) := mul_left_cancel₀ h2 (by
      have h := hA 2 0; rw [hs2, hs0] at h; field_simp [h2]; linear_combination h)
    have e21 : A.val 2 1 = (t 1 : F) ^ 2 * A.val 3 0 / (t 2 : F) := mul_left_cancel₀ h2 (by
      have h := hA 2 1; rw [hs2, hs1] at h; field_simp [h2]; linear_combination h)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mkPart22AntiMatrix,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      first | exact e02 | exact e03 | exact e20 | exact e21 |
        exact hz_tl _ _ (by decide) (by decide) | exact hz_br _ _ (by decide) (by decide)
  let Q := { p : F × F // p.2 ^ 2 - p.1 ^ 2 ≠ 0 }
  let e : (Q × Q) ≃ MulAction.fixedBy (GL (Fin 4) F)
      (MulOpposite.op (monomialElem (permOfPartition part22) t)) :=
    { toFun := fun ⟨⟨⟨X, Y⟩, hXY⟩, ⟨⟨Z, W⟩, hZW⟩⟩ ↦
        have hdet : (mkPart22AntiMatrix t ((t 3 : F)⁻¹ * X) ((t 2 : F)⁻¹ * Y)
            ((t 1 : F)⁻¹ * Z) ((t 0 : F)⁻¹ * W)).det ≠ 0 := fun hz ↦ by
          have hm := det_mkPart22AntiMatrix t ((t 3 : F)⁻¹ * X) ((t 2 : F)⁻¹ * Y)
            ((t 1 : F)⁻¹ * Z) ((t 0 : F)⁻¹ * W)
          rw [hz, mul_zero, mul_inv_cancel_left₀ h2, mul_inv_cancel_left₀ h3,
            mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h1] at hm
          exact mul_ne_zero hXY hZW hm.symm
        ⟨glOfDetNeZero _ hdet, by
          rw [mem_fixedBy_monomialElem_iff]; exact hfixed_mk _ _ _ _⟩
      invFun := fun ⟨A, hA⟩ ↦
        have hmul : ((t 0 : F) * (t 2 : F)) * A.val.det ≠ 0 :=
          mul_ne_zero (mul_ne_zero h0 h2) (gl_val_det_ne_zero A)
        have hprod : (((t 2 : F) * A.val 1 3) ^ 2 - ((t 3 : F) * A.val 1 2) ^ 2) *
            (((t 0 : F) * A.val 3 1) ^ 2 - ((t 1 : F) * A.val 3 0) ^ 2) ≠ 0 := by
          rw [← det_mkPart22AntiMatrix]; rwa [← hdecomp A hA]
        ⟨⟨((t 3 : F) * A.val 1 2, (t 2 : F) * A.val 1 3), left_ne_zero_of_mul hprod⟩,
         ⟨((t 1 : F) * A.val 3 0, (t 0 : F) * A.val 3 1), right_ne_zero_of_mul hprod⟩⟩
      left_inv := fun ⟨⟨⟨X, Y⟩, _⟩, ⟨⟨Z, W⟩, _⟩⟩ ↦ by
        ext <;> (dsimp only [glOfDetNeZero_val]; simp only [mkPart22AntiMatrix,
          Fin.isValue, Fin.reduceEq, ↓reduceIte]; field_simp [h0, h1, h2, h3])
      right_inv := fun ⟨A, hA⟩ ↦ by
        ext i j; dsimp only [glOfDetNeZero_val]
        have heqM : mkPart22AntiMatrix t ((t 3 : F)⁻¹ * ((t 3 : F) * A.val 1 2))
            ((t 2 : F)⁻¹ * ((t 2 : F) * A.val 1 3)) ((t 1 : F)⁻¹ * ((t 1 : F) * A.val 3 0))
            ((t 0 : F)⁻¹ * ((t 0 : F) * A.val 3 1)) = A.val := by
          rw [inv_mul_cancel_left₀ h3, inv_mul_cancel_left₀ h2, inv_mul_cancel_left₀ h1,
            inv_mul_cancel_left₀ h0, ← hdecomp A hA]
        exact congrFun (congrFun heqM i) j }
  rw [Nat.card_congr e.symm, Nat.card_prod, nat_card_sq_sub_sq_ne_zero]
  dsimp only; split_ifs <;> ring

/-- Full support characterization for `b({2, 2}, t)` over a finite field `F`. -/
theorem fixedMatrixCount_part22_ne_zero_iff {F : Type u} [Field F] [Finite F]
    (t : Fin 4 → Fˣ) :
    fixedMatrixCount F part22 t ≠ 0 ↔ Part22TrivialTuple t ∨ Part22CubeRootTuple t := by
  let _ := Fintype.ofFinite F
  have hq : 1 < Fintype.card F := card_gt_one F
  refine ⟨fun hne ↦ by_contra fun hn ↦ ?_, ?_⟩
  · rw [not_or] at hn; exact hne (fixedMatrixCount_part22_eq_zero_of_not hn.1 hn.2)
  · rintro (ha | hb)
    · rw [fixedMatrixCount_part22_of_trivialTuple ha]; dsimp only; split_ifs
      · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.pow_pos (by omega))) (by omega))
      · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))
    · rw [fixedMatrixCount_part22_of_cubeRootTuple hb]; dsimp only; split_ifs
      · exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      · exact Nat.ne_of_gt (Nat.pow_pos (by omega))

private lemma card_filter_part22TrivialTuple (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] [DecidablePred (Part22TrivialTuple (F := F))] :
    (Finset.univ.filter (Part22TrivialTuple (F := F))).card = (Fintype.card F - 1) ^ 2 := by
  let mkTuple : Fˣ × Fˣ → (Fin 4 → Fˣ) := fun p ↦ ![p.1, p.1⁻¹, p.2, p.2⁻¹]
  have himg : Finset.univ.filter (Part22TrivialTuple (F := F)) =
      ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)).image mkTuple := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, part22TrivialTuple_def]
    refine ⟨fun ⟨h01, h23⟩ ↦ ⟨⟨t 0, t 2⟩, funext fun i ↦ ?_⟩,
      fun ⟨⟨u, v⟩, h⟩ ↦ h ▸ ⟨mul_inv_cancel u, mul_inv_cancel v⟩⟩
    fin_cases i
    · rfl
    · change (t 0)⁻¹ = t 1; exact inv_eq_of_mul_eq_one_right h01
    · rfl
    · change (t 2)⁻¹ = t 3; exact inv_eq_of_mul_eq_one_right h23
  have hinj : Function.Injective mkTuple :=
    fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 2)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nat_card_units_eq, sq]

private lemma card_filter_part22CubeRootTuple (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] [DecidablePred (Part22CubeRootTuple (F := F))] :
    (Finset.univ.filter (Part22CubeRootTuple (F := F))).card =
      if 3 ∣ (Fintype.card F - 1) then 2 * (Fintype.card F - 1) ^ 2 else 0 := by
  let P3 : Finset Fˣ := Finset.univ.filter fun u : Fˣ ↦ orderOf u = 3
  let mkTuple : Fˣ × Fˣ × Fˣ → (Fin 4 → Fˣ) :=
    fun ⟨ω, u, v⟩ ↦ ![u, u⁻¹ * ω, v, v⁻¹ * ω ^ 2]
  have himg : Finset.univ.filter (Part22CubeRootTuple (F := F)) =
      (P3 ×ˢ ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ))).image mkTuple := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, and_true, P3, part22CubeRootTuple_def,
      orderOf_unit_eq_prime_iff (by decide : Nat.Prime 3)]
    constructor
    · rintro ⟨hne, h3, h23⟩
      refine ⟨⟨t 0 * t 1, t 0, t 2⟩, ⟨h3, hne⟩, funext fun i ↦ ?_⟩
      fin_cases i
      · rfl
      · change (t 0)⁻¹ * (t 0 * t 1) = t 1; group
      · rfl
      · change (t 2)⁻¹ * (t 0 * t 1) ^ 2 = t 3; rw [← h23]; group
    · rintro ⟨⟨ω, u, v⟩, ⟨h3, hne⟩, rfl⟩
      have h01 : mkTuple (ω, u, v) 0 * mkTuple (ω, u, v) 1 = ω := by dsimp [mkTuple]; group
      have h23 : mkTuple (ω, u, v) 2 * mkTuple (ω, u, v) 3 = ω ^ 2 := by dsimp [mkTuple]; group
      rw [h01, h23]; exact ⟨hne, h3, rfl⟩
  have hinj : Function.Injective mkTuple := fun ⟨ω₁, u₁, v₁⟩ ⟨ω₂, u₂, v₂⟩ h ↦ by
    have hu : u₁ = u₂ := congrFun h 0
    have hv : v₁ = v₂ := congrFun h 2
    subst hu; subst hv
    have h1 : u₁⁻¹ * ω₁ = u₁⁻¹ * ω₂ := congrFun h 1
    exact Prod.ext (mul_left_cancel h1) rfl
  have hP3 : P3.card = if 3 ∣ (Fintype.card F - 1) then 2 else 0 := by
    have h := nat_card_orderOf_units_eq F 3
    have htot : Nat.totient 3 = 2 := by decide
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype, htot] at h
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
    Finset.card_univ, ← Nat.card_eq_fintype_card, nat_card_units_eq, hP3]
  split_ifs <;> ring

/-- Closed-form Burnside contribution `B({2, 2})` for `μ = {2, 2}` over a finite field `F`. -/
theorem partitionContribution_part22 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part22 =
      let q : ℚ := Fintype.card F
      let P₃ : ℚ := factorIndicator 3 (Fintype.card F - 1)
      if ringChar F = 2 then
        (q ^ 5 * (q - 1) ^ 4 * (q + 1) + 2 * P₃ * q ^ 2 * (q - 1) ^ 4) / 8
      else
        (q ^ 2 * (q - 1) ^ 6 * (q + 1) ^ 2 + 2 * P₃ * (q - 1) ^ 6) / 8 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part22]
  let Sa : Finset (Fin 4 → Fˣ) := Finset.univ.filter Part22TrivialTuple
  let Sb : Finset (Fin 4 → Fˣ) := Finset.univ.filter Part22CubeRootTuple
  have hdisj : Disjoint Sa Sb := Finset.disjoint_left.mpr fun t ha hb ↦
    (Finset.mem_filter.mp hb).2.1 (Finset.mem_filter.mp ha).2.1
  have hsupp : ∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part22 t : ℚ) =
      ∑ t ∈ Sa ∪ Sb, (fixedMatrixCount F part22 t : ℚ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      Sa, Sb] at hnot
    rw [fixedMatrixCount_part22_eq_zero_of_not hnot.1 hnot.2, Nat.cast_zero]
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt (card_gt_one F)
  let ca : ℕ := if ringChar F = 2 then
      Fintype.card F ^ 5 * (Fintype.card F - 1) ^ 2 * (Fintype.card F + 1)
    else Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 * (Fintype.card F + 1) ^ 2
  let cb : ℕ := if ringChar F = 2 then Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2
    else (Fintype.card F - 1) ^ 4
  have hsuma : ∑ t ∈ Sa, (fixedMatrixCount F part22 t : ℚ) = (Sa.card : ℚ) * (ca : ℚ) := by
    have heq : ∀ t ∈ Sa, (fixedMatrixCount F part22 t : ℚ) = (ca : ℚ) := fun t ht ↦ by
      rw [fixedMatrixCount_part22_of_trivialTuple (Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hsumb : ∑ t ∈ Sb, (fixedMatrixCount F part22 t : ℚ) = (Sb.card : ℚ) * (cb : ℚ) := by
    have heq : ∀ t ∈ Sb, (fixedMatrixCount F part22 t : ℚ) = (cb : ℚ) := fun t ht ↦ by
      rw [fixedMatrixCount_part22_of_cubeRootTuple (Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  rw [hsupp, Finset.sum_union hdisj, hsuma, hsumb]; dsimp only [Sa, Sb, ca, cb]
  rw [card_filter_part22TrivialTuple F, card_filter_part22CubeRootTuple F, factorIndicator_def]
  split_ifs <;> simp [Nat.cast_sub hq1] <;> ring

/-- Normalized contribution `B({2, 2}) / (q - 1)^4`, equal to `dimFourTermB3` when `ringChar F = 2`
and `dimFourTermB3'` when `ringChar F ≠ 2`. -/
theorem partitionContribution_part22_div (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part22 / (((Fintype.card F : ℚ) - 1) ^ 4) =
      if ringChar F = 2 then dimFourTermB3 (Fintype.card F)
      else dimFourTermB3' (Fintype.card F) := by
  have hqm1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := card_sub_one_rat_ne_zero F
  rw [partitionContribution_part22, dimFourTermB3_def, dimFourTermB3'_def]
  dsimp only
  split_ifs
  · field_simp [hqm1]
  · field_simp [hqm1]; ring

/-! ### 3. Subsection 6.5: The case `μ = {4}` -/

/-- When `t_0 t_1 t_2 t_3 ≠ 1`, the fixed-matrix count `b({4}, t)` vanishes. -/
theorem fixedMatrixCount_part4_eq_zero_of_prod_ne_one {F : Type u} [Field F]
    {t : Fin 4 → Fˣ} (ht : t 0 * t 1 * t 2 * t 3 ≠ 1) :
    fixedMatrixCount F part4 t = 0 := by
  rw [fixedMatrixCount_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨A, hA⟩ ↦ ?_⟩)
  rw [mem_fixedBy_monomialElem_iff, permOfPartition_part4] at hA
  let M := A.val; let u : Fin 4 → F := fun k ↦ (t k : F)
  let w : F := u 0 * u 1 * u 2 * u 3
  have hw_nz : w * (w - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (t 0).ne_zero (t 1).ne_zero) (t 2).ne_zero)
      (t 3).ne_zero) fun hs ↦ ht (Units.ext (by simpa [w, u] using sub_eq_zero.mp hs))
  have hr : (finRotate 4 (0 : Fin 4) = 1) ∧ (finRotate 4 (1 : Fin 4) = 2) ∧
      (finRotate 4 (2 : Fin 4) = 3) ∧ (finRotate 4 (3 : Fin 4) = 0) := by decide
  refine gl_not_forall_row_eq_zero A 3 fun j ↦ ?_
  let j1 := finRotate 4 j; let j2 := finRotate 4 j1; let j3 := finRotate 4 j2
  have hj4 : finRotate 4 j3 = j := by
    dsimp [j1, j2, j3]; fin_cases j <;> simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have hw_j : u j * u j1 * u j2 * u j3 = w := by
    dsimp [w, j1, j2, j3]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2] <;>
      ring
  have e3 : u 3 * M 3 j = M 0 j1 * u j ^ 2 := by simpa [M, u, j1, hr.2.2.2] using hA 3 j
  have e0 : u 0 * M 0 j1 = M 1 j2 * u j1 ^ 2 := by simpa [M, u, j1, j2, hr.1] using hA 0 j1
  have e1 : u 1 * M 1 j2 = M 2 j3 * u j2 ^ 2 := by simpa [M, u, j2, j3, hr.2.1] using hA 1 j2
  have e2 : u 2 * M 2 j3 = M 3 j * u j3 ^ 2 := by
    have h := hA 2 j3; rw [hr.2.2.1, hj4] at h; exact h
  have hmul : w * (w - 1) * M 3 j = 0 := by
    linear_combination -u 0 * u 1 * u 2 * e3 - u 1 * u 2 * u j ^ 2 * e0 -
      u 2 * u j ^ 2 * u j1 ^ 2 * e1 - u j ^ 2 * u j1 ^ 2 * u j2 ^ 2 * e2 -
      M 3 j * (u j * u j1 * u j2 * u j3 + w) * hw_j
  exact (mul_eq_zero.mp hmul).resolve_left hw_nz

/-- Bijection between fixed matrices for `μ = {4}` when `t_0 t_1 t_2 t_3 = 1` and invertible
`4 × 4` row-circulant matrices over `F`. -/
noncomputable def fixedByPart4EquivRowCirculant {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    (ht : t 0 * t 1 * t 2 * t 3 = 1) :
    MulAction.fixedBy (GL (Fin 4) F) (MulOpposite.op (monomialElem (permOfPartition part4) t)) ≃
      { a : Fin 4 → F // IsUnit (Matrix.rowCirculant a) } := by
  let r : Fin 4 → Fˣ := ![1, t 0, t 0 * t 1, t 0 * t 1 * t 2]
  let c : Fin 4 → Fˣ := fun j ↦ (r j ^ 2)⁻¹
  let L : GL (Fin 4) F := diagGL 4 F r
  let R : GL (Fin 4) F := diagGL 4 F c
  have hr : (finRotate 4 (0 : Fin 4) = 1) ∧ (finRotate 4 (1 : Fin 4) = 2) ∧
      (finRotate 4 (2 : Fin 4) = 3) ∧ (finRotate 4 (3 : Fin 4) = 0) := by decide
  have hr_rel : ∀ i : Fin 4, t i * r i = r (finRotate 4 i) := fun i ↦ by
    fin_cases i
    · change t 0 * r 0 = r (finRotate 4 0); rw [hr.1]; dsimp [r]; exact mul_one _
    · change t 1 * r 1 = r (finRotate 4 1); rw [hr.2.1]; dsimp [r]; exact mul_comm _ _
    · change t 2 * r 2 = r (finRotate 4 2); rw [hr.2.2.1]; dsimp [r]; exact mul_comm _ _
    · change t 3 * r 3 = r (finRotate 4 3); rw [hr.2.2.2]; dsimp [r]
      calc t 3 * (t 0 * t 1 * t 2) = t 0 * t 1 * t 2 * t 3 := mul_comm _ _
        _ = 1 := ht
  have hc_rel : ∀ j : Fin 4, c j = c (finRotate 4 j) * t j ^ 2 := fun j ↦ by
    dsimp only [c]
    rw [← hr_rel j, mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hLR_apply : ∀ (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4),
      (L.val * M * R.val) i j = (r i : F) * M i j * (c j : F) := fun M i j ↦ by
    dsimp only [L, R]
    rw [diagGL_val, diagGL_val, mul_diagMatrixOfUnits_apply, diagMatrixOfUnits_mul_apply]
  have hrot_sub : ∀ i j : Fin 4, finRotate 4 j - finRotate 4 i = j - i := by decide
  have hrot_sub_one : ∀ j : Fin 4, finRotate 4 (j - 1) = j := by decide
  have hcirc_of_shift : ∀ M : Matrix (Fin 4) (Fin 4) F,
      (∀ i j : Fin 4, M i j = M (finRotate 4 i) (finRotate 4 j)) →
      M = Matrix.rowCirculant (fun j ↦ M 0 j) := fun M hshift ↦ by
    have hsub2 : ∀ j : Fin 4, j - 1 - 1 = j - 2 := by decide
    have hsub3 : ∀ j : Fin 4, j - 1 - 2 = j - 3 := by decide
    have h1 : ∀ j : Fin 4, M 1 j = M 0 (j - 1) := fun j ↦ by
      have h := hshift 0 (j - 1); rw [hr.1, hrot_sub_one j] at h; exact h.symm
    have h2 : ∀ j : Fin 4, M 2 j = M 0 (j - 2) := fun j ↦ by
      have h := hshift 1 (j - 1); rw [hr.2.1, hrot_sub_one j] at h
      rw [← h, h1 (j - 1), hsub2 j]
    have h3 : ∀ j : Fin 4, M 3 j = M 0 (j - 3) := fun j ↦ by
      have h := hshift 2 (j - 1); rw [hr.2.2.1, hrot_sub_one j] at h
      rw [← h, h2 (j - 1), hsub3 j]
    ext i j; rw [Matrix.rowCirculant_apply]
    fin_cases i
    · simp
    · exact h1 j
    · exact h2 j
    · exact h3 j
  have hB_circ : ∀ A : GL (Fin 4) F,
      A ∈ MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part4) t)) →
      (L⁻¹ * A * R⁻¹).val = Matrix.rowCirculant (fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j) := by
    intro A hA; rw [mem_fixedBy_monomialElem_iff, permOfPartition_part4] at hA
    let B : GL (Fin 4) F := L⁻¹ * A * R⁻¹
    have hAB : A.val = L.val * B.val * R.val :=
      congrArg Units.val (show A = L * B * R by dsimp [B]; group)
    refine hcirc_of_shift B.val fun i j ↦ ?_
    have eq1 := hA i j; rw [hAB, hLR_apply, hLR_apply] at eq1
    have htr : (t i : F) * (r i : F) = (r (finRotate 4 i) : F) := by
      simpa [Units.val_mul] using congrArg Units.val (hr_rel i)
    have hct : (c j : F) = (c (finRotate 4 j) : F) * (t j : F) ^ 2 := by
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val (hc_rel j)
    have eq2 : (r (finRotate 4 i) : F) * B.val i j *
        ((c (finRotate 4 j) : F) * (t j : F) ^ 2) =
        (r (finRotate 4 i) : F) * B.val (finRotate 4 i) (finRotate 4 j) *
        ((c (finRotate 4 j) : F) * (t j : F) ^ 2) := by
      calc (r (finRotate 4 i) : F) * B.val i j * ((c (finRotate 4 j) : F) * (t j : F) ^ 2)
          = ((t i : F) * (r i : F)) * B.val i j * (c j : F) := by rw [htr, ← hct]
        _ = (r (finRotate 4 i) : F) * B.val (finRotate 4 i) (finRotate 4 j) *
              ((c (finRotate 4 j) : F) * (t j : F) ^ 2) := by linear_combination eq1
    exact mul_left_cancel₀ (r (finRotate 4 i)).ne_zero
      (mul_right_cancel₀
        (mul_ne_zero (c (finRotate 4 j)).ne_zero (pow_ne_zero 2 (t j).ne_zero)) eq2)
  exact
    { toFun := fun ⟨A, hA⟩ ↦
        ⟨fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j, hB_circ A hA ▸ (L⁻¹ * A * R⁻¹).isUnit⟩
      invFun := fun ⟨a, ha⟩ ↦
        ⟨L * ha.unit * R, by
          rw [mem_fixedBy_monomialElem_iff, permOfPartition_part4]; intro i j
          change (t i : F) * (L.val * ha.unit.val * R.val) i j =
            (L.val * ha.unit.val * R.val) (finRotate 4 i) (finRotate 4 j) * (t j : F) ^ 2
          rw [hLR_apply, hLR_apply, IsUnit.unit_spec ha, Matrix.rowCirculant_apply,
            Matrix.rowCirculant_apply, hrot_sub]
          have htr : (t i : F) * (r i : F) = (r (finRotate 4 i) : F) := by
            simpa [Units.val_mul] using congrArg Units.val (hr_rel i)
          have hct : (c j : F) = (c (finRotate 4 j) : F) * (t j : F) ^ 2 := by
            simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg Units.val (hc_rel j)
          calc (t i : F) * ((r i : F) * a (j - i) * (c j : F))
              = ((t i : F) * (r i : F)) * a (j - i) * (c j : F) := by ring
            _ = (r (finRotate 4 i) : F) * a (j - i) *
                  ((c (finRotate 4 j) : F) * (t j : F) ^ 2) := by rw [htr, ← hct]
            _ = (r (finRotate 4 i) : F) * a (j - i) *
                  (c (finRotate 4 j) : F) * (t j : F) ^ 2 := by ring⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext1; dsimp only
        have hunit : ∀ ha : IsUnit (Matrix.rowCirculant fun j ↦ (L⁻¹ * A * R⁻¹).val 0 j),
            ha.unit = L⁻¹ * A * R⁻¹ := fun ha ↦
          Units.ext ((IsUnit.unit_spec ha).trans (hB_circ A hA).symm)
        rw [hunit]; group
      right_inv := fun ⟨a, ha⟩ ↦ by
        ext j; have hsimp : L⁻¹ * (L * ha.unit * R) * R⁻¹ = ha.unit := by group
        change (L⁻¹ * (L * ha.unit * R) * R⁻¹).val 0 j = a j
        rw [hsimp, IsUnit.unit_spec ha, Matrix.rowCirculant_row_zero] }

/-- In characteristic `2`, a `4 × 4` row-circulant matrix `Matrix.rowCirculant a` is invertible iff
`a_0 + a_1 + a_2 + a_3 ≠ 0`. -/
theorem isUnit_rowCirculant_fin4_iff_char_two {F : Type u} [Field F]
    (hchar : ringChar F = 2) (a : Fin 4 → F) :
    IsUnit (Matrix.rowCirculant a) ↔ a 0 + a 1 + a 2 + a 3 ≠ 0 := by
  have : CharP F 2 := hchar ▸ ringChar.charP F
  have h : IsUnit (Matrix.rowCirculant a) ↔ (∑ j : Fin 4, a j) ≠ 0 :=
    Matrix.isUnit_rowCirculant_iff_sum_ne_zero_of_charP_prime_pow
      (K := F) (p := 2) (by decide : Nat.Prime 2) (s := 2) a
  rwa [sum_fin4] at h

private lemma no_root_X_sq_add_one {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : ¬ 4 ∣ (Fintype.card F - 1)) (r : F) :
    r ^ 2 + 1 ≠ 0 := fun hr ↦ by
  classical
  have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  let u : Fˣ := Units.mk0 r hr0
  have hu2_ne : u ^ 2 ≠ 1 := fun h1 ↦ by
    have hv : (r : F) ^ 2 = 1 := by
      simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val h1
    rw [hv] at hr; exact htwo (by linear_combination hr)
  have hu4 : u ^ 4 = 1 := Units.ext <| by
    simp only [Units.val_pow_eq_pow_val, Units.val_one]; dsimp [u]
    linear_combination (r ^ 2 - 1) * hr
  have hd4 : orderOf u ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hu4
  have hnd2 : ¬ orderOf u ∣ 2 := fun hd2 ↦ hu2_ne (orderOf_dvd_iff_pow_eq_one.mp hd2)
  have hpos : 0 < orderOf u := orderOf_pos u
  have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by decide) hd4
  have hd_cases : ∀ d : Fin 5, 0 < d.val → d.val ∣ 4 → ¬ d.val ∣ 2 → d.val = 4 := by decide
  have hord4 : orderOf u = 4 := hd_cases ⟨orderOf u, by omega⟩ hpos hd4 hnd2
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units (α := F)
  have hdvd_card : orderOf u ∣ Fintype.card Fˣ := orderOf_dvd_card
  rw [hord4, hcard] at hdvd_card
  exact hdvd hdvd_card

/-- Over a finite field `F` of odd characteristic with `4 ∤ (q - 1)`, `X^2 + 1` is irreducible in
`F[X]`. -/
theorem irreducible_X_sq_add_one_of_not_four_dvd {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : ¬ 4 ∣ (Fintype.card F - 1)) :
    Irreducible (Polynomial.X ^ 2 + 1 : F[X]) := by
  have hdeg : (Polynomial.X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def] at hr
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hr
  exact no_root_X_sq_add_one hchar hdvd r hr

/-- Over a finite field `F` of odd characteristic with `4 ∤ (q - 1)`, `Matrix.rowCirculant a` is
invertible iff `a_0 + a_1 + a_2 + a_3 ≠ 0`, `a_0 - a_1 + a_2 - a_3 ≠ 0`, and
`a_1 - a_3 ≠ 0 ∨ a_0 - a_2 ≠ 0`. -/
theorem isUnit_rowCirculant_fin4_iff_of_not_four_dvd {F : Type u} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (hdvd : ¬ 4 ∣ (Fintype.card F - 1)) (a : Fin 4 → F) :
    IsUnit (Matrix.rowCirculant a) ↔
      a 0 + a 1 + a 2 + a 3 ≠ 0 ∧ a 0 - a 1 + a 2 - a 3 ≠ 0 ∧
        (a 1 - a 3 ≠ 0 ∨ a 0 - a 2 ≠ 0) := by
  rw [Matrix.isUnit_rowCirculant_iff_isCoprime]
  set g : F[X] := Polynomial.X ^ 2 + 1
  have hfac : (Polynomial.X ^ 4 - 1 : F[X]) =
      (Polynomial.X - Polynomial.C 1) * ((Polynomial.X - Polynomial.C (-1)) * g) := by
    dsimp [g]; simp only [map_one, map_neg]; ring
  have heval_neg1 : (Matrix.circulantPoly a).eval (-1) = a 0 - a 1 + a 2 - a 3 := by
    rw [Matrix.eval_circulantPoly, sum_fin4]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    ring
  rw [hfac, IsCoprime.mul_right_iff, IsCoprime.mul_right_iff,
    isCoprime_comm (x := Matrix.circulantPoly a) (y := Polynomial.X - Polynomial.C 1),
    (Polynomial.irreducible_X_sub_C (1 : F)).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def, Matrix.circulantPoly_eval_one, sum_fin4,
    isCoprime_comm (x := Matrix.circulantPoly a) (y := Polynomial.X - Polynomial.C (-1)),
    (Polynomial.irreducible_X_sub_C (-1 : F)).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def, heval_neg1,
    isCoprime_comm (x := Matrix.circulantPoly a) (y := g),
    (irreducible_X_sq_add_one_of_not_four_dvd hchar hdvd).coprime_iff_not_dvd]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  set rem : F[X] := Polynomial.C (a 0 - a 2) + Polynomial.C (a 1 - a 3) * Polynomial.X
  have hdecomp : Matrix.circulantPoly a =
      g * (Polynomial.C (a 2) + Polynomial.C (a 3) * Polynomial.X) + rem := by
    rw [Matrix.circulantPoly_def, sum_fin4]
    dsimp [g, rem]
    simp only [pow_zero, pow_one, map_sub]; ring
  rw [hdecomp, dvd_add_right (dvd_mul_right g _)]
  constructor
  · intro hndvd
    by_contra hnor; rw [not_or, not_not, not_not] at hnor
    apply hndvd
    have hrem0 : rem = 0 := by dsimp [rem]; rw [hnor.2, hnor.1]; simp
    rw [hrem0]; exact dvd_zero g
  · intro hor hgdvd
    have hrem0 : rem = 0 := by
      by_contra hnz; have := Polynomial.natDegree_le_of_dvd hgdvd hnz
      have : g.natDegree = 2 := by dsimp [g]; compute_degree!
      have : rem.natDegree ≤ 1 := by dsimp [rem]; compute_degree!
      omega
    have hc0 : a 0 - a 2 = 0 := by simpa [rem] using congrArg (fun f : F[X] ↦ f.coeff 0) hrem0
    have hc1 : a 1 - a 3 = 0 := by simpa [rem] using congrArg (fun f : F[X] ↦ f.coeff 1) hrem0
    rcases hor with h13 | h02
    · exact h13 hc1
    · exact h02 hc0

private lemma nat_card_sum_fin4_ne_zero (F : Type u) [Field F] [Fintype F] :
    Nat.card { a : Fin 4 → F // a 0 + a 1 + a 2 + a 3 ≠ 0 } =
      Fintype.card F ^ 3 * (Fintype.card F - 1) := by
  let e : (Fˣ × F × F × F) ≃ { a : Fin 4 → F // a 0 + a 1 + a 2 + a 3 ≠ 0 } :=
    { toFun := fun ⟨u, x₁, x₂, x₃⟩ ↦ ⟨![(u : F) - x₁ - x₂ - x₃, x₁, x₂, x₃], by
        have h : ((u : F) - x₁ - x₂ - x₃) + x₁ + x₂ + x₃ = (u : F) := by ring
        dsimp; rw [h]; exact u.ne_zero⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨Units.mk0 (a 0 + a 1 + a 2 + a 3) ha, a 1, a 2, a 3⟩
      left_inv := fun ⟨u, x₁, x₂, x₃⟩ ↦ by
        ext
        · simp only [Units.val_mk0]; dsimp; ring
        · rfl
        · rfl
        · rfl
      right_inv := fun ⟨a, _⟩ ↦ by
        ext i; fin_cases i
        · dsimp; ring
        · rfl
        · rfl
        · rfl }
  rw [Nat.card_congr e.symm]
  simp only [Nat.card_prod, nat_card_units_eq, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

/-- Cardinality of invertible `4 × 4` row-circulant matrices over a finite field `F`. -/
theorem card_isUnit_rowCirculant_fin4 (F : Type u) [Field F] [Fintype F] :
    Nat.card { a : Fin 4 → F // IsUnit (Matrix.rowCirculant a) } =
      let q := Fintype.card F
      if ringChar F = 2 then q ^ 3 * (q - 1)
      else if 4 ∣ (q - 1) then (q - 1) ^ 4
      else (q - 1) ^ 3 * (q + 1) := by
  dsimp only; split_ifs with hchar hdvd
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (isUnit_rowCirculant_fin4_iff_char_two hchar)),
      nat_card_sum_fin4_ne_zero]
  · have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    have hfour : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero htwo htwo
    have hne : Nonempty { u : Fˣ // orderOf u = 4 } := by
      by_contra hempty; rw [not_nonempty_iff] at hempty
      have hc := nat_card_orderOf_units_eq F 4
      have htot : Nat.totient 4 = 2 := by decide
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), htot] at hc; simp [hdvd] at hc
    obtain ⟨⟨u, hu⟩⟩ := hne
    have hη : IsPrimitiveRoot (u : F) 4 := (isPrimitiveRoot_coe_units_iff_orderOf u 4).mpr hu
    let η : F := u; have hη0 : η ≠ 0 := u.ne_zero
    have hu4 : u ^ 4 = 1 := hu ▸ pow_orderOf_eq_one u
    have hu2_ne : u ^ 2 ≠ 1 := fun h2 ↦ by
      have hd : 4 ∣ 2 := hu ▸ orderOf_dvd_iff_pow_eq_one.mpr h2; omega
    have hη4 : η ^ 4 = 1 := by simpa [η, Units.val_pow_eq_pow_val] using congrArg Units.val hu4
    have hη2 : η ^ 2 = -1 := by
      have hfac : (η ^ 2 - 1) * (η ^ 2 + 1) = 0 := by linear_combination hη4
      have hne1 : η ^ 2 - 1 ≠ 0 := fun hs ↦ hu2_ne
        (Units.ext (by simpa [η, Units.val_pow_eq_pow_val] using sub_eq_zero.mp hs))
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hne1)
    have hη3 : η ^ 3 = -η := by
      calc η ^ 3 = η ^ 2 * η := by ring
        _ = -η := by rw [hη2]; ring
    let Φ : (Fin 4 → F) → (Fin 4 → F) := fun a j ↦ (Matrix.circulantPoly a).eval (η ^ (j : ℕ))
    have hΦ_eval : ∀ a : Fin 4 → F,
        Φ a 0 = a 0 + a 1 + a 2 + a 3 ∧
        Φ a 1 = a 0 + a 1 * η - a 2 - a 3 * η ∧
        Φ a 2 = a 0 - a 1 + a 2 - a 3 ∧
        Φ a 3 = a 0 - a 1 * η - a 2 + a 3 * η := fun a ↦ by
      dsimp only [Φ]
      simp only [Matrix.eval_circulantPoly, sum_fin4, Fin.val_zero, Fin.val_one,
        Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one]
      have h22 : (η ^ 2) ^ 2 = 1 := by rw [hη2]; ring
      have h23 : (η ^ 2) ^ 3 = -1 := by rw [hη2]; ring
      have h32 : (η ^ 3) ^ 2 = -1 := by rw [hη3]; linear_combination hη2
      have h33 : (η ^ 3) ^ 3 = η := by
        calc (η ^ 3) ^ 3 = (η ^ 4) ^ 2 * η := by ring
          _ = η := by rw [hη4]; ring
      rw [h22, h23, h32, h33, hη2, hη3]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hinj : Function.Injective Φ := fun a b hab ↦ by
      obtain ⟨ha0, ha1, ha2, ha3⟩ := hΦ_eval a
      obtain ⟨hb0, hb1, hb2, hb3⟩ := hΦ_eval b
      have e0 : (a 0 - b 0) + (a 1 - b 1) + (a 2 - b 2) + (a 3 - b 3) = 0 := by
        have h := congrFun hab 0; rw [ha0, hb0] at h; linear_combination h
      have e1 : (a 0 - b 0) + (a 1 - b 1) * η - (a 2 - b 2) - (a 3 - b 3) * η = 0 := by
        have h := congrFun hab 1; rw [ha1, hb1] at h; linear_combination h
      have e2 : (a 0 - b 0) - (a 1 - b 1) + (a 2 - b 2) - (a 3 - b 3) = 0 := by
        have h := congrFun hab 2; rw [ha2, hb2] at h; linear_combination h
      have e3 : (a 0 - b 0) - (a 1 - b 1) * η - (a 2 - b 2) + (a 3 - b 3) * η = 0 := by
        have h := congrFun hab 3; rw [ha3, hb3] at h; linear_combination h
      have hd0 : a 0 - b 0 = 0 := mul_left_cancel₀ hfour (by linear_combination e0 + e1 + e2 + e3)
      have hd2 : a 2 - b 2 = 0 := mul_left_cancel₀ hfour (by linear_combination e0 - e1 + e2 - e3)
      have hd1 : a 1 - b 1 = 0 := mul_left_cancel₀ (mul_ne_zero hfour hη0) (by
        linear_combination η * (e0 - e2) + (e1 - e3))
      have hd3 : a 3 - b 3 = 0 := mul_left_cancel₀ (mul_ne_zero hfour hη0) (by
        linear_combination η * (e0 - e2) - (e1 - e3))
      funext j; fin_cases j
      · exact sub_eq_zero.mp hd0
      · exact sub_eq_zero.mp hd1
      · exact sub_eq_zero.mp hd2
      · exact sub_eq_zero.mp hd3
    let eΦ : (Fin 4 → F) ≃ (Fin 4 → F) :=
      Equiv.ofBijective Φ (Finite.injective_iff_bijective.mp hinj)
    have hisUnit_iff : ∀ a : Fin 4 → F,
        IsUnit (Matrix.rowCirculant a) ↔ ∀ j : Fin 4, eΦ a j ≠ 0 := fun a ↦ by
      have hdet_iff : IsUnit (Matrix.rowCirculant a) ↔ (Matrix.rowCirculant a).det ≠ 0 := by
        rw [Matrix.isUnit_rowCirculant_iff_isCoprime]
        exact ⟨fun hc hz ↦ (Matrix.det_rowCirculant_eq_zero_iff_not_isCoprime a).mp hz hc,
          fun hnz ↦ by_contra fun hnc ↦
            hnz ((Matrix.det_rowCirculant_eq_zero_iff_not_isCoprime a).mpr hnc)⟩
      rw [hdet_iff, Matrix.det_rowCirculant_eq_prod_eval hη a, Finset.prod_ne_zero_iff]
      exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩
    let eUnits : { v : Fin 4 → F // ∀ j : Fin 4, v j ≠ 0 } ≃ (Fin 4 → Fˣ) :=
      { toFun := fun ⟨v, hv⟩ j ↦ Units.mk0 (v j) (hv j)
        invFun := fun w ↦ ⟨fun j ↦ (w j : F), fun j ↦ (w j).ne_zero⟩
        left_inv := fun ⟨v, _⟩ ↦ by ext; rfl
        right_inv := fun w ↦ by ext; rfl }
    rw [Nat.card_congr ((Equiv.subtypeEquiv eΦ hisUnit_iff).trans eUnits), Nat.card_fun,
      nat_card_units_eq, Nat.card_eq_fintype_card, Fintype.card_fin]
  · classical
    have htwo : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    let NzPair := { p : F × F // p ≠ (0, 0) }
    let eLin : { a : Fin 4 → F // IsUnit (Matrix.rowCirculant a) } ≃ (Fˣ × Fˣ × NzPair) :=
      { toFun := fun ⟨a, ha⟩ ↦
          have hcond := (isUnit_rowCirculant_fin4_iff_of_not_four_dvd hchar hdvd a).mp ha
          ⟨Units.mk0 (a 0 + a 1 + a 2 + a 3) hcond.1,
           Units.mk0 (a 0 - a 1 + a 2 - a 3) hcond.2.1,
           ⟨(a 0 - a 2, a 1 - a 3), fun hp ↦ by
             have hc0 : a 0 - a 2 = 0 := congrArg Prod.fst hp
             have hc1 : a 1 - a 3 = 0 := congrArg Prod.snd hp
             rcases hcond.2.2 with h13 | h02
             · exact h13 hc1
             · exact h02 hc0⟩⟩
        invFun := fun ⟨u₁, u₂, ⟨⟨d₀, d₁⟩, hdp⟩⟩ ↦
          let s₁ : F := u₁; let s₂ : F := u₂
          let a : Fin 4 → F := ![((s₁ + s₂) * 2⁻¹ + d₀) * 2⁻¹, ((s₁ - s₂) * 2⁻¹ + d₁) * 2⁻¹,
            ((s₁ + s₂) * 2⁻¹ - d₀) * 2⁻¹, ((s₁ - s₂) * 2⁻¹ - d₁) * 2⁻¹]
          ⟨a, (isUnit_rowCirculant_fin4_iff_of_not_four_dvd hchar hdvd a).mpr (by
            have hs1 : a 0 + a 1 + a 2 + a 3 = s₁ := by dsimp [a]; field_simp [htwo]; ring
            have hs2 : a 0 - a 1 + a 2 - a 3 = s₂ := by dsimp [a]; field_simp [htwo]; ring
            have hd0' : a 0 - a 2 = d₀ := by dsimp [a]; field_simp [htwo]; ring
            have hd1' : a 1 - a 3 = d₁ := by dsimp [a]; field_simp [htwo]; ring
            rw [hs1, hs2, hd0', hd1']
            refine ⟨u₁.ne_zero, u₂.ne_zero, ?_⟩
            by_contra hnor; rw [not_or, not_not, not_not] at hnor
            exact hdp (Prod.ext hnor.2 hnor.1))⟩
        left_inv := fun ⟨a, _⟩ ↦ by
          ext i; fin_cases i <;> (dsimp; field_simp [htwo]; ring)
        right_inv := fun ⟨u₁, u₂, ⟨⟨d₀, d₁⟩, _⟩⟩ ↦ by
          ext
          · dsimp only [Units.val_mk0]; dsimp; field_simp [htwo]; ring
          · dsimp only [Units.val_mk0]; dsimp; field_simp [htwo]; ring
          · dsimp; field_simp [htwo]; ring
          · dsimp; field_simp [htwo]; ring }
    have hcard_nz : Nat.card NzPair = Fintype.card F ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfilter : (Finset.univ.filter fun p : F × F ↦ p ≠ (0, 0)) =
          (Finset.univ : Finset (F × F)).erase (0, 0) := by
        ext p; simp [and_comm]
      rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, sq]
    rw [Nat.card_congr eLin, Nat.card_prod, Nat.card_prod, nat_card_units_eq, hcard_nz]
    have hq : 1 < Fintype.card F := card_gt_one F
    have hle1 : 1 ≤ Fintype.card F := by omega
    have hle2 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ hle1
    zify [hle1, hle2]; ring

/-- Fixed-matrix count `b({4}, t)` over a finite field `F` when `t_0 t_1 t_2 t_3 = 1`. -/
theorem fixedMatrixCount_part4_of_prod_eq_one {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : t 0 * t 1 * t 2 * t 3 = 1) :
    fixedMatrixCount F part4 t =
      let q := Fintype.card F
      if ringChar F = 2 then q ^ 3 * (q - 1)
      else if 4 ∣ (q - 1) then (q - 1) ^ 4
      else (q - 1) ^ 3 * (q + 1) := by
  rw [fixedMatrixCount_def, Nat.card_congr (fixedByPart4EquivRowCirculant ht),
    card_isUnit_rowCirculant_fin4]

/-- Full support characterization for `b({4}, t)`: nonzero iff `t_0 t_1 t_2 t_3 = 1`. -/
theorem fixedMatrixCount_part4_ne_zero_iff {F : Type u} [Field F] [Finite F]
    (t : Fin 4 → Fˣ) :
    fixedMatrixCount F part4 t ≠ 0 ↔ t 0 * t 1 * t 2 * t 3 = 1 := by
  let _ := Fintype.ofFinite F
  have hq : 1 < Fintype.card F := card_gt_one F
  refine ⟨fun hne ↦ by_contra fun hn ↦ hne (fixedMatrixCount_part4_eq_zero_of_prod_ne_one hn), ?_⟩
  intro ht; rw [fixedMatrixCount_part4_of_prod_eq_one ht]; dsimp only; split_ifs
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  · exact Nat.ne_of_gt (Nat.pow_pos (by omega))
  · exact Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))

/-- Closed-form Burnside contribution `B({4})` for `μ = {4}` over a finite field `F`. -/
theorem partitionContribution_part4 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part4 =
      let q : ℚ := Fintype.card F
      let P₄ : ℚ := factorIndicator 4 (Fintype.card F - 1)
      if ringChar F = 2 then q ^ 3 * (q - 1) ^ 4 / 4
      else (P₄ * (q - 1) ^ 7 + (1 - P₄) * (q - 1) ^ 6 * (q + 1)) / 4 := by
  classical
  rw [partitionContribution_eq_sum, partitionDenom_part4]
  let S : Finset (Fin 4 → Fˣ) :=
    Finset.univ.filter fun t : Fin 4 → Fˣ ↦ t 0 * t 1 * t 2 * t 3 = 1
  let mkTuple : Fˣ × Fˣ × Fˣ → (Fin 4 → Fˣ) :=
    fun ⟨u, v, w⟩ ↦ ![u, v, w, (u * v * w)⁻¹]
  have himg : S = ((Finset.univ : Finset Fˣ) ×ˢ
      ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ))).image mkTuple := by
    ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product]
    refine ⟨fun ht ↦ ⟨⟨t 0, t 1, t 2⟩, funext fun i ↦ ?_⟩,
      fun ⟨⟨u, v, w⟩, h⟩ ↦ h ▸ mul_inv_cancel (u * v * w)⟩
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change (t 0 * t 1 * t 2)⁻¹ = t 3; exact inv_eq_of_mul_eq_one_right ht
  have hinj : Function.Injective mkTuple := fun _ _ h ↦
    Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  have hcardS : S.card = (Fintype.card F - 1) ^ 3 := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nat_card_units_eq]; ring
  have hsupp : ∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part4 t : ℚ) =
      ∑ t ∈ S, (fixedMatrixCount F part4 t : ℚ) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [fixedMatrixCount_part4_eq_zero_of_prod_ne_one hnot, Nat.cast_zero]
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt (card_gt_one F)
  have heq : ∀ t ∈ S, (fixedMatrixCount F part4 t : ℚ) =
      (Nat.card { a : Fin 4 → F // IsUnit (Matrix.rowCirculant a) } : ℚ) := fun t ht ↦ by
    rw [fixedMatrixCount_def, Nat.card_congr (fixedByPart4EquivRowCirculant
      (Finset.mem_filter.mp ht).2)]
  rw [hsupp, Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, hcardS,
    card_isUnit_rowCirculant_fin4, factorIndicator_def]
  dsimp only; split_ifs <;> simp [Nat.cast_sub hq1] <;> ring

/-- Normalized contribution `B({4}) / (q - 1)^4`, equal to `dimFourTermB4` when `ringChar F = 2`
and `dimFourTermB4'` when `ringChar F ≠ 2`. -/
theorem partitionContribution_part4_div (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part4 / (((Fintype.card F : ℚ) - 1) ^ 4) =
      if ringChar F = 2 then dimFourTermB4 (Fintype.card F)
      else dimFourTermB4' (Fintype.card F) := by
  have hqm1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := card_sub_one_rat_ne_zero F
  rw [partitionContribution_part4, dimFourTermB4_def, dimFourTermB4'_def]
  dsimp only
  split_ifs <;> field_simp [hqm1]

end Papers.arxiv_2310_12368
