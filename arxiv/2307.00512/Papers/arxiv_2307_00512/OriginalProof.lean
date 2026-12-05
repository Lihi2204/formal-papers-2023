module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoran Kong, "A Correction on a Proof of a
   Combinatorial Property of the Set of Minimal Vectors in Root Lattices $\mathbb{A}_n$",
   arXiv:2307.00512v1, https://arxiv.org/abs/2307.00512v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_00512/README.md.
-/

public import Papers.arxiv_2307_00512.Defs

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Martinet's Original Proof of the Combinatorial Property (Section 2)

This module formalizes Section 2 of Kong's paper (`arXiv:2307.00512v1`), documenting Martinet's
characteristic-determinant bounds, small-rank base cases, and twin-system bound via a
rigorous laminar-family basis-replacement argument under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00512.abs_charMinor_eq_abs_det`,
  `Papers.arxiv_2307_00512.abs_charMinor_le_maxAbsDet`,
  `Papers.arxiv_2307_00512.IsCharDet.abs_le_maxAbsDet`,
  `Papers.arxiv_2307_00512.abs_repr_le_maxAbsDet`: characteristic minor and coordinate
  bounds in terms of full-rank determinants.
* `Papers.arxiv_2307_00512.abs_det_le_one_of_hypotheses`,
  `Papers.arxiv_2307_00512.abs_charMinor_le_one`,
  `Papers.arxiv_2307_00512.IsCharDet.abs_le_one`,
  `Papers.arxiv_2307_00512.abs_repr_le_one`,
  `Papers.arxiv_2307_00512.finite_of_hypotheses`: specialization to `K = 1` and finiteness
  of `S` under the generating hypothesis.
* `Papers.arxiv_2307_00512.repr_eq_or_eq_neg_of_ne_zero`,
  `Papers.arxiv_2307_00512.eq_or_eq_neg_on_pair_of_ne_zero`,
  `Papers.arxiv_2307_00512.not_mem_rootTriple`: coordinate sign alignment on pairs and
  exclusion of `(e_i - e_j, e_i - e_k, e_j + e_k)`.
* `Papers.arxiv_2307_00512.typeACharacterization_zero`,
  `Papers.arxiv_2307_00512.typeACharacterization_one`,
  `Papers.arxiv_2307_00512.typeACharacterization_two`,
  `Papers.arxiv_2307_00512.typeACharacterization_three`: base-case characterizations for
  ranks `0, 1, 2, 3`.
* `Papers.arxiv_2307_00512.exists_tailBasis_extending_twinSet`,
  `Papers.arxiv_2307_00512.twinSet_linearIndependent`,
  `Papers.arxiv_2307_00512.twinSet_ncard_le`: extension of twin systems to a `ℤ`-basis
  of `submodTail B` and cardinality bound `|twinSet B S| ≤ m`.

## Source correspondence

* `main.tex` (`arXiv:2307.00512v1`), Section 2:
  - : `abs_charMinor_eq_abs_det`, `abs_charMinor_le_maxAbsDet`,
    `IsCharDet.abs_le_maxAbsDet`, `abs_repr_le_maxAbsDet`.
  - : `eq_or_eq_neg_on_pair_of_ne_zero`, `not_mem_rootTriple`.
  - Cases `n = 0, 1, 2, 3`: `typeACharacterization_zero`, `typeACharacterization_one`,
    `typeACharacterization_two`, `typeACharacterization_three`.
  - : `exists_tailBasis_extending_twinSet`, `twinSet_linearIndependent`,
    `twinSet_ncard_le`.

## Formalization Notes

None in this module; the later errors in Section 2 are
treated in `MistakesAndCounterexample.lean`.
-/

public section

namespace Papers.arxiv_2307_00512

section CharMinorBounds

variable {M : Type*} [AddCommGroup M]

/-- Every `r × r` characteristic minor of `(B, x)` equals the full `n × n` determinant of `B`
evaluated on a family obtained by completing `x` with `n - r` basis vectors of `B`. -/
theorem abs_charMinor_eq_abs_det {n r : ℕ} (B : Module.Basis (Fin n) ℤ M)
    (row : Fin r ↪ Fin n) (x : Fin r → M) :
    ∃ v : Fin n → M, (∀ k, (∃ j, v k = x j) ∨ (∃ i, v k = B i)) ∧
      |charMinor B row x| = |B.det v| := by
  classical
  let e₁ : Fin r ≃ Set.range row := Equiv.ofInjective row row.injective
  have hcard : Fintype.card ↥(Set.range row)ᶜ = n - r := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
  let e₂ : Fin (n - r) ≃ ↥(Set.range row)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  let σ : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    (e₁.sumCongr e₂).trans (Equiv.Set.sumCompl (Set.range row))
  have hσ_inl : ∀ i : Fin r, σ (Sum.inl i) = row i := fun _ ↦ rfl
  have hσ_inr_ne : ∀ (j : Fin (n - r)) (i : Fin r), σ (Sum.inr j) ≠ row i :=
    fun j i h ↦ (e₂ j).2 ⟨i, h.symm⟩
  let w : Fin r ⊕ Fin (n - r) → M := Sum.elim x (fun j ↦ B (σ (Sum.inr j)))
  let v : Fin n → M := w ∘ σ.symm
  refine ⟨v, fun k ↦ ?_, ?_⟩
  · cases h : σ.symm k with
    | inl j => exact Or.inl ⟨j, by change w (σ.symm k) = x j; rw [h]; rfl⟩
    | inr j => exact Or.inr ⟨σ (Sum.inr j), by change w (σ.symm k) = B _; rw [h]; rfl⟩
  · let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦ B.repr (x j) (row i)
    let C : Matrix (Fin (n - r)) (Fin r) ℤ :=
      Matrix.of fun i j ↦ B.repr (x j) (σ (Sum.inr i))
    have hmat : (B.toMatrix v).submatrix σ σ =
        Matrix.fromBlocks A 0 C (1 : Matrix (Fin (n - r)) (Fin (n - r)) ℤ) := by
      ext a b
      simp only [Matrix.submatrix_apply, Module.Basis.toMatrix_apply, Function.comp_apply,
        Equiv.symm_apply_apply, v]
      rcases a with i | i <;> rcases b with j | j
      · simp [A, w, hσ_inl]
      · simp [w, hσ_inl, Module.Basis.repr_self, (hσ_inr_ne j i).symm]
      · simp [C, w]
      · simp only [w, Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Module.Basis.repr_self, Finsupp.single_apply]
        have heq : σ (Sum.inr j) = σ (Sum.inr i) ↔ i = j := by
          rw [σ.apply_eq_iff_eq, Sum.inr.injEq, eq_comm]
        by_cases hij : i = j
        · simp [heq.mpr hij, hij]
        · simp [mt heq.mp hij, hij]
    have hdet : B.det v = charMinor B row x := by
      rw [B.det_apply, ← Matrix.det_submatrix_equiv_self σ (B.toMatrix v), hmat,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, charMinor_def]
    rw [hdet]

/-- Any `r × r` characteristic minor of `(B, S)` is bounded in absolute value by any upper
bound `K` on `|B.det v|` over `v : Fin n → S`. -/
theorem abs_charMinor_le_maxAbsDet {n r : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {S : Set M} (hB : ∀ i, B i ∈ S) {K : ℤ}
    (hK : ∀ v : Fin n → M, (∀ i, v i ∈ S) → |B.det v| ≤ K)
    (row : Fin r ↪ Fin n) {x : Fin r → M} (hx : ∀ j, x j ∈ S) :
    |charMinor B row x| ≤ K := by
  obtain ⟨v, hv, hdet⟩ := abs_charMinor_eq_abs_det B row x
  rw [hdet]
  refine hK v fun k ↦ ?_
  rcases hv k with ⟨j, hj⟩ | ⟨i, hi⟩
  · exact hj ▸ hx j
  · exact hi ▸ hB i

/-- Any characteristic determinant of `(B, S)` has absolute value at most `K`. -/
theorem IsCharDet.abs_le_maxAbsDet {n r : ℕ} {B : Module.Basis (Fin n) ℤ M}
    {S : Set M} {d : ℤ} (hd : IsCharDet B S r d) (hB : ∀ i, B i ∈ S) {K : ℤ}
    (hK : ∀ v : Fin n → M, (∀ i, v i ∈ S) → |B.det v| ≤ K) :
    |d| ≤ K := by
  rw [isCharDet_def] at hd
  rcases hd with ⟨_, row, col, _, hcol, rfl⟩
  exact abs_charMinor_le_maxAbsDet B hB hK row hcol

/-- Every `B`-coordinate of every element of `S` has absolute value at most `K`. -/
theorem abs_repr_le_maxAbsDet {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {S : Set M} (hB : ∀ i, B i ∈ S) {K : ℤ}
    (hK : ∀ v : Fin n → M, (∀ i, v i ∈ S) → |B.det v| ≤ K)
    {x : M} (hx : x ∈ S) (i : Fin n) :
    |B.repr x i| ≤ K := by
  let row : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let col : Fin 1 → M := fun _ ↦ x
  have hminor : charMinor B row col = B.repr x i := by
    rw [charMinor_def, Matrix.det_fin_one]; rfl
  rw [← hminor]
  exact abs_charMinor_le_maxAbsDet B hB hK row (fun _ ↦ hx)

end CharMinorBounds

section SpecializationKOne

variable {M : Type*} [AddCommGroup M]

/-- Under the generating hypothesis, every full `n × n` determinant with columns in `S` has
absolute value at most `1`. -/
theorem abs_det_le_one_of_hypotheses {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {v : Fin n → M} (hv : ∀ i, v i ∈ S) :
    |B.det v| ≤ 1 := by
  rcases det_mem_of_hypotheses B hgen hv with h | h | h <;> simp [h]

/-- Under the generating hypothesis, every characteristic minor of `(B, S)` has absolute value
at most `1`. -/
theorem abs_charMinor_le_one {n r : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (row : Fin r ↪ Fin n) {x : Fin r → M} (hx : ∀ j, x j ∈ S) :
    |charMinor B row x| ≤ 1 :=
  abs_charMinor_le_maxAbsDet B hB (fun _ hv ↦ abs_det_le_one_of_hypotheses B hgen hv) row hx

/-- Under the generating hypothesis, every characteristic determinant has absolute value
at most `1`. -/
theorem IsCharDet.abs_le_one {n r : ℕ} {B : Module.Basis (Fin n) ℤ M} {S : Set M}
    {d : ℤ} (hd : IsCharDet B S r d) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    |d| ≤ 1 :=
  hd.abs_le_maxAbsDet hB (fun _ hv ↦ abs_det_le_one_of_hypotheses B hgen hv)

/-- Under the generating hypothesis, every `B`-coordinate of any element of `S` lies in
`[-1, 1]`. -/
theorem abs_repr_le_one {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {x : M} (hx : x ∈ S) (i : Fin n) :
    |B.repr x i| ≤ 1 :=
  abs_repr_le_maxAbsDet B hB (fun _ hv ↦ abs_det_le_one_of_hypotheses B hgen hv) hx i

/-- Under the rank and generating hypotheses, `S` is necessarily finite. -/
theorem finite_of_hypotheses [Module.Free ℤ M] [Module.Finite ℤ M] {n : ℕ}
    (hrank : Module.finrank ℤ M = n) {S : Set M}
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = n)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.Finite := by
  obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  let f : S → (Fin n → Set.Icc (-1 : ℤ) 1) :=
    fun x i ↦ ⟨B.repr x.1 i, abs_le.mp (abs_repr_le_one B hB hgen x.2 i)⟩
  have hfinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (B.repr.injective (Finsupp.ext fun i ↦ congrArg Subtype.val (congrFun hxy i)))
  have hfin : Finite (Fin n → Set.Icc (-1 : ℤ) 1) :=
    @Pi.finite _ _ (Finite.of_fintype (Fin n)) (fun _ ↦ (Set.finite_Icc (-1 : ℤ) 1).to_subtype)
  exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfin f hfinj)

end SpecializationKOne

section CharMinorSignAndTriple

variable {M : Type*} [AddCommGroup M]

private theorem eq_zero_or_one_or_neg_one {a : ℤ} (h : |a| ≤ 1) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  rw [abs_le] at h; omega

private theorem eq_one_or_neg_one {a : ℤ} (h : |a| ≤ 1) (hne : a ≠ 0) :
    a = 1 ∨ a = -1 := by
  rw [abs_le] at h; omega

/-- Any two nonzero `B`-coordinates of an element of `S` are either equal or opposite. -/
theorem repr_eq_or_eq_neg_of_ne_zero {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ k, B k ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {x : M} (hx : x ∈ S) {i j : Fin n}
    (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0) :
    B.repr x i = B.repr x j ∨ B.repr x i = -B.repr x j := by
  have hi := abs_le.mp (abs_repr_le_one B hB hgen hx i)
  have hj := abs_le.mp (abs_repr_le_one B hB hgen hx j)
  omega

/-- If two elements of `S` both have nonzero `B`-coordinates at distinct indices `i ≠ j`,
then their `(i, j)`-coordinate pairs are either equal or opposite. -/
theorem eq_or_eq_neg_on_pair_of_ne_zero {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ k, B k ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {x y : M} (hx : x ∈ S) (hy : y ∈ S) {i j : Fin n} (hij : i ≠ j)
    (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0)
    (hyi : B.repr y i ≠ 0) (hyj : B.repr y j ≠ 0) :
    (B.repr x i = B.repr y i ∧ B.repr x j = B.repr y j) ∨
      (B.repr x i = -B.repr y i ∧ B.repr x j = -B.repr y j) := by
  let rowFn : Fin 2 → Fin n := fun k ↦ if k = 0 then i else j
  let row : Fin 2 ↪ Fin n := ⟨rowFn, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [rowFn, hij.symm]⟩
  let col : Fin 2 → M := fun k ↦ if k = 0 then x else y
  have hr0 : row 0 = i := rfl
  have hr1 : row 1 = j := rfl
  have hc0 : col 0 = x := rfl
  have hc1 : col 1 = y := rfl
  have hminor : |charMinor B row col| ≤ 1 :=
    abs_charMinor_le_one B hB hgen row (fun k ↦ by fin_cases k <;> assumption)
  rw [charMinor_def, Matrix.det_fin_two] at hminor
  simp only [Matrix.of_apply, hr0, hr1, hc0, hc1] at hminor
  have hxi' := eq_one_or_neg_one (abs_repr_le_one B hB hgen hx i) hxi
  have hxj' := eq_one_or_neg_one (abs_repr_le_one B hB hgen hx j) hxj
  have hyi' := eq_one_or_neg_one (abs_repr_le_one B hB hgen hy i) hyi
  have hyj' := eq_one_or_neg_one (abs_repr_le_one B hB hgen hy j) hyj
  rcases hxi' with h1 | h1 <;> rcases hxj' with h2 | h2 <;>
    rcases hyi' with h3 | h3 <;> rcases hyj' with h4 | h4 <;>
    (rw [h1, h2, h3, h4] at hminor ⊢; first | (norm_num at hminor; done) | norm_num)

/-- For pairwise distinct basis indices `i, j, k`, the triple
`(B i - B j, B i - B k, B j + B k)` cannot all lie in `S`. -/
theorem not_mem_rootTriple {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ a, B a ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ a, v a ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (B i - B j ∈ S ∧ B i - B k ∈ S ∧ B j + B k ∈ S) := by
  rintro ⟨h1, h2, h3⟩
  let rowFn : Fin 3 → Fin n := fun a ↦ match a with | 0 => i | 1 => j | 2 => k
  let row : Fin 3 ↪ Fin n := ⟨rowFn, fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [rowFn, hij.symm, hik.symm, hjk.symm]⟩
  let col : Fin 3 → M := fun a ↦ match a with
    | 0 => B i - B j | 1 => B i - B k | 2 => B j + B k
  have hr0 : row 0 = i := rfl
  have hr1 : row 1 = j := rfl
  have hr2 : row 2 = k := rfl
  have hc0 : col 0 = B i - B j := rfl
  have hc1 : col 1 = B i - B k := rfl
  have hc2 : col 2 = B j + B k := rfl
  have hminor : |charMinor B row col| ≤ 1 :=
    abs_charMinor_le_one B hB hgen row (fun a ↦ by fin_cases a <;> assumption)
  rw [charMinor_def, Matrix.det_fin_three] at hminor
  simp only [Matrix.of_apply, hr0, hr1, hr2, hc0, hc1, hc2, map_sub, map_add,
    Module.Basis.repr_self, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
    Finsupp.single_eq_of_ne hik, Finsupp.single_eq_of_ne hik.symm,
    Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hjk.symm] at hminor
  norm_num at hminor

end CharMinorSignAndTriple

section SmallRankCases

variable {M : Type*} [AddCommGroup M]

private theorem characterization_of_basis_eq {n : ℕ} {S : Set M}
    (hneg : ∀ x ∈ S, -x ∈ S) (e : Module.Basis (Fin n) ℤ M)
    (hS : S = typeASetOfBasis e) :
    S.ncard = n * (n + 1) ∧
      (∀ H : Set M, IsHalfSystem S H → H.ncard = n * (n + 1) / 2) ∧
      ∃ e' : Module.Basis (Fin n) ℤ M, (∀ i, e' i ∈ S) ∧ S = typeASetOfBasis e' := by
  have hcardS : S.ncard = n * (n + 1) := by rw [hS]; exact ncard_typeASetOfBasis e.linearIndependent
  refine ⟨hcardS, fun H hH ↦ ?_, e, fun i ↦ hS ▸ apply_mem_typeASetOfBasis e i, hS⟩
  have hmul := hH.ncard_eq_two_mul hneg
  omega

private theorem basis_mem_of_unitsSMul {n : ℕ} (B : Module.Basis (Fin n) ℤ M)
    {S : Set M} (hB : ∀ i, B i ∈ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (w : Fin n → ℤˣ) : ∀ i, B.unitsSMul w i ∈ S := fun i ↦ by
  rw [Module.Basis.unitsSMul_apply]
  rcases Int.units_eq_one_or (w i) with h | h <;> rw [h]
  · simpa using hB i
  · simpa using hneg (B i) (hB i)

private theorem repr_cases_unit {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {x : M} (hx : x ∈ S) (i : Fin n) :
    B.repr x i = 0 ∨ B.repr x i = 1 ∨ B.repr x i = -1 :=
  eq_zero_or_one_or_neg_one (abs_repr_le_one B hB hgen hx i)

private theorem repr_opp_of_sub_mem {n : ℕ} (B : Module.Basis (Fin n) ℤ M) {S : Set M}
    (hB : ∀ k, B k ∈ S)
    (hgen : ∀ v : Fin n → M, (∀ k, v k ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    {i j : Fin n} (hij : i ≠ j) (hsub : B i - B j ∈ S) {x : M} (hx : x ∈ S)
    (hxi : B.repr x i ≠ 0) (hxj : B.repr x j ≠ 0) :
    B.repr x j = -B.repr x i := by
  have hpair := eq_or_eq_neg_on_pair_of_ne_zero B hB hgen hx hsub hij hxi hxj
    (by simp [hij.symm]) (by simp [hij])
  simp only [map_sub, Module.Basis.repr_self, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
    sub_zero, zero_sub] at hpair
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem subset_typeASet_two (B : Module.Basis (Fin 2) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S) (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hgen : ∀ v : Fin 2 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (hno_add : B 0 + B 1 ∉ S) :
    S ⊆ typeASetOfBasis B := by
  intro x hx
  have hsum : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 := by
    conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_two]
  rcases repr_cases_unit B hB hgen hx 0 with c0 | c0 | c0 <;>
    rcases repr_cases_unit B hB hgen hx 1 with c1 | c1 | c1 <;>
    rw [c0, c1] at hsum <;>
    simp only [zero_smul, one_smul, neg_one_smul, zero_add, add_zero] at hsum
  · exact absurd (hsum ▸ hx) h0
  · exact hsum ▸ apply_mem_typeASetOfBasis B 1
  · exact hsum ▸ neg_apply_mem_typeASetOfBasis B 1
  · exact hsum ▸ apply_mem_typeASetOfBasis B 0
  · exact absurd (hsum ▸ hx) hno_add
  · rw [hsum, ← sub_eq_add_neg]; exact sub_mem_typeASetOfBasis B (by decide)
  · exact hsum ▸ neg_apply_mem_typeASetOfBasis B 0
  · rw [hsum, neg_add_eq_sub]; exact sub_mem_typeASetOfBasis B (by decide)
  · have hbad : B 0 + B 1 = -x := by rw [hsum]; abel
    exact absurd (hbad ▸ hneg x hx) hno_add

private theorem typeA_two_of_sub_mem (B : Module.Basis (Fin 2) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S) (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hgen : ∀ v : Fin 2 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (hsub : B 0 - B 1 ∈ S) :
    S = typeASetOfBasis B := by
  have hno_add : B 0 + B 1 ∉ S := fun hadd ↦ by
    have hbad := repr_opp_of_sub_mem B hB hgen (by decide : (0 : Fin 2) ≠ 1) hsub hadd
      (by simp) (by simp)
    simp at hbad
  apply Set.Subset.antisymm (subset_typeASet_two B hB h0 hneg hgen hno_add)
  intro x hx
  rw [mem_typeASetOfBasis_iff] at hx
  rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
  · exact hB i
  · exact hneg _ (hB i)
  · fin_cases i <;> fin_cases j <;> dsimp <;>
      first | exact absurd hij (by decide) | exact hsub
  · fin_cases i <;> fin_cases j <;> dsimp <;>
      first | exact absurd hij (by decide) | exact hneg _ hsub

private theorem ncard_supp_pattern_le_two (B : Module.Basis (Fin 3) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hgen : ∀ v : Fin 3 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (p : Fin 3 → Bool) {i₀ : Fin 3} (hp : p i₀ = true) :
    ({x ∈ S | ∀ j : Fin 3, decide (B.repr x j ≠ 0) = p j}).Finite ∧
      ({x ∈ S | ∀ j : Fin 3, decide (B.repr x j ≠ 0) = p j}).ncard ≤ 2 := by
  by_cases hne : ({x ∈ S | ∀ j : Fin 3, decide (B.repr x j ≠ 0) = p j}).Nonempty
  · obtain ⟨x₀, hx₀S, hx₀p⟩ := hne
    have hxi₀ : B.repr x₀ i₀ ≠ 0 := by simpa [hp] using hx₀p i₀
    have hPsub : {x ∈ S | ∀ j : Fin 3, decide (B.repr x j ≠ 0) = p j} ⊆ ({x₀, -x₀} : Set M) := by
      intro z ⟨hzS, hzp⟩
      have hzi₀ : B.repr z i₀ ≠ 0 := by simpa [hp] using hzp i₀
      have hxeq := eq_one_or_neg_one (abs_repr_le_one B hB hgen hx₀S i₀) hxi₀
      have hzeq := eq_one_or_neg_one (abs_repr_le_one B hB hgen hzS i₀) hzi₀
      have halign : ∀ {w : M}, w ∈ S → (∀ j : Fin 3, decide (B.repr w j ≠ 0) = p j) →
          B.repr w i₀ = B.repr x₀ i₀ → w = x₀ := by
        intro w hwS hwp hwi₀
        apply B.repr.injective; ext j
        by_cases hj : j = i₀
        · exact hj ▸ hwi₀
        · by_cases hnz : p j = true
          · have hwj : B.repr w j ≠ 0 := by simpa [hnz] using hwp j
            have hx₀j : B.repr x₀ j ≠ 0 := by simpa [hnz] using hx₀p j
            have hpair := eq_or_eq_neg_on_pair_of_ne_zero B hB hgen hwS hx₀S
              (Ne.symm hj) (hwi₀ ▸ hxi₀) hwj hxi₀ hx₀j
            rcases hpair with ⟨_, h⟩ | ⟨hbad, _⟩
            · exact h
            · rw [hwi₀] at hbad; rcases hxeq with h1 | h1 <;> rw [h1] at hbad <;> omega
          · have hpf : p j = false := Bool.eq_false_iff.mpr hnz
            exact (by simpa [hpf] using hwp j : B.repr w j = 0).trans
              (by simpa [hpf] using hx₀p j : B.repr x₀ j = 0).symm
      by_cases heq : B.repr z i₀ = B.repr x₀ i₀
      · exact Or.inl (halign hzS hzp heq)
      · have hneg_eq : B.repr (-z) i₀ = B.repr x₀ i₀ := by
          simp only [map_neg, Finsupp.coe_neg, Pi.neg_apply]
          rcases hxeq with h1 | h1 <;> rcases hzeq with h2 | h2 <;> omega
        exact Or.inr (neg_eq_iff_eq_neg.mp
          (halign (hneg z hzS) (fun j ↦ by simpa using hzp j) hneg_eq))
    have hpair_fin : ({x₀, -x₀} : Set M).Finite := (Set.finite_singleton _).insert _
    refine ⟨hpair_fin.subset hPsub, (Set.ncard_le_ncard hPsub hpair_fin).trans ?_⟩
    exact (Set.ncard_insert_le x₀ {-x₀}).trans (by simp)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

private theorem typeA_three_of_two_subs (B : Module.Basis (Fin 3) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S) (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hcard : 12 ≤ S.ncard)
    (hgen : ∀ v : Fin 3 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤)
    (h01 : B 0 - B 1 ∈ S) (h02 : B 0 - B 2 ∈ S) :
    ∃ e : Module.Basis (Fin 3) ℤ M, S = typeASetOfBasis e := by
  have hno_add12 : B 1 + B 2 ∉ S := fun h ↦
    not_mem_rootTriple B hB hgen (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2) ⟨h01, h02, h⟩
  have hmem_pos : ∀ {y : M}, y ∈ S → B.repr y 0 = 1 →
      y ∈ typeASetOfBasis B ∨ y = B 0 - B 1 - B 2 := by
    intro y hy hy0
    have hsum : y = B 0 + B.repr y 1 • B 1 + B.repr y 2 • B 2 := by
      conv_lhs => rw [← B.sum_repr y, Fin.sum_univ_three, hy0, one_smul]
    have hopp1 : B.repr y 1 ≠ 0 → B.repr y 1 = -1 := fun h ↦ by
      have := repr_opp_of_sub_mem B hB hgen (by decide : (0 : Fin 3) ≠ 1) h01 hy
        (by rw [hy0]; decide) h
      omega
    have hopp2 : B.repr y 2 ≠ 0 → B.repr y 2 = -1 := fun h ↦ by
      have := repr_opp_of_sub_mem B hB hgen (by decide : (0 : Fin 3) ≠ 2) h02 hy
        (by rw [hy0]; decide) h
      omega
    by_cases h1 : B.repr y 1 = 0 <;> by_cases h2 : B.repr y 2 = 0
    · simp only [h1, h2, zero_smul, add_zero] at hsum
      exact Or.inl (hsum ▸ apply_mem_typeASetOfBasis B 0)
    · have c2 := hopp2 h2
      simp only [h1, c2, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg] at hsum
      exact Or.inl (hsum ▸ sub_mem_typeASetOfBasis B (by decide))
    · have c1 := hopp1 h1
      simp only [c1, h2, zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg] at hsum
      exact Or.inl (hsum ▸ sub_mem_typeASetOfBasis B (by decide))
    · have c1 := hopp1 h1; have c2 := hopp2 h2
      rw [hsum, c1, c2]; exact Or.inr (by simp [sub_eq_add_neg, add_assoc])
  have hmem_split : ∀ {x : M}, x ∈ S →
      x ∈ typeASetOfBasis B ∨ x = B 0 - B 1 - B 2 ∨ x = -(B 0 - B 1 - B 2) := by
    intro x hx
    rcases repr_cases_unit B hB hgen hx 0 with h0' | h1' | hn'
    · have hsum : x = B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three, h0', zero_smul, zero_add]
      rcases repr_cases_unit B hB hgen hx 1 with c1 | c1 | c1 <;>
        rcases repr_cases_unit B hB hgen hx 2 with c2 | c2 | c2 <;>
        rw [c1, c2] at hsum <;>
        simp only [zero_smul, one_smul, neg_one_smul, zero_add, add_zero] at hsum
      · exact absurd (hsum ▸ hx) h0
      · exact Or.inl (hsum ▸ apply_mem_typeASetOfBasis B 2)
      · exact Or.inl (hsum ▸ neg_apply_mem_typeASetOfBasis B 2)
      · exact Or.inl (hsum ▸ apply_mem_typeASetOfBasis B 1)
      · exact absurd (hsum ▸ hx) hno_add12
      · rw [hsum, ← sub_eq_add_neg]; exact Or.inl (sub_mem_typeASetOfBasis B (by decide))
      · exact Or.inl (hsum ▸ neg_apply_mem_typeASetOfBasis B 1)
      · rw [hsum, neg_add_eq_sub]; exact Or.inl (sub_mem_typeASetOfBasis B (by decide))
      · have hbad : B 1 + B 2 = -x := by rw [hsum]; abel
        exact absurd (hbad ▸ hneg x hx) hno_add12
    · rcases hmem_pos hx h1' with h | h <;> tauto
    · rcases hmem_pos (hneg x hx) (by simp [hn']) with h | h
      · exact Or.inl (neg_neg x ▸ neg_mem_typeASetOfBasis B h)
      · exact Or.inr (Or.inr (neg_eq_iff_eq_neg.mp h))
  have hnot_both : ¬ (B 1 - B 2 ∈ S ∧ B 0 - B 1 - B 2 ∈ S) := by
    rintro ⟨ha, hb⟩
    have hbad := repr_opp_of_sub_mem B hB hgen (by decide : (1 : Fin 3) ≠ 2) ha hb
      (by simp) (by simp)
    simp at hbad
  by_cases h12 : B 1 - B 2 ∈ S
  · have hno3 : B 0 - B 1 - B 2 ∉ S := fun h ↦ hnot_both ⟨h12, h⟩
    refine ⟨B, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · rcases hmem_split hx with h | rfl | rfl
      · exact h
      · exact absurd hx hno3
      · exact absurd (neg_neg (B 0 - B 1 - B 2) ▸ hneg _ hx) hno3
    · rw [mem_typeASetOfBasis_iff] at hx
      rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
      · exact hB i
      · exact hneg _ (hB i)
      · fin_cases i <;> fin_cases j <;> dsimp <;>
          first | exact absurd hij (by decide) | exact h01 | exact h02 | exact h12
      · fin_cases i <;> fin_cases j <;> dsimp <;>
          first | exact absurd hij (by decide) | exact hneg _ h01 | exact hneg _ h02 |
            exact hneg _ h12
  · by_cases h123 : B 0 - B 1 - B 2 ∈ S
    · let f : M →ₗ[ℤ] M := B.constr ℤ (fun i : Fin 3 ↦ match i with
        | 0 => B 0 | 1 => B 0 - B 1 | 2 => B 2)
      have hff : f.comp f = LinearMap.id := by
        apply B.ext; intro i; fin_cases i <;> simp [f, Fin.sum_univ_three]
      let e : Module.Basis (Fin 3) ℤ M := B.map (LinearEquiv.ofLinearMap f f hff hff)
      have he0 : e 0 = B 0 := by simp [e, f]
      have he1 : e 1 = B 0 - B 1 := by simp [e, f]
      have he2 : e 2 = B 2 := by simp [e, f]
      refine ⟨e, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
      · rcases hmem_split hx with h | rfl | rfl
        · rw [mem_typeASetOfBasis_iff] at h
          rcases h with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
          · fin_cases i <;> dsimp
            · exact he0 ▸ apply_mem_typeASetOfBasis e 0
            · have : B 1 = e 0 - e 1 := by rw [he0, he1]; abel
              exact this ▸ sub_mem_typeASetOfBasis e (by decide)
            · exact he2 ▸ apply_mem_typeASetOfBasis e 2
          · fin_cases i <;> dsimp
            · exact he0 ▸ neg_apply_mem_typeASetOfBasis e 0
            · have : -B 1 = -(e 0 - e 1) := by rw [he0, he1]; abel
              exact this ▸ neg_mem_typeASetOfBasis e (sub_mem_typeASetOfBasis e (by decide))
            · exact he2 ▸ neg_apply_mem_typeASetOfBasis e 2
          · fin_cases i <;> fin_cases j <;> dsimp at * <;>
              first | exact absurd hij (by decide) | exact he1 ▸ apply_mem_typeASetOfBasis e 1 |
                (rw [← he0, ← he2]; exact sub_mem_typeASetOfBasis e (by decide)) |
                exact absurd hx h12
          · fin_cases i <;> fin_cases j <;> dsimp at * <;>
              first | exact absurd hij (by decide) |
                exact he1 ▸ neg_apply_mem_typeASetOfBasis e 1 |
                (rw [← he0, ← he2];
                  exact neg_mem_typeASetOfBasis e (sub_mem_typeASetOfBasis e (by decide))) |
                exact absurd (neg_neg (B 1 - B 2) ▸ hneg _ hx) h12
        · have : B 0 - B 1 - B 2 = e 1 - e 2 := by rw [he1, he2]
          exact this ▸ sub_mem_typeASetOfBasis e (by decide)
        · have : -(B 0 - B 1 - B 2) = -(e 1 - e 2) := by rw [he1, he2]
          exact this ▸ neg_mem_typeASetOfBasis e (sub_mem_typeASetOfBasis e (by decide))
      · have he_mem : ∀ i : Fin 3, e i ∈ S := fun i ↦ by
          fin_cases i <;> [exact he0 ▸ hB 0; exact he1 ▸ h01; exact he2 ▸ hB 2]
        have he_sub : ∀ i j : Fin 3, i < j → e i - e j ∈ S := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> dsimp <;>
            first | exact absurd hij (by decide) |
              (rw [he0, he1, sub_sub_cancel]; exact hB 1) |
              (rw [he0, he2]; exact h02) | (rw [he1, he2]; exact h123)
        rw [mem_typeASetOfBasis_iff] at hx
        rcases hx with ⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩
        · exact he_mem i
        · exact hneg _ (he_mem i)
        · exact he_sub i j hij
        · exact hneg _ (he_sub i j hij)
    · exfalso
      have hssub : S ⊂ typeASetOfBasis B := by
        refine ⟨fun x hx ↦ ?_, fun h ↦ h12 (h (sub_mem_typeASetOfBasis B (by decide)))⟩
        rcases hmem_split hx with h | rfl | rfl
        · exact h
        · exact absurd hx h123
        · exact absurd (neg_neg (B 0 - B 1 - B 2) ▸ hneg _ hx) h123
      have hlt := Set.ncard_lt_ncard hssub (finite_typeASetOfBasis B)
      rw [ncard_typeASetOfBasis B.linearIndependent] at hlt
      omega

private theorem exists_two_subs_of_three (B : Module.Basis (Fin 3) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S) (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hcard : 12 ≤ S.ncard)
    (hgen : ∀ v : Fin 3 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (B a + B b ∈ S ∨ B a - B b ∈ S) ∧ (B a + B c ∈ S ∨ B a - B c ∈ S) := by
  let p01 : Fin 3 → Bool := fun j ↦ match j with | 0 => true | 1 => true | 2 => false
  let p02 : Fin 3 → Bool := fun j ↦ match j with | 0 => true | 1 => false | 2 => true
  let p12 : Fin 3 → Bool := fun j ↦ match j with | 0 => false | 1 => true | 2 => true
  let p123 : Fin 3 → Bool := fun _ ↦ true
  let P (p : Fin 3 → Bool) : Set M := {x ∈ S | ∀ j : Fin 3, decide (B.repr x j ≠ 0) = p j}
  let R : Set M := ({B 0, -B 0, B 1, -B 1, B 2, -B 2} : Set M)
  have hQ := ncard_supp_pattern_le_two B hB hneg hgen p123 (i₀ := 0) rfl
  have hP01 := ncard_supp_pattern_le_two B hB hneg hgen p01 (i₀ := 0) rfl
  have hP02 := ncard_supp_pattern_le_two B hB hneg hgen p02 (i₀ := 0) rfl
  have hP12 := ncard_supp_pattern_le_two B hB hneg hgen p12 (i₀ := 1) rfl
  have hQ_le : (P p123).ncard ≤ 2 := hQ.2
  have hP01_le : (P p01).ncard ≤ 2 := hP01.2
  have hP02_le : (P p02).ncard ≤ 2 := hP02.2
  have hP12_le : (P p12).ncard ≤ 2 := hP12.2
  have hR_fin : R.Finite :=
    (((((Set.finite_singleton (-B 2)).insert _).insert _).insert _).insert _).insert _
  have hR_le : R.ncard ≤ 6 := by
    dsimp [R]
    iterate 5
      refine (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Set.ncard_singleton _).le
  have hS_sub : S ⊆ R ∪ (P p01 ∪ (P p02 ∪ (P p12 ∪ P p123))) := by
    intro x hx
    have hsum : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
      conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
    by_cases c0 : B.repr x 0 = 0 <;> by_cases c1 : B.repr x 1 = 0 <;>
      by_cases c2 : B.repr x 2 = 0
    · simp only [c0, c1, c2, zero_smul, add_zero] at hsum; exact absurd (hsum ▸ hx) h0
    · rcases eq_one_or_neg_one (abs_repr_le_one B hB hgen hx 2) c2 with r | r <;>
        simp only [c0, c1, r, zero_smul, one_smul, neg_one_smul, zero_add] at hsum <;>
        exact Or.inl (by simp [R, hsum])
    · rcases eq_one_or_neg_one (abs_repr_le_one B hB hgen hx 1) c1 with r | r <;>
        simp only [c0, c2, r, zero_smul, one_smul, neg_one_smul, zero_add, add_zero] at hsum <;>
        exact Or.inl (by simp [R, hsum])
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, fun j ↦ ?_⟩)))
      fin_cases j <;> simp [p12, c0, c1, c2]
    · rcases eq_one_or_neg_one (abs_repr_le_one B hB hgen hx 0) c0 with r | r <;>
        simp only [c1, c2, r, zero_smul, one_smul, neg_one_smul, add_zero] at hsum <;>
        exact Or.inl (by simp [R, hsum])
    · refine Or.inr (Or.inr (Or.inl ⟨hx, fun j ↦ ?_⟩))
      fin_cases j <;> simp [p02, c0, c1, c2]
    · refine Or.inr (Or.inl ⟨hx, fun j ↦ ?_⟩)
      fin_cases j <;> simp [p01, c0, c1, c2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, fun j ↦ ?_⟩)))
      fin_cases j <;> simp [p123, c0, c1, c2]
  have hfinU : (R ∪ (P p01 ∪ (P p02 ∪ (P p12 ∪ P p123)))).Finite :=
    hR_fin.union (hP01.1.union (hP02.1.union (hP12.1.union hQ.1)))
  have hbound : S.ncard ≤
      R.ncard + ((P p01).ncard + ((P p02).ncard + ((P p12).ncard + (P p123).ncard))) :=
    (Set.ncard_le_ncard hS_sub hfinU).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
          (Set.ncard_union_le _ _) _)) _)) _))
  have hextract : ∀ (i j k : Fin 3) (p : Fin 3 → Bool), i ≠ j → i ≠ k → j ≠ k →
      p i = true → p j = true → p k = false →
      (P p).Nonempty → B i + B j ∈ S ∨ B i - B j ∈ S := by
    intro i j k p hij hik hjk pi pj pk ⟨x, hxS, hxp⟩
    have hxi : B.repr x i ≠ 0 := by simpa [pi] using hxp i
    have hxj : B.repr x j ≠ 0 := by simpa [pj] using hxp j
    have hxk : B.repr x k = 0 := by simpa [pk] using hxp k
    have hsum : x = B.repr x i • B i + B.repr x j • B j := by
      have h3 : x = B.repr x 0 • B 0 + B.repr x 1 • B 1 + B.repr x 2 • B 2 := by
        conv_lhs => rw [← B.sum_repr x, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        dsimp at hxk hij hik hjk ⊢ <;>
        first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk |
          (rw [hxk, zero_smul] at h3; exact h3.trans (by abel))
    rcases eq_one_or_neg_one (abs_repr_le_one B hB hgen hxS i) hxi with ci | ci <;>
      rcases eq_one_or_neg_one (abs_repr_le_one B hB hgen hxS j) hxj with cj | cj
    · rw [ci, cj, one_smul, one_smul] at hsum; exact Or.inl (hsum ▸ hxS)
    · rw [ci, cj, one_smul, neg_one_smul, ← sub_eq_add_neg] at hsum; exact Or.inr (hsum ▸ hxS)
    · have hnegx : B i - B j = -x := by rw [hsum, ci, cj]; abel
      exact Or.inr (hnegx ▸ hneg x hxS)
    · have hnegx : B i + B j = -x := by rw [hsum, ci, cj]; abel
      exact Or.inl (hnegx ▸ hneg x hxS)
  by_cases n01 : (P p01).Nonempty <;> by_cases n02 : (P p02).Nonempty <;>
    by_cases n12 : (P p12).Nonempty
  · exact ⟨0, 1, 2, by decide, by decide, by decide,
      hextract 0 1 2 p01 (by decide) (by decide) (by decide) rfl rfl rfl n01,
      hextract 0 2 1 p02 (by decide) (by decide) (by decide) rfl rfl rfl n02⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide,
      hextract 0 1 2 p01 (by decide) (by decide) (by decide) rfl rfl rfl n01,
      hextract 0 2 1 p02 (by decide) (by decide) (by decide) rfl rfl rfl n02⟩
  · refine ⟨1, 0, 2, by decide, by decide, by decide, ?_,
      hextract 1 2 0 p12 (by decide) (by decide) (by decide) rfl rfl rfl n12⟩
    rcases hextract 0 1 2 p01 (by decide) (by decide) (by decide) rfl rfl rfl n01 with h | h
    · exact Or.inl (by rwa [add_comm])
    · exact Or.inr (by have := hneg _ h; rwa [neg_sub] at this)
  · exfalso; rw [Set.not_nonempty_iff_eq_empty] at n02 n12; simp [n02, n12] at hbound; omega
  · refine ⟨2, 0, 1, by decide, by decide, by decide, ?_, ?_⟩
    · rcases hextract 0 2 1 p02 (by decide) (by decide) (by decide) rfl rfl rfl n02 with h | h
      · exact Or.inl (by rwa [add_comm])
      · exact Or.inr (by have := hneg _ h; rwa [neg_sub] at this)
    · rcases hextract 1 2 0 p12 (by decide) (by decide) (by decide) rfl rfl rfl n12 with h | h
      · exact Or.inl (by rwa [add_comm])
      · exact Or.inr (by have := hneg _ h; rwa [neg_sub] at this)
  · exfalso; rw [Set.not_nonempty_iff_eq_empty] at n01 n12; simp [n01, n12] at hbound; omega
  · exfalso; rw [Set.not_nonempty_iff_eq_empty] at n01 n02; simp [n01, n02] at hbound; omega
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty] at n01 n02 n12
    simp [n01, n02, n12] at hbound
    omega

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Base-case characterization at rank `0`. -/
theorem typeACharacterization_zero (hrank : Module.finrank ℤ M = 0) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = 0)
    (hgen : ∀ v : Fin 0 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = 0 ∧ (∀ H : Set M, IsHalfSystem S H → H.ncard = 0) ∧
      ∃ e : Module.Basis (Fin 0) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  obtain ⟨B, _⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  have hS : S = typeASetOfBasis B := by
    ext x; rw [mem_typeASetOfBasis_iff]
    constructor
    · intro hx
      have hx0 : x = 0 := by conv_lhs => rw [← B.sum_repr x]; simp
      exact absurd (hx0 ▸ hx) h0
    · rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i
  exact characterization_of_basis_eq hneg B hS

/-- Base-case characterization at rank `1`. -/
theorem typeACharacterization_one (hrank : Module.finrank ℤ M = 1) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = 1)
    (hgen : ∀ v : Fin 1 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = 2 ∧ (∀ H : Set M, IsHalfSystem S H → H.ncard = 1) ∧
      ∃ e : Module.Basis (Fin 1) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  have hS : S = typeASetOfBasis B := by
    ext x; rw [mem_typeASetOfBasis_iff]
    constructor
    · intro hx
      have hsum : x = B.repr x 0 • B 0 := by conv_lhs => rw [← B.sum_repr x]; simp
      rcases repr_cases_unit B hB hgen hx 0 with c0 | c0 | c0
      · rw [c0, zero_smul] at hsum; exact absurd (hsum ▸ hx) h0
      · rw [c0, one_smul] at hsum; exact Or.inl ⟨0, Or.inl hsum⟩
      · rw [c0, neg_one_smul] at hsum; exact Or.inl ⟨0, Or.inr hsum⟩
    · rintro (⟨i, rfl | rfl⟩ | ⟨i, j, hij, _⟩)
      · exact hB i
      · exact hneg (B i) (hB i)
      · exfalso; omega
  exact characterization_of_basis_eq hneg B hS

/-- Base-case characterization at rank `2`. -/
theorem typeACharacterization_two (hrank : Module.finrank ℤ M = 2) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = 2)
    (hcard : 6 ≤ S.ncard)
    (hgen : ∀ v : Fin 2 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = 6 ∧ (∀ H : Set M, IsHalfSystem S H → H.ncard = 3) ∧
      ∃ e : Module.Basis (Fin 2) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  by_cases hsub : B 0 - B 1 ∈ S
  · exact characterization_of_basis_eq hneg B (typeA_two_of_sub_mem B hB h0 hneg hgen hsub)
  · by_cases hadd : B 0 + B 1 ∈ S
    · let e := B.unitsSMul (fun i : Fin 2 ↦ if i = 0 then 1 else -1)
      have heS : ∀ i, e i ∈ S := basis_mem_of_unitsSMul B hB hneg _
      have hesub : e 0 - e 1 ∈ S := by
        simpa [e, Module.Basis.unitsSMul_apply, sub_neg_eq_add] using hadd
      exact characterization_of_basis_eq hneg e (typeA_two_of_sub_mem e heS h0 hneg hgen hesub)
    · exfalso
      have hssub : S ⊂ typeASetOfBasis B :=
        ⟨subset_typeASet_two B hB h0 hneg hgen hadd, fun h ↦
          hsub (h (sub_mem_typeASetOfBasis B (by decide : (0 : Fin 2) ≠ 1)))⟩
      have hlt := Set.ncard_lt_ncard hssub (finite_typeASetOfBasis B)
      rw [ncard_typeASetOfBasis B.linearIndependent] at hlt
      omega

/-- Base-case characterization at rank `3`. -/
theorem typeACharacterization_three (hrank : Module.finrank ℤ M = 3) {S : Set M}
    (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hspan : Module.finrank ℤ (Submodule.span ℤ S) = 3)
    (hcard : 12 ≤ S.ncard)
    (hgen : ∀ v : Fin 3 → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    S.ncard = 12 ∧ (∀ H : Set M, IsHalfSystem S H → H.ncard = 6) ∧
      ∃ e : Module.Basis (Fin 3) ℤ M, (∀ i, e i ∈ S) ∧ S = typeASetOfBasis e := by
  classical
  obtain ⟨B, hB⟩ := exists_basis_mem_of_hypotheses hrank hspan hgen
  obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ :=
    exists_two_subs_of_three B hB h0 hneg hcard hgen
  let σ : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
      invFun := fun k ↦ if k = a then 0 else if k = b then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun k ↦ by
        have hk : k = a ∨ k = b ∨ k = c := by
          fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        rcases hk with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm] }
  let B₁ : Module.Basis (Fin 3) ℤ M := B.reindex σ.symm
  have hB₁ : ∀ i, B₁ i ∈ S := fun i ↦ by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]; exact hB (σ i)
  have hB₁0 : B₁ 0 = B a := by simp [B₁, Module.Basis.reindex_apply, σ]
  have hB₁1 : B₁ 1 = B b := by simp [B₁, Module.Basis.reindex_apply, σ]
  have hB₁2 : B₁ 2 = B c := by simp [B₁, Module.Basis.reindex_apply, σ]
  let w : Fin 3 → ℤˣ := fun i ↦ match i with
    | 0 => 1
    | 1 => if B₁ 0 - B₁ 1 ∈ S then 1 else -1
    | 2 => if B₁ 0 - B₁ 2 ∈ S then 1 else -1
  let B₂ : Module.Basis (Fin 3) ℤ M := B₁.unitsSMul w
  have hB₂ : ∀ i, B₂ i ∈ S := basis_mem_of_unitsSMul B₁ hB₁ hneg w
  have h01 : B₂ 0 - B₂ 1 ∈ S := by
    by_cases hs : B₁ 0 - B₁ 1 ∈ S
    · simp [B₂, Module.Basis.unitsSMul_apply, w, hs]
    · have ha : B₁ 0 + B₁ 1 ∈ S := by
        rcases h1 with ha | hs'
        · simpa [hB₁0, hB₁1] using ha
        · exact absurd (by simpa [hB₁0, hB₁1] using hs') hs
      simpa [B₂, Module.Basis.unitsSMul_apply, w, hs, Units.smul_def, sub_neg_eq_add] using ha
  have h02 : B₂ 0 - B₂ 2 ∈ S := by
    by_cases hs : B₁ 0 - B₁ 2 ∈ S
    · simp [B₂, Module.Basis.unitsSMul_apply, w, hs]
    · have ha : B₁ 0 + B₁ 2 ∈ S := by
        rcases h2 with ha | hs'
        · simpa [hB₁0, hB₁2] using ha
        · exact absurd (by simpa [hB₁0, hB₁2] using hs') hs
      simpa [B₂, Module.Basis.unitsSMul_apply, w, hs, Units.smul_def, sub_neg_eq_add] using ha
  obtain ⟨e, heS⟩ := typeA_three_of_two_subs B₂ hB₂ h0 hneg hcard hgen h01 h02
  exact characterization_of_basis_eq hneg e heS

end SmallRankCases

section TwinSystemBound

variable {M : Type*} [AddCommGroup M]

/-- Under the generating hypothesis, `twinSet B S` is finite. -/
theorem twinSet_finite {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M) {S : Set M}
    (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (twinSet B S).Finite := by
  let f : twinSet B S → (Fin m → Set.Icc (-1 : ℤ) 1) := fun x i ↦
    ⟨(tailBasis B).repr x.1 i, by
      have hxS : (x.1 : M) ∈ S := ((mem_twinSet_iff B S x.1).mp x.2).1
      have hrep : (tailBasis B).repr x.1 i = B.repr (x.1 : M) i.succ := by
        rw [← tailProj_coe_submodTail B x.1, repr_tailProj]
        simp [tailProj_coe_submodTail]
      rw [hrep]
      exact abs_le.mp (abs_repr_le_one B hB hgen hxS i.succ)⟩
  have hfinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext ((tailBasis B).repr.injective
      (Finsupp.ext fun i ↦ congrArg Subtype.val (congrFun hxy i)))
  have hfin : Finite (Fin m → Set.Icc (-1 : ℤ) 1) :=
    @Pi.finite _ _ (Finite.of_fintype (Fin m)) (fun _ ↦ (Set.finite_Icc (-1 : ℤ) 1).to_subtype)
  exact Set.finite_coe_iff.mp (@Finite.of_injective _ _ hfin f hfinj)

private noncomputable def replaceBasisVec {m : ℕ} {N : Type*} [AddCommGroup N]
    (b : Module.Basis (Fin m) ℤ N) (i₀ : Fin m) (x₀ : N) (hx₀ : b.repr x₀ i₀ = 1) :
    Module.Basis (Fin m) ℤ N :=
  let d : N := x₀ - b i₀
  have hd : b.repr d i₀ = 0 := by simp [d, hx₀]
  let φ : N →ₗ[ℤ] N :=
    { toFun := fun y ↦ y + b.repr y i₀ • d
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun c y ↦ by
        simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, mul_smul] }
  let ψ : N →ₗ[ℤ] N :=
    { toFun := fun y ↦ y - b.repr y i₀ • d
      map_add' := fun y₁ y₂ ↦ by simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul]; abel
      map_smul' := fun c y ↦ by
        simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_sub, mul_smul] }
  have hφ_repr : ∀ y, b.repr (φ y) i₀ = b.repr y i₀ := fun y ↦ by simp [φ, hd]
  have hψ_repr : ∀ y, b.repr (ψ y) i₀ = b.repr y i₀ := fun y ↦ by simp [ψ, hd]
  have hψφ : ψ.comp φ = LinearMap.id := by
    ext y; change ψ (φ y) = y; dsimp [ψ]; rw [hφ_repr]; dsimp [φ]; exact add_sub_cancel_right _ _
  have hφψ : φ.comp ψ = LinearMap.id := by
    ext y; change φ (ψ y) = y; dsimp [φ]; rw [hψ_repr]; dsimp [ψ]; exact sub_add_cancel _ _
  b.map (LinearEquiv.ofLinearMap φ ψ hφψ hψφ)

private theorem replaceBasisVec_self {m : ℕ} {N : Type*} [AddCommGroup N]
    (b : Module.Basis (Fin m) ℤ N) (i₀ : Fin m) (x₀ : N) (hx₀ : b.repr x₀ i₀ = 1) :
    replaceBasisVec b i₀ x₀ hx₀ i₀ = x₀ := by
  simp [replaceBasisVec]

private theorem replaceBasisVec_of_ne {m : ℕ} {N : Type*} [AddCommGroup N]
    (b : Module.Basis (Fin m) ℤ N) (i₀ : Fin m) (x₀ : N) (hx₀ : b.repr x₀ i₀ = 1)
    {k : Fin m} (hk : k ≠ i₀) :
    replaceBasisVec b i₀ x₀ hx₀ k = b k := by
  simp [replaceBasisVec, hk.symm]

private theorem replaceBasisVec_repr_of_eq_zero {m : ℕ} {N : Type*} [AddCommGroup N]
    (b : Module.Basis (Fin m) ℤ N) (i₀ : Fin m) (x₀ : N) (hx₀ : b.repr x₀ i₀ = 1)
    {y : N} (hy : b.repr y i₀ = 0) :
    (replaceBasisVec b i₀ x₀ hx₀).repr y = b.repr y := by
  dsimp [replaceBasisVec]
  rw [Module.Basis.map_repr]
  simp [hy]

private theorem exists_basis_extending_of_laminar {m : ℕ} {N : Type*} [AddCommGroup N] :
    ∀ (k : ℕ) (T : Finset N) (b : Module.Basis (Fin m) ℤ N),
      T.card = k →
      (∀ x ∈ T, x ≠ 0) →
      (∀ x ∈ T, ∀ i : Fin m, b.repr x i = 0 ∨ b.repr x i = 1) →
      (∀ i j : Fin m, i ≠ j →
        ¬ (∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
          (b.repr x i = 1 ∧ b.repr x j = 1) ∧
          (b.repr y i = 0 ∧ b.repr y j = 1) ∧
          (b.repr z i = 1 ∧ b.repr z j = 0))) →
      ∃ b' : Module.Basis (Fin m) ℤ N,
        (∀ x ∈ T, ∃ i : Fin m, b' i = x) ∧
        (∀ i : Fin m, (∀ x ∈ T, b.repr x i = 0) → b' i = b i) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T b hcard hnz h01 hnoTriple
    by_cases hT : T = ∅
    · refine ⟨b, fun x hx ↦ absurd (hT ▸ hx) (Finset.notMem_empty x), fun _ _ ↦ rfl⟩
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
      let C : Fin m → Finset N := fun i ↦ T.filter (fun x ↦ b.repr x i = 1)
      let I : Finset (Fin m) := Finset.univ.filter (fun i ↦ (C i).Nonempty)
      have hIne : I.Nonempty := by
        obtain ⟨x₁, hx₁⟩ := hTne
        have hrepr : b.repr x₁ ≠ 0 := fun h0 ↦
          hnz x₁ hx₁ (b.repr.injective (h0.trans (map_zero b.repr).symm))
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, b.repr x₁ i₁ ≠ 0 := by
          by_contra h; push Not at h; exact hrepr (Finsupp.ext h)
        exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, (h01 x₁ hx₁ i₁).resolve_left hi₁⟩⟩⟩⟩
      obtain ⟨i₀, hi₀I, hi₀min⟩ := Finset.exists_min_image I (fun i ↦ (C i).card) hIne
      have hi₀ne : (C i₀).Nonempty := (Finset.mem_filter.mp hi₀I).2
      have hcard1 : (C i₀).card = 1 := by
        by_contra hne1
        have hpos : 0 < (C i₀).card := Finset.card_pos.mpr hi₀ne
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (C i₀).card)
        obtain ⟨j, hj⟩ : ∃ j : Fin m, b.repr u j ≠ b.repr v j := by
          by_contra h; push Not at h; exact huv (b.repr.injective (Finsupp.ext h))
        obtain ⟨huT, hui₀⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvT, hvi₀⟩ := Finset.mem_filter.mp hv
        have hij : i₀ ≠ j := fun h ↦ hj (h ▸ hui₀.trans hvi₀.symm)
        have hcontra : ∀ {a c : N}, a ∈ C i₀ → c ∈ C i₀ →
            b.repr a j = 1 → b.repr c j = 0 → False := by
          intro a c ha hc haj hcj
          obtain ⟨haT, hai₀⟩ := Finset.mem_filter.mp ha
          obtain ⟨hcT, hci₀⟩ := Finset.mem_filter.mp hc
          have hjI : j ∈ I := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨a, Finset.mem_filter.mpr ⟨haT, haj⟩⟩⟩
          have hnsub : ¬ C j ⊆ C i₀ := fun hsub ↦ by
            have heq := Finset.eq_of_subset_of_card_le hsub (hi₀min j hjI)
            have hcCj : c ∈ C j := by rw [heq]; exact hc
            have hc1 : b.repr c j = 1 := (Finset.mem_filter.mp hcCj).2
            omega
          obtain ⟨w, hwCj, hwCi₀⟩ := Finset.not_subset.mp hnsub
          obtain ⟨hwT, hwj⟩ := Finset.mem_filter.mp hwCj
          have hwi₀ : b.repr w i₀ = 0 :=
            (h01 w hwT i₀).resolve_right (fun h ↦ hwCi₀ (Finset.mem_filter.mpr ⟨hwT, h⟩))
          exact hnoTriple i₀ j hij ⟨a, haT, w, hwT, c, hcT, ⟨hai₀, haj⟩, ⟨hwi₀, hwj⟩, ⟨hci₀, hcj⟩⟩
        rcases h01 u huT j with hu0 | hu1 <;> rcases h01 v hvT j with hv0 | hv1
        · exact hj (hu0.trans hv0.symm)
        · exact hcontra hv hu hv1 hu0
        · exact hcontra hu hv hu1 hv0
        · exact hj (hu1.trans hv1.symm)
      obtain ⟨x₀, hx₀C⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨hx₀T, hx₀i₀⟩ := Finset.mem_filter.mp (hx₀C ▸ Finset.mem_singleton_self x₀)
      have hT_erase_zero : ∀ y ∈ T.erase x₀, b.repr y i₀ = 0 := fun y hy ↦ by
        rw [Finset.mem_erase] at hy
        have hny : y ∉ C i₀ := by rw [hx₀C, Finset.mem_singleton]; exact hy.1
        exact (h01 y hy.2 i₀).resolve_right (fun h ↦ hny (Finset.mem_filter.mpr ⟨hy.2, h⟩))
      let b'' := replaceBasisVec b i₀ x₀ hx₀i₀
      have hrepr_erase : ∀ y ∈ T.erase x₀, b''.repr y = b.repr y := fun y hy ↦
        replaceBasisVec_repr_of_eq_zero b i₀ x₀ hx₀i₀ (hT_erase_zero y hy)
      have hcard_lt : (T.erase x₀).card < k := hcard ▸ Finset.card_erase_lt_of_mem hx₀T
      obtain ⟨b', hb'1, hb'2⟩ := ih (T.erase x₀).card hcard_lt (T.erase x₀) b'' rfl
        (fun y hy ↦ hnz y (Finset.erase_subset _ _ hy))
        (fun y hy i ↦ by rw [hrepr_erase y hy]; exact h01 y (Finset.erase_subset _ _ hy) i)
        (fun i j hij ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx⟩ ↦ by
          rw [hrepr_erase x hx] at hxy; rw [hrepr_erase y hy] at hyz; rw [hrepr_erase z hz] at hzx
          exact hnoTriple i j hij ⟨x, Finset.erase_subset _ _ hx,
            y, Finset.erase_subset _ _ hy, z, Finset.erase_subset _ _ hz, hxy, hyz, hzx⟩)
      have hb'i₀ : b' i₀ = x₀ := by
        rw [hb'2 i₀ fun y hy ↦ (hrepr_erase y hy).symm ▸ hT_erase_zero y hy]
        exact replaceBasisVec_self b i₀ x₀ hx₀i₀
      refine ⟨b', fun x hx ↦ ?_, fun i hi ↦ ?_⟩
      · by_cases hxx₀ : x = x₀
        · exact ⟨i₀, hxx₀ ▸ hb'i₀⟩
        · exact hb'1 x (Finset.mem_erase.mpr ⟨hxx₀, hx⟩)
      · have hii₀ : i ≠ i₀ := fun heq ↦ by
          have h0' := hi x₀ hx₀T; rw [heq, hx₀i₀] at h0'; omega
        rw [hb'2 i fun y hy ↦ (hrepr_erase y hy).symm ▸ hi y (Finset.erase_subset _ _ hy)]
        exact replaceBasisVec_of_ne b i₀ x₀ hx₀i₀ hii₀

/-- Any twin system `twinSet B S` extends to a `ℤ`-basis of `submodTail B`. -/
theorem exists_tailBasis_extending_twinSet {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    ∃ b : Module.Basis (Fin m) ℤ (submodTail B),
      ∀ x ∈ twinSet B S, ∃ i : Fin m, b i = x := by
  classical
  have hfin := twinSet_finite B hB hgen
  let T : Finset (submodTail B) := hfin.toFinset
  have htwin_repr : ∀ (x : submodTail B) (i : Fin m),
      (tailBasis B).repr x i = B.repr (x : M) i.succ := fun x i ↦ by
    rw [← tailProj_coe_submodTail B x, repr_tailProj]
    simp [tailProj_coe_submodTail]
  have hcoord_same : ∀ {x y : submodTail B} (i : Fin m),
      x ∈ twinSet B S → y ∈ twinSet B S →
      (tailBasis B).repr x i ≠ 0 → (tailBasis B).repr y i ≠ 0 →
      (tailBasis B).repr x i = (tailBasis B).repr y i := by
    intro x y i hx hy hxi hyi
    have hx' := (mem_twinSet_iff B S x).mp hx
    have hy' := (mem_twinSet_iff B S y).mp hy
    have hx0 : B.repr (x : M) 0 = 0 := (mem_submodTail_iff B _).mp x.2
    have hy0 : B.repr (y : M) 0 = 0 := (mem_submodTail_iff B _).mp y.2
    have hx_0 : B.repr (B 0 + (x : M)) 0 = 1 := by simp [hx0]
    have hy_0 : B.repr (B 0 + (y : M)) 0 = 1 := by simp [hy0]
    have hx_i : B.repr (B 0 + (x : M)) i.succ = (tailBasis B).repr x i := by
      simp [Fin.succ_ne_zero i, htwin_repr x i]
    have hy_i : B.repr (B 0 + (y : M)) i.succ = (tailBasis B).repr y i := by
      simp [Fin.succ_ne_zero i, htwin_repr y i]
    have hpair := eq_or_eq_neg_on_pair_of_ne_zero B hB hgen hx'.2 hy'.2
      (Fin.succ_ne_zero i).symm (by rw [hx_0]; decide) (by rw [hx_i]; exact hxi)
      (by rw [hy_0]; decide) (by rw [hy_i]; exact hyi)
    rw [hx_0, hy_0, hx_i, hy_i] at hpair
    rcases hpair with ⟨_, h⟩ | ⟨hbad, _⟩
    · exact h
    · omega
  let w : Fin m → ℤˣ := fun i ↦
    if ∃ x ∈ twinSet B S, (tailBasis B).repr x i = -1 then -1 else 1
  let b : Module.Basis (Fin m) ℤ (submodTail B) := (tailBasis B).unitsSMul w
  have hb01 : ∀ x ∈ T, ∀ i : Fin m, b.repr x i = 0 ∨ b.repr x i = 1 := by
    intro x hx i
    have hxt : x ∈ twinSet B S := hfin.mem_toFinset.mp hx
    have hxS : (x : M) ∈ S := ((mem_twinSet_iff B S x).mp hxt).1
    have hle : |(tailBasis B).repr x i| ≤ 1 := by
      rw [htwin_repr]; exact abs_repr_le_one B hB hgen hxS i.succ
    rw [Module.Basis.repr_unitsSMul]
    rcases eq_zero_or_one_or_neg_one hle with h0' | h1' | hn'
    · left; simp [h0']
    · right
      have hw : w i = 1 := by
        dsimp [w]
        split_ifs with hex
        · obtain ⟨y, hy, hy1⟩ := hex
          have heq := hcoord_same i hxt hy (by rw [h1']; decide) (by rw [hy1]; decide)
          omega
        · rfl
      simp [hw, h1']
    · right
      have hw : w i = -1 := by
        dsimp [w]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨x, hxt, hn'⟩ h
      simp [hw, hn']
  let w' : Fin (m + 1) → ℤˣ := Fin.cases 1 w
  let B' : Module.Basis (Fin (m + 1)) ℤ M := B.unitsSMul w'
  have hB' : ∀ k, B' k ∈ S := basis_mem_of_unitsSMul B hB hneg w'
  have hB'0 : B'.repr (B 0) 0 = 1 := by simp [B', w', Module.Basis.repr_unitsSMul]
  have hB'0_succ : ∀ i : Fin m, B'.repr (B 0) i.succ = 0 := fun i ↦ by
    simp [B', w', Module.Basis.repr_unitsSMul, Fin.succ_ne_zero]
  have hB'x_0 : ∀ x : submodTail B, B'.repr (x : M) 0 = 0 := fun x ↦ by
    simp [B', w', Module.Basis.repr_unitsSMul, (mem_submodTail_iff B _).mp x.2]
  have hB'x_succ : ∀ (x : submodTail B) (i : Fin m),
      B'.repr (x : M) i.succ = b.repr x i := fun x i ↦ by
    simp [B', b, w', Module.Basis.repr_unitsSMul, htwin_repr]
  have hnoTriple : ∀ i j : Fin m, i ≠ j →
      ¬ (∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T,
        (b.repr x i = 1 ∧ b.repr x j = 1) ∧
        (b.repr y i = 0 ∧ b.repr y j = 1) ∧
        (b.repr z i = 1 ∧ b.repr z j = 0)) := by
    intro i j hij ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx⟩
    have hxS := (mem_twinSet_iff B S x).mp (hfin.mem_toFinset.mp hx)
    have hyS := (mem_twinSet_iff B S y).mp (hfin.mem_toFinset.mp hy)
    have hzS := (mem_twinSet_iff B S z).mp (hfin.mem_toFinset.mp hz)
    let rowFn : Fin 3 → Fin (m + 1) := fun a ↦ match a with
      | 0 => 0 | 1 => i.succ | 2 => j.succ
    let row : Fin 3 ↪ Fin (m + 1) := ⟨rowFn, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [rowFn] at hab
      · rfl
      · exact absurd hab (Fin.succ_ne_zero i).symm
      · exact absurd hab (Fin.succ_ne_zero j).symm
      · exact absurd hab (Fin.succ_ne_zero i)
      · rfl
      · exact absurd (Fin.succ_inj.mp hab) hij
      · exact absurd hab (Fin.succ_ne_zero j)
      · exact absurd (Fin.succ_inj.mp hab) hij.symm
      · rfl⟩
    let col : Fin 3 → M := fun a ↦ match a with
      | 0 => (x : M) | 1 => B 0 + (y : M) | 2 => B 0 + (z : M)
    have hr0 : row 0 = 0 := rfl
    have hr1 : row 1 = i.succ := rfl
    have hr2 : row 2 = j.succ := rfl
    have hc0 : col 0 = (x : M) := rfl
    have hc1 : col 1 = B 0 + (y : M) := rfl
    have hc2 : col 2 = B 0 + (z : M) := rfl
    have hminor : |charMinor B' row col| ≤ 1 :=
      abs_charMinor_le_one B' hB' hgen row (fun a ↦ by
        fin_cases a <;> [exact hxS.1; exact hyS.2; exact hzS.2])
    rw [charMinor_def, Matrix.det_fin_three] at hminor
    simp only [Matrix.of_apply, hr0, hr1, hr2, hc0, hc1, hc2, map_add,
      Finsupp.coe_add, Pi.add_apply, hB'0, hB'0_succ, hB'x_0, hB'x_succ,
      hxy.1, hxy.2, hyz.1, hyz.2, hzx.1, hzx.2] at hminor
    norm_num at hminor
  have hnz : ∀ x ∈ T, x ≠ 0 := fun x hx hx0 ↦
    h0 (by simpa [hx0] using ((mem_twinSet_iff B S x).mp (hfin.mem_toFinset.mp hx)).1)
  obtain ⟨b', hb', _⟩ := exists_basis_extending_of_laminar T.card T b rfl hnz hb01 hnoTriple
  exact ⟨b', fun x hx ↦ hb' x (hfin.mem_toFinset.mpr hx)⟩

/-- Any twin system `twinSet B S` is `ℤ`-linearly independent inside `submodTail B`. -/
theorem twinSet_linearIndependent {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    LinearIndependent ℤ (fun x : twinSet B S ↦ (x : submodTail B)) := by
  classical
  obtain ⟨b, hb⟩ := exists_tailBasis_extending_twinSet B h0 hneg hB hgen
  let ι : twinSet B S → Fin m := fun x ↦ Classical.choose (hb x.1 x.2)
  have hι_spec : ∀ x : twinSet B S, b (ι x) = x.1 := fun x ↦ Classical.choose_spec (hb x.1 x.2)
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    Subtype.ext (by rw [← hι_spec x, ← hι_spec y, hxy])
  have hcomp : (fun x : twinSet B S ↦ (x : submodTail B)) = b ∘ ι := funext fun x ↦ (hι_spec x).symm
  rw [hcomp]
  exact b.linearIndependent.comp ι hι_inj

/-- Any twin system `twinSet B S` is finite and has cardinality at most `m`. -/
theorem twinSet_ncard_le {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (twinSet B S).Finite ∧ (twinSet B S).ncard ≤ m := by
  have hfin := twinSet_finite B hB hgen
  obtain ⟨b, hb⟩ := exists_tailBasis_extending_twinSet B h0 hneg hB hgen
  have hle : (twinSet B S).ncard ≤ (Set.range b).ncard :=
    Set.ncard_le_ncard (fun x hx ↦ hb x hx) (Set.finite_range b)
  rw [Set.ncard_range_of_injective b.injective, Nat.card_fin] at hle
  exact ⟨hfin, hle⟩

/-- Cardinality bound `(twinSet B S).ncard ≤ m`. -/
theorem ncard_twinSet_le {m : ℕ} (B : Module.Basis (Fin (m + 1)) ℤ M)
    {S : Set M} (h0 : (0 : M) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hB : ∀ i, B i ∈ S)
    (hgen : ∀ v : Fin (m + 1) → M, (∀ i, v i ∈ S) → LinearIndependent ℤ v →
      Submodule.span ℤ (Set.range v) = ⊤) :
    (twinSet B S).ncard ≤ m :=
  (twinSet_ncard_le B h0 hneg hB hgen).2

end TwinSystemBound

end Papers.arxiv_2307_00512
