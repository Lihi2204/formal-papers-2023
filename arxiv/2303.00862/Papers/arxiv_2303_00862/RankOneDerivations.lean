module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Jesús Calderón Martín, Amir
   Fernández Ouaridi, Ivan Kaygorodov, "Non-degenerate evolution algebras", arXiv:2303.00862,
   https://arxiv.org/abs/2303.00862, DOI: https://doi.org/10.1016/j.jpaa.2023.107594. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_00862/README.md.
-/

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2303_00862.Basic
public import Papers.arxiv_2303_00862.RankOneModels
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Derivation Lie Algebras of the Canonical Rank-One Models `E_n` and `I_n`

Formalization of the matrix characterizations, singularity, dimension formulas, and
characteristic-`2` counterexamples for the derivation Lie algebras `Der(E_n)` and `Der(I_n)` from
Calderón Martín, Fernández Ouaridi, and Kaygorodov, *Non-degenerate evolution algebras*
(`arXiv:2303.00862v1`), proved under standard Lean axioms.

## Main declarations

- **Derivation matrices**: `derMatrix`, `derMatrix_def`, `derMatrix_apply`
- **Derivations of `E_n`**: `IsEAlgDerMatrix`, `isEAlgDerMatrix_def`, `isEAlgDerMatrix_iff`,
  `mem_derivationLieAlgebra_matEAlg_iff`, `det_derivation_matEAlg_eq_zero`,
  `finrank_derivationLieAlgebra_matEAlg`, `deren_char_two_counterexample`
- **Derivations of `I_n`**: `IsIAlgDerMatrix`, `isIAlgDerMatrix_def`, `isIAlgDerMatrix_iff`,
  `mem_derivationLieAlgebra_matIAlg_iff`, `det_derivation_matIAlg_eq_zero`,
  `finrank_derivationLieAlgebra_matIAlg`, `derin_char_two_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2303.00862v1`):
  - `\label{deren}` (lines 1680–1701) and singularity (line 1730): `IsEAlgDerMatrix`,
    `mem_derivationLieAlgebra_matEAlg_iff`, `det_derivation_matEAlg_eq_zero`,
    `finrank_derivationLieAlgebra_matEAlg`.
  - `\label{derin}` (lines 1705–1728) and singularity (line 1730): `IsIAlgDerMatrix`,
    `mem_derivationLieAlgebra_matIAlg_iff`, `det_derivation_matIAlg_eq_zero`,
    `finrank_derivationLieAlgebra_matIAlg`.

## Formalization Notes

- In `arXiv:2303.00862v1`, Section 1 (line 176) assumes only that the ground field `𝔽` is
  algebraically closed, and Section 5 assumes characteristic `≠ 2` at line 1649. Over fields of
  characteristic `2`, the derivation identity `D(eᵢ²) = 2 D(eᵢ) eᵢ` vanishes on the right-hand
  side, admitting diagonal derivations that violate the matrix descriptions and dimension formulas
  (`deren_char_two_counterexample` for `E₂` and `derin_char_two_counterexample` for `I₃`).
  The positive results are formalized under the sharp hypothesis `ringChar F ≠ 2`.
-/

public section

namespace Papers.arxiv_2303_00862

private theorem cancel_iRoot_mul_der {R : Type*} [CommRing R] {iRoot u v : R}
    (hi : iRoot ^ 2 = -1) (h : iRoot * u = iRoot * v) : u = v := by
  calc u = -((iRoot ^ 2) * u) := by rw [hi]; ring
    _ = -(iRoot * (iRoot * v)) := by rw [← h]; ring
    _ = -((iRoot ^ 2) * v) := by ring
    _ = v := by rw [hi]; ring

private theorem two_ne_zero_of_ringChar_ne_two_der {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦
  hchar <| neg_one_eq_one_iff.mp <|
    eq_of_sub_eq_zero (by rw [show (-1 : F) - 1 = -(2 : F) by ring, h2, neg_zero])

private theorem two_eq_zero_of_ringChar_eq_two_der {F : Type*} [Ring F] [Nontrivial F]
    (hchar : ringChar F = 2) : (2 : F) = 0 := by
  have h1 : (-1 : F) = 1 := neg_one_eq_one_iff.mpr hchar
  calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := by conv_lhs => lhs; rw [← h1]
    _ = 0 := neg_add_cancel 1

/-! ### Derivation Lie algebras of `E_n` and `I_n` -/

section Derivations

/-- Matrix of a linear endomorphism `D : Module.End F (colOfMatrix M)` in the standard natural
basis `colStdBasis M`, whose `j`-th column stores the coordinates of `D (colStdBasis M j)`. -/
noncomputable def derMatrix {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) : Matrix ι ι F :=
  LinearMap.toMatrix (colStdBasis M) (colStdBasis M) D

theorem derMatrix_def {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) :
    derMatrix D = LinearMap.toMatrix (colStdBasis M) (colStdBasis M) D := (rfl)

@[simp, grind =] theorem derMatrix_apply {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) (i j : ι) :
    derMatrix D i j = D (colStdBasis M j) i := by
  simp [derMatrix_def, LinearMap.toMatrix_apply]

private theorem mem_derivationLieAlgebra_colOfMatrix_iff_basis {ι F : Type*} [Fintype ι]
    [CommRing F] {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) :
    D ∈ TauCeti.derivationLieAlgebra F (colOfMatrix M) ↔
      ∀ p q : ι, D (colStdBasis M p * colStdBasis M q) =
        D (colStdBasis M p) * colStdBasis M q + colStdBasis M p * D (colStdBasis M q) := by
  rw [TauCeti.mem_derivationLieAlgebra]
  refine ⟨fun h p q ↦ h _ _, fun h x y ↦ ?_⟩; let b := colStdBasis M
  rw [colOfMatrix_mul_eq_sum_basis x y, map_sum]
  conv_rhs => rw [(b.sum_repr x).symm, (b.sum_repr y).symm]
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [map_smul, map_smul, map_smul, h p q, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]

private theorem colOfMatrix_der_rhs_apply {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F]
    {M : Matrix ι ι F} (D : Module.End F (colOfMatrix M)) (p q k : ι) :
    (D (colStdBasis M p) * colStdBasis M q + colStdBasis M p * D (colStdBasis M q)) k =
      derMatrix D q p * M k q + derMatrix D p q * M k p := by
  rw [colOfMatrix_add_apply, colOfMatrix_mul_apply, colOfMatrix_mul_apply]
  have h1 : ∑ r : ι, M k r * (D (colStdBasis M p) r * colStdBasis M q r) =
      derMatrix D q p * M k q := by
    rw [Finset.sum_eq_single q]
    · simp [colStdBasis_apply, derMatrix_apply, mul_comm]
    · intro r _ hrq; simp [colStdBasis_apply, hrq]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  have h2 : ∑ r : ι, M k r * (colStdBasis M p r * D (colStdBasis M q) r) =
      derMatrix D p q * M k p := by
    rw [Finset.sum_eq_single p]
    · simp [colStdBasis_apply, derMatrix_apply, mul_comm]
    · intro r _ hrp; simp [colStdBasis_apply, hrp]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  rw [h1, h2]

/-- Matrix predicate characterizing derivations of `matEAlg F n`: row `0` and column `0` vanish,
and `D` is skew-symmetric (`Dᵀ = -D`). -/
def IsEAlgDerMatrix (F : Type*) [Neg F] [Zero F] (n : ℕ) (D : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i : Fin n, i.val = 0 → ∀ j : Fin n, D i j = 0 ∧ D j i = 0) ∧ D.transpose = -D

theorem isEAlgDerMatrix_def (F : Type*) [Neg F] [Zero F] (n : ℕ) (D : Matrix (Fin n) (Fin n) F) :
    IsEAlgDerMatrix F n D =
      ((∀ i : Fin n, i.val = 0 → ∀ j : Fin n, D i j = 0 ∧ D j i = 0) ∧ D.transpose = -D) := (rfl)

@[simp, grind =] theorem isEAlgDerMatrix_iff {F : Type*} [Neg F] [Zero F] {n : ℕ}
    {D : Matrix (Fin n) (Fin n) F} : IsEAlgDerMatrix F n D ↔
      (∀ i : Fin n, i.val = 0 → ∀ j : Fin n, D i j = 0 ∧ D j i = 0) ∧ D.transpose = -D :=
  (Iff.rfl)

/-- Over a field `F` of characteristic `≠ 2`, `D` is a derivation of `matEAlg F n` if and only if
`derMatrix D` satisfies `IsEAlgDerMatrix F n`. -/
theorem mem_derivationLieAlgebra_matEAlg_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (D : Module.End F (matEAlg F n)) :
    D ∈ TauCeti.derivationLieAlgebra F (matEAlg F n) ↔ IsEAlgDerMatrix F n (derMatrix D) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two_der hchar
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_basis, isEAlgDerMatrix_iff]
  constructor
  · intro hder
    by_cases hn : 0 < n
    · let i0 : Fin n := ⟨0, hn⟩
      have hoff (p q : Fin n) (hpq : p ≠ q) : derMatrix D q p = -derMatrix D p q := by
        have h := congrFun (hder p q) i0
        rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply,
          colOfMatrix_der_rhs_apply] at h
        simp only [i0, eAlgMatrix_apply, ↓reduceIte, mul_one] at h; linear_combination -h
      have hsq_eq (j k : Fin n) :
          derMatrix D k i0 = (if k.val = 0 then 2 * derMatrix D j j else 0) := by
        have h := congrFun (hder j j) k
        rw [colStdBasis_mul_self_matEAlg hn j, colOfMatrix_der_rhs_apply, ← derMatrix_apply] at h
        by_cases hk : k.val = 0
        · simp only [eAlgMatrix_apply, hk, ↓reduceIte] at h ⊢; linear_combination h
        · simpa [eAlgMatrix_apply, hk] using h
      have hdiag_eq (j : Fin n) : derMatrix D j j = derMatrix D i0 i0 := by
        have h1 := hsq_eq j i0; have h2' := hsq_eq i0 i0; simp only [i0, ↓reduceIte] at h1 h2'
        exact mul_left_cancel₀ h2 (h1.symm.trans h2')
      have h00 : derMatrix D i0 i0 = 0 := by
        have h := hsq_eq i0 i0; simp only [i0, ↓reduceIte] at h
        dsimp [i0] at h ⊢; linear_combination -h
      have hdiag0 (j : Fin n) : derMatrix D j j = 0 := (hdiag_eq j).trans h00
      have hcol0 (k : Fin n) : derMatrix D k i0 = 0 := by
        rw [hsq_eq i0 k, h00, mul_zero, ite_self]
      have hrow0 (j : Fin n) : derMatrix D i0 j = 0 :=
        if hj : j = i0 then hj ▸ h00 else by rw [hoff j i0 hj, hcol0 j, neg_zero]
      refine ⟨fun i hi j ↦ ?_, ?_⟩
      · have hi_eq : i = i0 := Fin.ext hi; subst hi_eq; exact ⟨hrow0 j, hcol0 j⟩
      · ext p q; rw [Matrix.transpose_apply, Matrix.neg_apply]
        by_cases hpq : p = q
        · subst hpq; rw [hdiag0 p, neg_zero]
        · exact hoff p q hpq
    · refine ⟨fun i _ ↦ Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hn) i), ?_⟩
      ext i; exact Fin.elim0 (Fin.cast (Nat.eq_zero_of_not_pos hn) i)
  · rintro ⟨h0, hskew⟩ p q
    have hdiag0 (j : Fin n) : derMatrix D j j = 0 := by
      have h := congrArg (fun N ↦ N j j) hskew; rw [Matrix.transpose_apply, Matrix.neg_apply] at h
      exact mul_left_cancel₀ h2 (by linear_combination h)
    funext k; rw [colOfMatrix_der_rhs_apply]
    by_cases hpq : p = q
    · subst hpq; have hn : 0 < n := p.pos
      rw [colStdBasis_mul_self_matEAlg hn p, ← derMatrix_apply, (h0 ⟨0, hn⟩ rfl k).2,
        hdiag0 p, zero_mul, add_zero]
    · rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply]
      have hqp : derMatrix D q p = -derMatrix D p q := by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun N ↦ N p q) hskew
      rw [hqp]; by_cases hk : k.val = 0 <;> simp [eAlgMatrix_apply, hk]

/-- Every derivation of `matEAlg F n` (`1 ≤ n`, `ringChar F ≠ 2`) is singular. -/
theorem det_derivation_matEAlg_eq_zero {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (hn : 1 ≤ n) (D : TauCeti.derivationLieAlgebra F (matEAlg F n)) :
    (derMatrix D.1).det = 0 ∧ LinearMap.det D.1 = 0 := by
  have hM := (mem_derivationLieAlgebra_matEAlg_iff hchar D.1).mp D.2
  have hdet0 : (derMatrix D.1).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, hn⟩ fun j ↦ (hM.1 ⟨0, hn⟩ rfl j).1
  exact ⟨hdet0, by rw [← LinearMap.det_toMatrix (colStdBasis (eAlgMatrix F n)), ← derMatrix_def,
    hdet0]⟩

private abbrev StrictPairs (m : ℕ) : Type := {q : Fin m × Fin m // q.1 < q.2}

private theorem two_mul_card_strictPairs :
    ∀ m : ℕ, 2 * Fintype.card (StrictPairs m) = m * (m - 1)
  | 0 => by have : IsEmpty (StrictPairs 0) := ⟨fun q ↦ Fin.elim0 q.1.1⟩; simp
  | k + 1 => by
      let equivStep : StrictPairs (k + 1) ≃ StrictPairs k ⊕ Fin k :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
            if hb : b = Fin.last k then
              Sum.inr ⟨a.val, by have := Fin.val_lt_last (hab.ne.trans_eq hb); omega⟩
            else
              have hb_lt : b.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
                (fun hv ↦ hb (Fin.ext hv))
              Sum.inl ⟨(⟨a.val, Nat.lt_trans hab hb_lt⟩, ⟨b.val, hb_lt⟩), hab⟩
          invFun := Sum.elim (fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(Fin.castSucc a, Fin.castSucc b), hab⟩)
            (fun a ↦ ⟨(Fin.castSucc a, Fin.last k), a.isLt⟩)
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by by_cases hb : b = Fin.last k <;> simp [hb]
          right_inv := fun x ↦ by
            rcases x with ⟨⟨a, b⟩, hab⟩ | a
            · simp [show Fin.castSucc b ≠ Fin.last k from
                fun h ↦ Nat.ne_of_lt b.isLt (congrArg Fin.val h)]
            · simp }
      rw [Fintype.card_congr equivStep, Fintype.card_sum, Fintype.card_fin, mul_add,
        two_mul_card_strictPairs k]
      rcases k with _ | l
      · simp
      · simp only [Nat.add_sub_cancel]; ring

private abbrev UpperOffDiag (n : ℕ) : Type :=
  {p : Fin n × Fin n // 1 ≤ p.1.val ∧ p.1 < p.2}

private theorem card_upperOffDiag (n : ℕ) :
    Fintype.card (UpperOffDiag n) = (n - 1) * (n - 2) / 2 := by
  rcases n with _ | m
  · have : IsEmpty (UpperOffDiag 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩; simp
  · let e : UpperOffDiag (m + 1) ≃ StrictPairs m :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
          have hi : 1 ≤ i.val := h.1; have hij : i.val < j.val := h.2
          ⟨(⟨i.val - 1, by have := i.isLt; omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), by
            change i.val - 1 < j.val - 1; omega⟩
        invFun := fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨(a.succ, b.succ), ⟨by simp, Nat.succ_lt_succ hab⟩⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
          have hi : 1 ≤ i.val := h.1; have hij : i.val < j.val := h.2
          exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
        right_inv := fun ⟨⟨a, b⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp) (by simp)) }
    rw [Fintype.card_congr e]; symm; refine Nat.div_eq_of_eq_mul_right (by decide) ?_
    simpa [Nat.add_sub_cancel] using (two_mul_card_strictPairs m).symm

private def buildEDerMat {F : Type*} [Neg F] [Zero F] {n : ℕ}
    (c : UpperOffDiag n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h1 : 1 ≤ i.val ∧ i < j then c ⟨(i, j), h1⟩
    else if h2 : 1 ≤ j.val ∧ j < i then -c ⟨(j, i), h2⟩
    else 0

/-- Over a field `F` of characteristic `≠ 2`, the dimension of the derivation Lie algebra of
`matEAlg F n` is `(n - 1) * (n - 2) / 2`. -/
theorem finrank_derivationLieAlgebra_matEAlg {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (n : ℕ) : Module.finrank F (TauCeti.derivationLieAlgebra F (matEAlg F n)) =
      (n - 1) * (n - 2) / 2 := by
  let b := colStdBasis (eAlgMatrix F n)
  have hskew_cell (c : UpperOffDiag n → F) (i j : Fin n) :
      buildEDerMat c j i = -buildEDerMat c i j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · by_cases hi1 : 1 ≤ i.val
      · simp [buildEDerMat, show 1 ≤ i.val ∧ i < j from ⟨hi1, hlt⟩,
          show ¬(1 ≤ j.val ∧ j < i) from fun h ↦ lt_asymm hlt h.2]
      · simp [buildEDerMat, show ¬(1 ≤ j.val ∧ j < i) from fun h ↦ by
            have : j.val < i.val := h.2; have := h.1; omega,
          show ¬(1 ≤ i.val ∧ i < j) from fun h ↦ hi1 h.1]
    · simp [buildEDerMat]
    · by_cases hj1 : 1 ≤ j.val
      · simp [buildEDerMat, show 1 ≤ j.val ∧ j < i from ⟨hj1, hgt⟩,
          show ¬(1 ≤ i.val ∧ i < j) from fun h ↦ lt_asymm hgt h.2]
      · simp [buildEDerMat, show ¬(1 ≤ j.val ∧ j < i) from fun h ↦ hj1 h.1,
          show ¬(1 ≤ i.val ∧ i < j) from fun h ↦ by
            have : i.val < j.val := h.2; have := h.1; omega]
  have hbuild_der (c : UpperOffDiag n → F) :
      Matrix.toLin b b (buildEDerMat c) ∈ TauCeti.derivationLieAlgebra F (matEAlg F n) := by
    rw [mem_derivationLieAlgebra_matEAlg_iff hchar, derMatrix_def, LinearMap.toMatrix_toLin,
      isEAlgDerMatrix_iff]
    refine ⟨fun i hi j ↦ ?_, Matrix.ext fun i j ↦ hskew_cell c i j⟩
    have hrow0 : buildEDerMat c i j = 0 := by
      simp [buildEDerMat, show ¬(1 ≤ i.val ∧ i < j) from fun h ↦ by have := h.1; omega,
        show ¬(1 ≤ j.val ∧ j < i) from fun h ↦ by have : j.val < i.val := h.2; omega]
    exact ⟨hrow0, by rw [hskew_cell c i j, hrow0, neg_zero]⟩
  let equivCoords : TauCeti.derivationLieAlgebra F (matEAlg F n) ≃ₗ[F] (UpperOffDiag n → F) :=
    { toFun := fun D p ↦ derMatrix D.1 p.1.1 p.1.2
      map_add' := fun D₁ D₂ ↦ funext fun p ↦ by
        change derMatrix (D₁.1 + D₂.1) p.1.1 p.1.2 =
          derMatrix D₁.1 p.1.1 p.1.2 + derMatrix D₂.1 p.1.1 p.1.2
        simp only [derMatrix_apply, LinearMap.add_apply, colOfMatrix_add_apply]
      map_smul' := fun r D ↦ funext fun p ↦ by
        change derMatrix (r • D.1) p.1.1 p.1.2 = r * derMatrix D.1 p.1.1 p.1.2
        simp only [derMatrix_apply, LinearMap.smul_apply, colOfMatrix_smul_apply]
      invFun := fun c ↦ ⟨Matrix.toLin b b (buildEDerMat c), hbuild_der c⟩
      left_inv := fun D ↦ by
        apply TauCeti.derivationLieAlgebra.ext
        have hM := (mem_derivationLieAlgebra_matEAlg_iff hchar D.1).mp D.2
        have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two_der hchar
        have hmat_eq : buildEDerMat (fun p ↦ derMatrix D.1 p.1.1 p.1.2) = derMatrix D.1 := by
          ext i j; dsimp [buildEDerMat]; split_ifs with h1 h2'
          · rfl
          · have hskew := congrArg (fun N ↦ N j i) hM.2
            rwa [Matrix.transpose_apply, Matrix.neg_apply, eq_comm] at hskew
          · by_cases hi0 : i.val = 0
            · exact (hM.1 i hi0 j).1.symm
            · by_cases hj0 : j.val = 0
              · exact (hM.1 j hj0 i).2.symm
              · have hij : i = j := by
                  rcases lt_trichotomy i j with hlt | rfl | hgt
                  · exact (h1 ⟨by omega, hlt⟩).elim
                  · rfl
                  · exact (h2' ⟨by omega, hgt⟩).elim
                subst hij; have hdiag := congrArg (fun N ↦ N i i) hM.2
                rw [Matrix.transpose_apply, Matrix.neg_apply] at hdiag
                exact (mul_left_cancel₀ h2 (by linear_combination hdiag)).symm
        intro x; change Matrix.toLin b b (buildEDerMat _) x = D.1 x
        rw [hmat_eq, derMatrix_def, Matrix.toLin_toMatrix]
      right_inv := fun c ↦ funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
        change derMatrix (Matrix.toLin b b (buildEDerMat c)) i j = c ⟨(i, j), hij⟩
        rw [derMatrix_def, LinearMap.toMatrix_toLin]; simp [buildEDerMat, hij] }
  rw [LinearEquiv.finrank_eq equivCoords, Module.finrank_pi, card_upperOffDiag]

/-- Characteristic-`2` counterexample for derivations of `E₂`: over any field `F` with
`ringChar F = 2`, `diag(0, 1)` defines a non-zero derivation of `matEAlg F 2`, so
`dim Der(E₂) ≠ (2 - 1)(2 - 2)/2 = 0`. -/
theorem deren_char_two_counterexample {F : Type*} [Field F] (hchar : ringChar F = 2) :
    (∃ D : Module.End F (matEAlg F 2),
      D ∈ TauCeti.derivationLieAlgebra F (matEAlg F 2) ∧ derMatrix D 1 1 = 1) ∧
    Module.finrank F (TauCeti.derivationLieAlgebra F (matEAlg F 2)) ≠
      (2 - 1) * (2 - 2) / 2 := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two_der hchar
  let b := colStdBasis (eAlgMatrix F 2)
  let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hM_apply (i j : Fin 2) : M i j = if i = 1 ∧ j = 1 then 1 else 0 := rfl
  let D : Module.End F (matEAlg F 2) := Matrix.toLin b b M
  have hderMat : derMatrix D = M := by rw [derMatrix_def, LinearMap.toMatrix_toLin]
  have hmem : D ∈ TauCeti.derivationLieAlgebra F (matEAlg F 2) := by
    rw [mem_derivationLieAlgebra_colOfMatrix_iff_basis]
    intro p q; funext k; rw [colOfMatrix_der_rhs_apply, hderMat]
    have h11 : (1 : F) + 1 = 0 := by linear_combination h2
    by_cases hpq : p = q
    · subst hpq; rw [colStdBasis_mul_self_matEAlg (by decide) p, ← derMatrix_apply, hderMat]
      by_cases hk : k.val = 0
      · have hk0 : k = 0 := Fin.ext hk; subst hk0
        by_cases hp : p = 1
        · subst hp; simpa [hM_apply, eAlgMatrix_apply] using h11.symm
        · simp [hM_apply, eAlgMatrix_apply, hp]
      · have hk1 : k = 1 := Fin.ext (by omega); subst hk1
        by_cases hp : p = 1 <;> simp [hM_apply, eAlgMatrix_apply, hp]
    · rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply]
      by_cases hk : k.val = 0
      · have hk0 : k = 0 := Fin.ext hk; subst hk0
        by_cases hp : p = 1 <;> by_cases hq : q = 1
        · exact (hpq (hp.trans hq.symm)).elim
        · simp [hM_apply, eAlgMatrix_apply, hp, hq]
        · simp [hM_apply, eAlgMatrix_apply, hp, hq]
        · simp [hM_apply, eAlgMatrix_apply, hp, hq]
      · simp [eAlgMatrix_apply, hk]
  have hD11 : derMatrix D 1 1 = 1 := by rw [hderMat]; simp [hM_apply]
  refine ⟨⟨D, hmem, hD11⟩, fun hdim0 ↦ ?_⟩
  change Module.finrank F (TauCeti.derivationLieAlgebra F (matEAlg F 2)) = 0 at hdim0
  let d0 : TauCeti.derivationLieAlgebra F (matEAlg F 2) := ⟨D, hmem⟩
  have hd0_nz : d0 ≠ 0 := fun h0 ↦ by
    have hDz : D = 0 := congrArg Subtype.val h0
    rw [hDz, derMatrix_apply, LinearMap.zero_apply, colOfMatrix_zero_apply] at hD11
    exact zero_ne_one hD11
  have : FiniteDimensional F (Module.End F (matEAlg F 2)) :=
    Module.Finite.equiv (LinearMap.toMatrix b b).symm
  have : FiniteDimensional F (TauCeti.derivationLieAlgebra F (matEAlg F 2)) :=
    Module.Finite.of_injective (TauCeti.derivationLieAlgebra F (matEAlg F 2)).subtype
      Subtype.coe_injective
  have hli : LinearIndependent F (fun _ : Unit ↦ d0) := linearIndependent_unique_iff.mpr hd0_nz
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_unit, hdim0] at hle; exact Nat.not_succ_le_zero 0 hle

/-- Matrix predicate characterizing derivations of `matIAlg F n iRoot` (`2 ≤ n`). -/
def IsIAlgDerMatrix (F : Type*) [Ring F] (n : ℕ) (iRoot : F) (hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) F) : Prop :=
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  ∃ d : F, (∀ j : Fin n, D j j = d) ∧ D e0 e1 = -d * iRoot ∧ D e1 e0 = d * iRoot ∧
    (∀ k : Fin n, 2 ≤ k.val →
      D e0 k = -D e1 k * iRoot ∧ D k e0 = D e1 k * iRoot ∧ D k e1 = -D e1 k) ∧
    (∀ j k : Fin n, 2 ≤ j.val → 2 ≤ k.val → j ≠ k → D k j = -D j k)

theorem isIAlgDerMatrix_def (F : Type*) [Ring F] (n : ℕ) (iRoot : F) (hn : 2 ≤ n)
    (D : Matrix (Fin n) (Fin n) F) :
    IsIAlgDerMatrix F n iRoot hn D = (∃ d : F, (∀ j : Fin n, D j j = d) ∧
      D ⟨0, by omega⟩ ⟨1, by omega⟩ = -d * iRoot ∧ D ⟨1, by omega⟩ ⟨0, by omega⟩ = d * iRoot ∧
      (∀ k : Fin n, 2 ≤ k.val → D ⟨0, by omega⟩ k = -D ⟨1, by omega⟩ k * iRoot ∧
        D k ⟨0, by omega⟩ = D ⟨1, by omega⟩ k * iRoot ∧ D k ⟨1, by omega⟩ = -D ⟨1, by omega⟩ k) ∧
      (∀ j k : Fin n, 2 ≤ j.val → 2 ≤ k.val → j ≠ k → D k j = -D j k)) := (rfl)

@[simp, grind =] theorem isIAlgDerMatrix_iff {F : Type*} [Ring F] {n : ℕ} {iRoot : F}
    {hn : 2 ≤ n} {D : Matrix (Fin n) (Fin n) F} :
    IsIAlgDerMatrix F n iRoot hn D ↔ ∃ d : F, (∀ j : Fin n, D j j = d) ∧
      D ⟨0, by omega⟩ ⟨1, by omega⟩ = -d * iRoot ∧ D ⟨1, by omega⟩ ⟨0, by omega⟩ = d * iRoot ∧
      (∀ k : Fin n, 2 ≤ k.val → D ⟨0, by omega⟩ k = -D ⟨1, by omega⟩ k * iRoot ∧
        D k ⟨0, by omega⟩ = D ⟨1, by omega⟩ k * iRoot ∧ D k ⟨1, by omega⟩ = -D ⟨1, by omega⟩ k) ∧
      (∀ j k : Fin n, 2 ≤ j.val → 2 ≤ k.val → j ≠ k → D k j = -D j k) := (Iff.rfl)

private theorem isIAlgDerMatrix_iff_skew {F : Type*} [CommRing F] {n : ℕ} {iRoot : F} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin n) F) :
    IsIAlgDerMatrix F n iRoot hn M ↔
      (∃ d : F, (∀ j : Fin n, M j j = d) ∧ M ⟨0, by omega⟩ ⟨1, by omega⟩ = -d * iRoot ∧
        (∀ k : Fin n, 2 ≤ k.val → M ⟨0, by omega⟩ k = -M ⟨1, by omega⟩ k * iRoot)) ∧
      (∀ a b : Fin n, a ≠ b → M b a = -M a b) := by
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩; rw [isIAlgDerMatrix_iff]
  constructor
  · rintro ⟨d, hdiag, h01, h10, hk2, hjk_skew⟩
    have hlt_skew (a b : Fin n) (hab : a.val < b.val) : M b a = -M a b := by
      by_cases ha0 : a.val = 0
      · have ha : a = e0 := Fin.ext ha0; subst ha
        by_cases hb1 : b.val = 1
        · have hb : b = e1 := Fin.ext hb1; subst hb; rw [h10, h01]; ring
        · have hb2 : 2 ≤ b.val := by dsimp [e0] at hab; omega
          rw [(hk2 b hb2).2.1, (hk2 b hb2).1]; ring
      · by_cases ha1 : a.val = 1
        · have ha : a = e1 := Fin.ext ha1; subst ha
          exact (hk2 b (by dsimp [e1] at hab; omega)).2.2
        · exact hjk_skew a b (by omega) (by omega) (ne_of_lt hab)
    refine ⟨⟨d, hdiag, h01, fun k hk ↦ (hk2 k hk).1⟩, fun a b hab ↦ ?_⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_skew a b hlt
    · have h := hlt_skew b a hgt; rw [h, neg_neg]
  · rintro ⟨⟨d, hdiag, h01, h0k⟩, hskew⟩
    have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    refine ⟨d, hdiag, h01, ?_, fun k hk ↦ ?_, fun j k _ _ hjk ↦ hskew j k hjk⟩
    · change M e1 e0 = d * iRoot; rw [hskew e0 e1 he01, h01]; ring
    · have hke0 : e0 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [e0] at this; omega
      have hke1 : e1 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [e1] at this; omega
      exact ⟨h0k k hk, by change M k e0 = _; rw [hskew e0 k hke0, h0k k hk]; ring, hskew e1 k hke1⟩

/-- Over a field `F` of characteristic `≠ 2`, `D` is a derivation of `matIAlg F n iRoot`
(`2 ≤ n`, `iRoot² = -1`) if and only if `derMatrix D` satisfies `IsIAlgDerMatrix F n iRoot hn`. -/
theorem mem_derivationLieAlgebra_matIAlg_iff {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (hn : 2 ≤ n) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (D : Module.End F (matIAlg F n iRoot)) :
    D ∈ TauCeti.derivationLieAlgebra F (matIAlg F n iRoot) ↔
      IsIAlgDerMatrix F n iRoot hn (derMatrix D) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two_der hchar
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  rw [mem_derivationLieAlgebra_colOfMatrix_iff_basis, isIAlgDerMatrix_iff_skew hn]
  constructor
  · intro hder
    have hoff (p q : Fin n) (hpq : p ≠ q) : derMatrix D q p = -derMatrix D p q := by
      have h := congrFun (hder p q) e0
      rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply,
        colOfMatrix_der_rhs_apply] at h
      simp only [e0, iAlgMatrix_apply, ↓reduceIte, mul_one] at h; linear_combination -h
    have hsq_eq (j k : Fin n) :
        derMatrix D k e0 + iRoot * derMatrix D k e1 =
          (if k.val = 0 then 2 * derMatrix D j j
           else if k.val = 1 then 2 * derMatrix D j j * iRoot else 0) := by
      have h := congrFun (hder j j) k
      rw [colStdBasis_mul_self_matIAlg hn iRoot j, map_add, map_smul, colOfMatrix_add_apply,
        colOfMatrix_smul_apply, colOfMatrix_der_rhs_apply, ← derMatrix_apply,
        ← derMatrix_apply] at h
      by_cases hk0 : k.val = 0
      · simp only [iAlgMatrix_apply, hk0, ↓reduceIte] at h ⊢; linear_combination h
      · by_cases hk1 : k.val = 1
        · simp only [iAlgMatrix_apply, hk1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at h ⊢
          linear_combination h
        · simpa [iAlgMatrix_apply, hk0, hk1] using h
    let d : F := derMatrix D e0 e0
    have hdiag (j : Fin n) : derMatrix D j j = d := by
      have h1 := hsq_eq j e0; have h2' := hsq_eq e0 e0; simp only [e0, ↓reduceIte] at h1 h2'
      exact mul_left_cancel₀ h2 (h1.symm.trans h2')
    have h01 : derMatrix D e0 e1 = -d * iRoot := by
      have h := hsq_eq e0 e0; simp only [e0, ↓reduceIte] at h
      change d + iRoot * derMatrix D e0 e1 = 2 * d at h; refine cancel_iRoot_mul_der hi ?_
      calc iRoot * derMatrix D e0 e1 = d := by linear_combination h
        _ = -((iRoot ^ 2) * d) := by rw [hi]; ring
        _ = iRoot * (-d * iRoot) := by ring
    refine ⟨⟨d, hdiag, h01, fun k hk ↦ ?_⟩, hoff⟩
    have hke0 : e0 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [e0] at this; omega
    have hke1 : e1 ≠ k := fun h ↦ by have := congrArg Fin.val h; dsimp [e1] at this; omega
    have h := hsq_eq e0 k
    simp only [show k.val ≠ 0 by omega, show k.val ≠ 1 by omega, ↓reduceIte] at h
    rw [hoff e1 k hke1] at h
    have hDk0 : derMatrix D k e0 = derMatrix D e1 k * iRoot := by linear_combination h
    change derMatrix D e0 k = -derMatrix D e1 k * iRoot; rw [hoff k e0 hke0.symm, hDk0]; ring
  · rintro ⟨⟨d, hdiag, h01, h0k⟩, hoff⟩ p q
    have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    funext k; rw [colOfMatrix_der_rhs_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [colStdBasis_mul_self_matIAlg hn iRoot p, map_add, map_smul, colOfMatrix_add_apply,
        colOfMatrix_smul_apply, ← derMatrix_apply, ← derMatrix_apply, hdiag p]
      by_cases hk0 : k.val = 0
      · have hk_eq : k = e0 := Fin.ext hk0; subst hk_eq
        change derMatrix D e0 e0 + iRoot * derMatrix D e0 e1 =
          d * iAlgMatrix F n iRoot e0 p + d * iAlgMatrix F n iRoot e0 p
        rw [hdiag e0, h01]; simp only [e0, iAlgMatrix_apply, ↓reduceIte]; linear_combination -d * hi
      · by_cases hk1 : k.val = 1
        · have hk_eq : k = e1 := Fin.ext hk1; subst hk_eq
          change derMatrix D e1 e0 + iRoot * derMatrix D e1 e1 =
            d * iAlgMatrix F n iRoot e1 p + d * iAlgMatrix F n iRoot e1 p
          rw [hoff e0 e1 he01, h01, hdiag e1]
          simp only [e1, iAlgMatrix_apply, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; ring
        · simp only [iAlgMatrix_apply, hk0, hk1, ↓reduceIte, mul_zero, add_zero]
          have hke0 : e0 ≠ k := fun h ↦ hk0 (congrArg Fin.val h.symm)
          have hke1 : e1 ≠ k := fun h ↦ hk1 (congrArg Fin.val h.symm)
          change derMatrix D k e0 + iRoot * derMatrix D k e1 = 0
          rw [hoff e0 k hke0, h0k k (by omega), hoff e1 k hke1]; ring
    · rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply, hoff p q hpq]
      by_cases hk0 : k.val = 0
      · simp [iAlgMatrix_apply, hk0]
      · by_cases hk1 : k.val = 1
        · simp only [iAlgMatrix_apply, hk1, ↓reduceIte]; ring
        · simp [iAlgMatrix_apply, hk0, hk1]

/-- Every derivation of `matIAlg F n iRoot` (`2 ≤ n`, `iRoot² = -1`, `ringChar F ≠ 2`) is
singular. -/
theorem det_derivation_matIAlg_eq_zero {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (hn : 2 ≤ n) {iRoot : F} (hi : iRoot ^ 2 = -1)
    (D : TauCeti.derivationLieAlgebra F (matIAlg F n iRoot)) :
    (derMatrix D.1).det = 0 ∧ LinearMap.det D.1 = 0 := by
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  rcases (mem_derivationLieAlgebra_matIAlg_iff hchar hn hi D.1).mp D.2 with
    ⟨d, hdiag, h01, h10, hk2, _⟩
  let M := derMatrix D.1
  have hrow : M e1 = iRoot • M e0 := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hj0 : j.val = 0
    · have hj : j = e0 := Fin.ext hj0; subst hj
      change derMatrix D.1 e1 e0 = iRoot * derMatrix D.1 e0 e0; rw [h10, hdiag e0]; ring
    · by_cases hj1 : j.val = 1
      · have hj : j = e1 := Fin.ext hj1; subst hj
        change derMatrix D.1 e1 e1 = iRoot * derMatrix D.1 e0 e1; rw [hdiag e1, h01]
        calc d = -d * (iRoot ^ 2) := by rw [hi]; ring
          _ = iRoot * (-d * iRoot) := by ring
      · change derMatrix D.1 e1 j = iRoot * derMatrix D.1 e0 j; rw [(hk2 j (by omega)).1]
        calc derMatrix D.1 e1 j = -(derMatrix D.1 e1 j * (iRoot ^ 2)) := by rw [hi]; ring
          _ = iRoot * (-derMatrix D.1 e1 j * iRoot) := by ring
  have hupd : M.updateRow e1 (iRoot • M e0) = M := by
    ext k j; by_cases hk : k = e1
    · subst hk; simp [hrow]
    · simp [Matrix.updateRow_ne hk]
  have hdet0 : M.det = 0 := by
    rw [← hupd, Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero he01, mul_zero]
  exact ⟨hdet0, by
    rw [← LinearMap.det_toMatrix (colStdBasis (iAlgMatrix F n iRoot)), ← derMatrix_def, hdet0]⟩

private def upperIDerEntry {F : Type*} [Ring F] {n : ℕ} (hn : 2 ≤ n) (iRoot : F)
    (p : F × (UpperOffDiag n → F)) (i j : Fin n) (hij : i < j) : F :=
  if hi1 : 1 ≤ i.val then p.2 ⟨(i, j), ⟨hi1, hij⟩⟩
  else if _ : j.val = 1 then -p.1 * iRoot
  else -p.2 ⟨(⟨1, by omega⟩, j), ⟨by simp, by
    have : i.val < j.val := hij; change 1 < j.val; omega⟩⟩ * iRoot

private def buildIDerMat {F : Type*} [Ring F] {n : ℕ} (hn : 2 ≤ n) (iRoot : F)
    (p : F × (UpperOffDiag n → F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ if hij : i < j then upperIDerEntry hn iRoot p i j hij
    else if hji : j < i then -upperIDerEntry hn iRoot p j i hji else p.1

/-- Over a field `F` of characteristic `≠ 2`, the dimension of the derivation Lie algebra of
`matIAlg F n iRoot` (`2 ≤ n`, `iRoot² = -1`) is `(n - 1) * (n - 2) / 2 + 1`. -/
theorem finrank_derivationLieAlgebra_matIAlg {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    {n : ℕ} (hn : 2 ≤ n) {iRoot : F} (hi : iRoot ^ 2 = -1) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (matIAlg F n iRoot)) =
      (n - 1) * (n - 2) / 2 + 1 := by
  let e0 : Fin n := ⟨0, by omega⟩; let e1 : Fin n := ⟨1, by omega⟩
  let b := colStdBasis (iAlgMatrix F n iRoot)
  have hskew_cell (p : F × (UpperOffDiag n → F)) (i j : Fin n) (hij : i ≠ j) :
      buildIDerMat hn iRoot p j i = -buildIDerMat hn iRoot p i j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [buildIDerMat, hlt, lt_asymm hlt]
    · simp [buildIDerMat, hgt, lt_asymm hgt]
  have hbuild_der (p : F × (UpperOffDiag n → F)) :
      Matrix.toLin b b (buildIDerMat hn iRoot p) ∈
        TauCeti.derivationLieAlgebra F (matIAlg F n iRoot) := by
    rcases p with ⟨d, c⟩
    rw [mem_derivationLieAlgebra_matIAlg_iff hchar hn hi, derMatrix_def,
      LinearMap.toMatrix_toLin, isIAlgDerMatrix_iff_skew hn]
    refine ⟨⟨d, fun j ↦ by simp [buildIDerMat], ?_, fun k hk ↦ ?_⟩, hskew_cell (d, c)⟩
    · have hlt01 : e0 < e1 := by change 0 < 1; omega
      simp [buildIDerMat, hlt01, upperIDerEntry, e0, e1]
    · have hlt0k : e0 < k := by change 0 < k.val; omega
      have hlt1k : e1 < k := by change 1 < k.val; omega
      have h1k : buildIDerMat hn iRoot (d, c) e1 k = c ⟨(e1, k), ⟨by simp [e1], hlt1k⟩⟩ := by
        simp [buildIDerMat, hlt1k, upperIDerEntry, e1]
      rw [h1k]; simp [buildIDerMat, hlt0k, upperIDerEntry, e0, show k.val ≠ 1 by omega, e1]
  let equivCoords :
      TauCeti.derivationLieAlgebra F (matIAlg F n iRoot) ≃ₗ[F] F × (UpperOffDiag n → F) :=
    { toFun := fun D ↦ (derMatrix D.1 e0 e0, fun p ↦ derMatrix D.1 p.1.1 p.1.2)
      map_add' := fun D₁ D₂ ↦ Prod.ext
        (by
          change derMatrix (D₁.1 + D₂.1) e0 e0 = derMatrix D₁.1 e0 e0 + derMatrix D₂.1 e0 e0
          simp only [derMatrix_apply, LinearMap.add_apply, colOfMatrix_add_apply])
        (funext fun p ↦ by
          change derMatrix (D₁.1 + D₂.1) p.1.1 p.1.2 =
            derMatrix D₁.1 p.1.1 p.1.2 + derMatrix D₂.1 p.1.1 p.1.2
          simp only [derMatrix_apply, LinearMap.add_apply, colOfMatrix_add_apply])
      map_smul' := fun r D ↦ Prod.ext
        (by
          change derMatrix (r • D.1) e0 e0 = r * derMatrix D.1 e0 e0
          simp only [derMatrix_apply, LinearMap.smul_apply, colOfMatrix_smul_apply])
        (funext fun p ↦ by
          change derMatrix (r • D.1) p.1.1 p.1.2 = r * derMatrix D.1 p.1.1 p.1.2
          simp only [derMatrix_apply, LinearMap.smul_apply, colOfMatrix_smul_apply])
      invFun := fun p ↦ ⟨Matrix.toLin b b (buildIDerMat hn iRoot p), hbuild_der p⟩
      left_inv := fun D ↦ by
        apply TauCeti.derivationLieAlgebra.ext
        rcases (isIAlgDerMatrix_iff_skew hn _).mp
          ((mem_derivationLieAlgebra_matIAlg_iff hchar hn hi D.1).mp D.2) with
          ⟨⟨d, hdiag, h01, h0k⟩, hskew⟩
        have hd : derMatrix D.1 e0 e0 = d := hdiag e0
        let cD : UpperOffDiag n → F := fun p ↦ derMatrix D.1 p.1.1 p.1.2
        have hupper (i j : Fin n) (hlt : i < j) :
            upperIDerEntry hn iRoot (derMatrix D.1 e0 e0, cD) i j hlt = derMatrix D.1 i j := by
          dsimp [upperIDerEntry, cD]; split_ifs with hi1 hj1
          · rfl
          · have hi_eq : i = e0 := Fin.ext (by dsimp [e0]; omega)
            have hj_eq : j = e1 := Fin.ext hj1; subst hi_eq hj_eq; rw [hd]; exact h01.symm
          · have hi_eq : i = e0 := Fin.ext (by dsimp [e0]; omega); subst hi_eq
            exact (h0k j (by have : 0 < j.val := hlt; omega)).symm
        have hmat_eq : buildIDerMat hn iRoot (derMatrix D.1 e0 e0, cD) = derMatrix D.1 := by
          ext i j; dsimp [buildIDerMat]; split_ifs with hlt hgt
          · exact hupper i j hlt
          · rw [hupper j i hgt, hskew j i (ne_of_lt hgt)]
          · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hij; exact hd.trans (hdiag i).symm
        intro x; change Matrix.toLin b b (buildIDerMat hn iRoot _) x = D.1 x
        rw [hmat_eq, derMatrix_def, Matrix.toLin_toMatrix]
      right_inv := fun ⟨d, c⟩ ↦ Prod.ext
        (by
          change derMatrix (Matrix.toLin b b (buildIDerMat hn iRoot (d, c))) e0 e0 = d
          rw [derMatrix_def, LinearMap.toMatrix_toLin]; simp [buildIDerMat])
        (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by
          change derMatrix (Matrix.toLin b b (buildIDerMat hn iRoot (d, c))) i j = c ⟨(i, j), hij⟩
          rw [derMatrix_def, LinearMap.toMatrix_toLin]
          simp [buildIDerMat, hij.2, upperIDerEntry, hij.1]) }
  rw [LinearEquiv.finrank_eq equivCoords, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, card_upperOffDiag, add_comm]

/-- Characteristic-`2` counterexample for derivations of `I₃`: over any field `F` with
`ringChar F = 2`, `(1 : F)² = -1` and `diag(0, 0, 1)` defines a derivation of `matIAlg F 3 1`
whose diagonal entries are not equal, violating `IsIAlgDerMatrix F 3 1`. -/
theorem derin_char_two_counterexample {F : Type*} [Field F] (hchar : ringChar F = 2) :
    (1 : F) ^ 2 = -1 ∧ ∃ D : Module.End F (matIAlg F 3 1),
      D ∈ TauCeti.derivationLieAlgebra F (matIAlg F 3 1) ∧
        ¬ IsIAlgDerMatrix F 3 1 (by decide) (derMatrix D) := by
  have h1 : (-1 : F) = 1 := neg_one_eq_one_iff.mpr hchar
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two_der hchar
  refine ⟨by rw [one_pow, h1], ?_⟩
  let b := colStdBasis (iAlgMatrix F 3 1)
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then 1 else 0
  have hM_apply (i j : Fin 3) : M i j = if i = 2 ∧ j = 2 then 1 else 0 := rfl
  let D : Module.End F (matIAlg F 3 1) := Matrix.toLin b b M
  have hderMat : derMatrix D = M := by rw [derMatrix_def, LinearMap.toMatrix_toLin]
  have h11 : (1 : F) + 1 = 0 := by linear_combination h2
  have hmem : D ∈ TauCeti.derivationLieAlgebra F (matIAlg F 3 1) := by
    rw [mem_derivationLieAlgebra_colOfMatrix_iff_basis]
    intro p q; funext k; rw [colOfMatrix_der_rhs_apply, hderMat]
    by_cases hpq : p = q
    · subst hpq; rw [colStdBasis_mul_self_matIAlg (by decide) 1 p, map_add, one_smul,
        colOfMatrix_add_apply, ← derMatrix_apply, ← derMatrix_apply, hderMat]
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0; subst hk
        by_cases hp2 : p = 2
        · subst hp2; simpa [hM_apply, iAlgMatrix_apply] using h11.symm
        · simp [hM_apply, iAlgMatrix_apply, hp2]
      · by_cases hk1 : k.val = 1
        · have hk : k = 1 := Fin.ext hk1; subst hk
          by_cases hp2 : p = 2
          · subst hp2; simpa [hM_apply, iAlgMatrix_apply] using h11.symm
          · simp [hM_apply, iAlgMatrix_apply, hp2]
        · have hk2 : k = 2 := Fin.ext (by omega); subst hk2
          by_cases hp2 : p = 2 <;> simp [hM_apply, iAlgMatrix_apply, hp2]
    · rw [isNaturalBasis_colStdBasis _ p q hpq, map_zero, colOfMatrix_zero_apply]
      by_cases hk0 : k.val = 0
      · have hk : k = 0 := Fin.ext hk0; subst hk
        by_cases hp2 : p = 2 <;> by_cases hq2 : q = 2
        · exact (hpq (hp2.trans hq2.symm)).elim
        · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
        · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
        · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
      · by_cases hk1 : k.val = 1
        · have hk : k = 1 := Fin.ext hk1; subst hk
          by_cases hp2 : p = 2 <;> by_cases hq2 : q = 2
          · exact (hpq (hp2.trans hq2.symm)).elim
          · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
          · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
          · simp [hM_apply, iAlgMatrix_apply, hp2, hq2]
        · simp [iAlgMatrix_apply, hk0, hk1]
  refine ⟨D, hmem, ?_⟩; rw [hderMat, isIAlgDerMatrix_iff]; rintro ⟨d, hdiag, _⟩
  have h0 : M 0 0 = 0 := by simp [hM_apply]
  have h22 : M 2 2 = 1 := by simp [hM_apply]
  exact zero_ne_one (h0.symm.trans ((hdiag 0).trans ((hdiag 2).symm.trans h22)))

end Derivations

end Papers.arxiv_2303_00862
