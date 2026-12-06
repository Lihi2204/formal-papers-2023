module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Wedge Product Matrices and the First Adjugate Matrix

This module formalizes the exterior-algebraic $3 \times 3$ matrix calculus from Subsection 2.1 of
Yao Ming Chan, *Wedge product matrices and orbits of principal congruence subgroups*
(`arXiv:2306.12615`, `main.tex`). Over any commutative ring $R$, we
construct $\Lambda^1(A) = A$ and $\Lambda^2(A)$, bridge $\Lambda^2(A)$ to both
`exteriorPower.map 2 A.mulVecLin` on `⋀[R]^2 (Fin 3 → R)` and `Matrix.compound 2 A`, and develop the
involutive anti-automorphism $\Upsilon^1(A)$ ("first adjugate") with
$\Upsilon^1(\Lambda^2(A)) = \mathrm{adj}(A)$ and
$\Lambda^2(A)\,\Upsilon^1(A) = \Upsilon^1(A)\,\Lambda^2(A) = \det(A)\,I_3$.

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.wedgeOne`, `Papers.arxiv_2306_12615.Matrix.wedgeTwo`,
  `Papers.arxiv_2306_12615.Matrix.finThreePair`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_eq_det_submatrix`: wedge product matrices
  $\Lambda^1(A), \Lambda^2(A)$ and their $2 \times 2$ minor characterization.
* `Papers.arxiv_2306_12615.Matrix.bivectorBasis`,
  `Papers.arxiv_2306_12615.Matrix.exteriorPower_map_two_bivectorBasis`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwoCompoundPerm`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_eq_submatrix_compound`: canonical bridge to
  `exteriorPower.map 2 A.mulVecLin` and `Matrix.compound 2 A`.
* `Papers.arxiv_2306_12615.Matrix.wedgeTwo_one`, `Papers.arxiv_2306_12615.Matrix.wedgeTwo_mul`,
  `Papers.arxiv_2306_12615.Matrix.det_wedgeTwo`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_transpose`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_upperTriangular`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_diag_eq_one_of_upperTriangular`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_bottom_row_of_upperTriangular_unipotent`: algebraic
  and unipotent-triangular preservation properties of $\Lambda^2$.
* `Papers.arxiv_2306_12615.Matrix.antiDiagThree`,
  `Papers.arxiv_2306_12615.Matrix.altDiagThree`, `Papers.arxiv_2306_12615.Matrix.upsilonOne`,
  `Papers.arxiv_2306_12615.Matrix.upsilonOneLinearEquiv`,
  `Papers.arxiv_2306_12615.Matrix.upsilonOne_wedgeTwo_eq_adjugate`,
  `Papers.arxiv_2306_12615.Matrix.wedgeTwo_mul_upsilonOne`,
  `Papers.arxiv_2306_12615.Matrix.upsilonOne_mul_wedgeTwo`,
  `Papers.arxiv_2306_12615.Matrix.upsilonOne_mul`: first adjugate $\Upsilon^1(A)$, $R$-linear
  involution equivalence, and classical adjugate bridge.

## Source correspondence

* Subsection 2.1 (Definition 2.2, Eqs. (2.1)–(2.4), & Remark 2.1, lines 379–434):
  Eq. (2.1) -> `Matrix.wedgeOne`, `Matrix.wedgeTwo`, `Matrix.wedgeTwo_eq_det_submatrix`,
  `Matrix.exteriorPower_map_two_bivectorBasis`, `Matrix.wedgeTwo_eq_submatrix_compound`;
  Eq. (2.2) -> `Matrix.upsilonOne`, `Matrix.upsilonOneLinearEquiv`;
  Eq. (2.3) -> `Matrix.wedgeTwo_mul_upsilonOne`, `Matrix.upsilonOne_mul_wedgeTwo`,
  `Matrix.upsilonOne_wedgeTwo_eq_adjugate`; Eq. (2.4) -> `Matrix.upsilonOne_mul`.
* Subsection 2.3 (Lemma 2.6(1), line 923): `Matrix.wedgeTwo_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix

open _root_.Matrix

/-! ### Ordered pair embeddings on `Fin 3` and wedge product matrices -/

section FinThreePair

/-- Canonical enumeration of the three increasing pairs in `Fin 3`: `0 ↦ (0, 1)`, `1 ↦ (0, 2)`,
and `2 ↦ (1, 2)`, realized as `Fin.succAboveOrderEmb i.rev`. -/
@[expose,
  nolint defsWithUnderscore]
def finThreePair (i : Fin 3) : Fin 2 ↪o Fin 3 := Fin.succAboveOrderEmb i.rev

/-- Definitional equation for `Matrix.finThreePair`. -/
theorem finThreePair_def (i : Fin 3) : finThreePair i = Fin.succAboveOrderEmb i.rev := rfl

@[simp, grind =] theorem finThreePair_zero_zero : finThreePair 0 0 = 0 := rfl
@[simp, grind =] theorem finThreePair_zero_one : finThreePair 0 1 = 1 := rfl
@[simp, grind =] theorem finThreePair_one_zero : finThreePair 1 0 = 0 := rfl
@[simp, grind =] theorem finThreePair_one_one : finThreePair 1 1 = 2 := rfl
@[simp, grind =] theorem finThreePair_two_zero : finThreePair 2 0 = 1 := rfl
@[simp, grind =] theorem finThreePair_two_one : finThreePair 2 1 = 2 := rfl

/-- Equivalence between `Fin 3` and strictly increasing pairs `Fin 2 ↪o Fin 3` via
`Matrix.finThreePair`. -/
@[nolint defsWithUnderscore] def finThreePairEquiv : Fin 3 ≃ (Fin 2 ↪o Fin 3) where
  toFun := finThreePair
  invFun e := if e 0 = 1 then 2 else if e 1 = 2 then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv e := by
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, e 0 = a := ⟨e 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, e 1 = b := ⟨e 1, rfl⟩
    have hlt : a < b := ha ▸ hb ▸ e.strictMono (by decide : (0 : Fin 2) < 1)
    fin_cases a <;> fin_cases b
    · exact absurd hlt (by decide)
    · ext t; fin_cases t <;> simp [ha, hb]
    · ext t; fin_cases t <;> simp [ha, hb]
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · ext t; fin_cases t <;> simp [ha, hb]
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)

@[simp] theorem finThreePairEquiv_apply (i : Fin 3) : finThreePairEquiv i = finThreePair i :=
  by rfl

/-- Canonical index identification `Fin (Nat.choose 3 2) ≃ Fin 3`. -/
@[nolint defsWithUnderscore] def finChooseThreeTwoEquiv : Fin (Nat.choose 3 2) ≃ Fin 3 :=
  finCongr (by decide : Nat.choose 3 2 = 3)

/-- Explicit permutation of `Fin 3` relating `Matrix.finThreePair` to the subset enumeration
`Set.powersetCard.finChooseEquiv 3 2` underlying `Matrix.compound 2`. -/
@[nolint defsWithUnderscore] noncomputable def wedgeTwoCompoundPerm : Equiv.Perm (Fin 3) :=
  finThreePairEquiv.trans
    (Set.powersetCard.ofFinEmbEquiv.trans
      ((Set.powersetCard.finChooseEquiv 3 2).trans finChooseThreeTwoEquiv))

/-- Definitional formula for `Matrix.wedgeTwoCompoundPerm`. -/
theorem wedgeTwoCompoundPerm_def :
    wedgeTwoCompoundPerm =
      finThreePairEquiv.trans
        (Set.powersetCard.ofFinEmbEquiv.trans
          ((Set.powersetCard.finChooseEquiv 3 2).trans finChooseThreeTwoEquiv)) := by rfl

/-- Equivalence `Fin 3 ≃ Fin (Nat.choose 3 2)` obtained from `wedgeTwoCompoundPerm`. -/
@[nolint defsWithUnderscore]
noncomputable def wedgeTwoCompoundIndexEquiv : Fin 3 ≃ Fin (Nat.choose 3 2) :=
  wedgeTwoCompoundPerm.trans finChooseThreeTwoEquiv.symm

/-- Unpacking `Matrix.wedgeTwoCompoundIndexEquiv i` recovers `Matrix.finThreePair i`. -/
theorem wedgeTwoCompoundIndexEquiv_spec (i : Fin 3) :
    Set.powersetCard.ofFinEmbEquiv.symm
      ((Set.powersetCard.finChooseEquiv 3 2).symm (wedgeTwoCompoundIndexEquiv i)) =
      finThreePair i := by
  change Set.powersetCard.ofFinEmbEquiv.symm
    ((Set.powersetCard.finChooseEquiv 3 2).symm
      (finChooseThreeTwoEquiv.symm (finChooseThreeTwoEquiv
        (Set.powersetCard.finChooseEquiv 3 2
          (Set.powersetCard.ofFinEmbEquiv (finThreePair i)))))) = finThreePair i
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end FinThreePair

section WedgeOne

variable {R : Type*}

/-- The first wedge product matrix $\Lambda^1(A) = A$ of a $3 \times 3$ matrix $A$ over $R$. -/
@[expose,
  nolint defsWithUnderscore]
def wedgeOne (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R := A

/-- Definitional equation for `Matrix.wedgeOne`. -/
theorem wedgeOne_def (A : Matrix (Fin 3) (Fin 3) R) : wedgeOne A = A := rfl

@[simp, grind =]
theorem wedgeOne_apply (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) : wedgeOne A i j = A i j := rfl

end WedgeOne

section WedgeProduct

variable {R : Type*} [CommRing R]

/-- The second wedge product matrix $\Lambda^2(A) \in M_{3 \times 3}(R)$, whose $(i, j)$ entry is
the $2 \times 2$ minor of $A$ on row pair `finThreePair i` and column pair `finThreePair j`. -/
@[expose,
  nolint defsWithUnderscore]
def wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of
    ![![A 0 0 * A 1 1 - A 0 1 * A 1 0, A 0 0 * A 1 2 - A 0 2 * A 1 0,
        A 0 1 * A 1 2 - A 0 2 * A 1 1],
      ![A 0 0 * A 2 1 - A 0 1 * A 2 0, A 0 0 * A 2 2 - A 0 2 * A 2 0,
        A 0 1 * A 2 2 - A 0 2 * A 2 1],
      ![A 1 0 * A 2 1 - A 1 1 * A 2 0, A 1 0 * A 2 2 - A 1 2 * A 2 0,
        A 1 1 * A 2 2 - A 1 2 * A 2 1]]

/-- Definitional equation for `Matrix.wedgeTwo`. -/
theorem wedgeTwo_def (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeTwo A =
      Matrix.of
        ![![A 0 0 * A 1 1 - A 0 1 * A 1 0, A 0 0 * A 1 2 - A 0 2 * A 1 0,
            A 0 1 * A 1 2 - A 0 2 * A 1 1],
          ![A 0 0 * A 2 1 - A 0 1 * A 2 0, A 0 0 * A 2 2 - A 0 2 * A 2 0,
            A 0 1 * A 2 2 - A 0 2 * A 2 1],
          ![A 1 0 * A 2 1 - A 1 1 * A 2 0, A 1 0 * A 2 2 - A 1 2 * A 2 0,
            A 1 1 * A 2 2 - A 1 2 * A 2 1]] := rfl

section WedgeTwoEntries
variable (A : Matrix (Fin 3) (Fin 3) R)
@[simp, grind =] theorem wedgeTwo_zero_zero : wedgeTwo A 0 0 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := rfl
@[simp, grind =] theorem wedgeTwo_zero_one : wedgeTwo A 0 1 = A 0 0 * A 1 2 - A 0 2 * A 1 0 := rfl
@[simp, grind =] theorem wedgeTwo_zero_two : wedgeTwo A 0 2 = A 0 1 * A 1 2 - A 0 2 * A 1 1 := rfl
@[simp, grind =] theorem wedgeTwo_one_zero : wedgeTwo A 1 0 = A 0 0 * A 2 1 - A 0 1 * A 2 0 := rfl
@[simp, grind =] theorem wedgeTwo_one_one : wedgeTwo A 1 1 = A 0 0 * A 2 2 - A 0 2 * A 2 0 := rfl
@[simp, grind =] theorem wedgeTwo_one_two : wedgeTwo A 1 2 = A 0 1 * A 2 2 - A 0 2 * A 2 1 := rfl
@[simp, grind =] theorem wedgeTwo_two_zero : wedgeTwo A 2 0 = A 1 0 * A 2 1 - A 1 1 * A 2 0 := rfl
@[simp, grind =] theorem wedgeTwo_two_one : wedgeTwo A 2 1 = A 1 0 * A 2 2 - A 1 2 * A 2 0 := rfl
@[simp, grind =] theorem wedgeTwo_two_two : wedgeTwo A 2 2 = A 1 1 * A 2 2 - A 1 2 * A 2 1 := rfl
end WedgeTwoEntries

/-- Every entry `wedgeTwo A i j` equals the $2 \times 2$ minor determinant of `A` on row pair
`finThreePair i` and column pair `finThreePair j`. -/
theorem wedgeTwo_eq_det_submatrix (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    wedgeTwo A i j = (A.submatrix (finThreePair i) (finThreePair j)).det := by
  fin_cases i <;> fin_cases j <;> simp [det_fin_two]

/-! ### Bridge to `⋀[R]^2 (Fin 3 → R)` and `Matrix.compound 2` -/

/-- Entrywise identification of `Matrix.wedgeTwo A` with `Matrix.compound 2 A` via
`Matrix.wedgeTwoCompoundIndexEquiv` (`Matrix.wedgeTwoCompoundPerm` modulo `Nat.choose 3 2 = 3`). -/
theorem wedgeTwo_eq_compound_apply (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    wedgeTwo A i j =
      compound 2 A (wedgeTwoCompoundIndexEquiv i) (wedgeTwoCompoundIndexEquiv j) := by
  rw [compound_apply, wedgeTwoCompoundIndexEquiv_spec, wedgeTwoCompoundIndexEquiv_spec,
    wedgeTwo_eq_det_submatrix]

/-- `Matrix.wedgeTwo A` is obtained from `Matrix.compound 2 A` by reindexing rows and columns along
`Matrix.wedgeTwoCompoundPerm` (composed with `finChooseThreeTwoEquiv.symm`). -/
theorem wedgeTwo_eq_submatrix_compound (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeTwo A =
      ((compound 2 A).submatrix finChooseThreeTwoEquiv.symm finChooseThreeTwoEquiv.symm).submatrix
        wedgeTwoCompoundPerm wedgeTwoCompoundPerm := by
  ext i j; exact wedgeTwo_eq_compound_apply A i j

/-- `Matrix.compound 2 A` is obtained from `Matrix.wedgeTwo A` by reindexing rows and columns along
`Matrix.wedgeTwoCompoundIndexEquiv.symm`. -/
theorem compound_two_eq_submatrix_wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) :
    compound 2 A =
      (wedgeTwo A).submatrix wedgeTwoCompoundIndexEquiv.symm wedgeTwoCompoundIndexEquiv.symm := by
  ext i j
  change compound 2 A i j = wedgeTwo A (wedgeTwoCompoundIndexEquiv.symm i)
    (wedgeTwoCompoundIndexEquiv.symm j)
  rw [wedgeTwo_eq_compound_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The ordered standard basis bivectors $e_0 \wedge e_1$, $e_0 \wedge e_2$, $e_1 \wedge e_2$ in
the exterior square `⋀[R]^2 (Fin 3 → R)`. -/
@[nolint defsWithUnderscore] def bivectorBasis (k : Fin 3) : ⋀[R]^2 (Fin 3 → R) :=
  exteriorPower.ιMulti R 2 (fun t ↦ Pi.single (finThreePair k t) 1)

/-- Definitional equation for `Matrix.bivectorBasis`. -/
theorem bivectorBasis_def (k : Fin 3) :
    (bivectorBasis k : ⋀[R]^2 (Fin 3 → R)) =
      exteriorPower.ιMulti R 2 (fun t ↦ Pi.single (finThreePair k t) 1) := by rfl

private theorem bivectorBasis_eq_piBasis (k : Fin 3) :
    (bivectorBasis k : ⋀[R]^2 (Fin 3 → R)) =
      exteriorPower.piBasis R 3 2 (wedgeTwoCompoundIndexEquiv k) := by
  rw [exteriorPower.piBasis_apply, exteriorPower.ιMulti_family, wedgeTwoCompoundIndexEquiv_spec,
    bivectorBasis_def]
  congr 1; ext t i; simp

/-- In the ordered basis `bivectorBasis` ($e_0 \wedge e_1, e_0 \wedge e_2, e_1 \wedge e_2$) of
`⋀[R]^2 (Fin 3 → R)`, the induced exterior-square linear map `exteriorPower.map 2 A.mulVecLin` has
matrix `Matrix.wedgeTwo A`. -/
theorem exteriorPower_map_two_bivectorBasis (A : Matrix (Fin 3) (Fin 3) R) (j : Fin 3) :
    (exteriorPower.map 2 A.mulVecLin) (bivectorBasis j) =
      ∑ i : Fin 3, wedgeTwo A i j • bivectorBasis i := by
  rw [bivectorBasis_eq_piBasis, ← exteriorPower.piEquiv_symm_apply_single,
    ← LinearMap.piEquiv_symm_exteriorPowerCoords]
  set v : Fin (Nat.choose 3 2) → R :=
    A.mulVecLin.exteriorPowerCoords 2 (Pi.single (wedgeTwoCompoundIndexEquiv j) 1)
  have hv : v = ∑ r : Fin (Nat.choose 3 2), v r • Pi.single r 1 := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp_rw [map_smul, exteriorPower.piEquiv_symm_apply_single]
  rw [← wedgeTwoCompoundIndexEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← bivectorBasis_eq_piBasis, wedgeTwo_eq_compound_apply, compound_def,
    LinearMap.toMatrix'_apply]

/-! ### Algebraic and triangularity properties of `Matrix.wedgeTwo` -/

/-- The second wedge product of the $3 \times 3$ identity matrix is the identity matrix. -/
@[simp] theorem wedgeTwo_one : wedgeTwo (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  ext i j
  rw [wedgeTwo_eq_compound_apply, compound_one, Matrix.one_apply, Matrix.one_apply]
  simp [wedgeTwoCompoundIndexEquiv.injective.eq_iff]

/-- Multiplicativity (Cauchy–Binet functoriality) of `Matrix.wedgeTwo` over any commutative ring:
$\Lambda^2(A B) = \Lambda^2(A)\,\Lambda^2(B)$. -/
theorem wedgeTwo_mul (A B : Matrix (Fin 3) (Fin 3) R) :
    wedgeTwo (A * B) = wedgeTwo A * wedgeTwo B := by
  ext i j
  rw [wedgeTwo_eq_compound_apply, compound_mul, Matrix.mul_apply, Matrix.mul_apply,
    ← wedgeTwoCompoundIndexEquiv.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [wedgeTwo_eq_compound_apply, wedgeTwo_eq_compound_apply]

/-- `Matrix.wedgeTwo` commutes with matrix transposition. -/
@[simp] theorem wedgeTwo_transpose (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeTwo Aᵀ = (wedgeTwo A)ᵀ := by
  ext i j
  rw [wedgeTwo_eq_compound_apply, compound_transpose, transpose_apply, transpose_apply,
    wedgeTwo_eq_compound_apply]

/-- If a $3 \times 3$ matrix `C` is upper triangular, then `wedgeTwo C` is also upper triangular. -/
theorem wedgeTwo_upperTriangular {C : Matrix (Fin 3) (Fin 3) R}
    (hC : ∀ i j : Fin 3, j < i → C i j = 0) :
    ∀ i j : Fin 3, j < i → wedgeTwo C i j = 0 := by
  have h10 : C 1 0 = 0 := hC 1 0 (by decide)
  have h20 : C 2 0 = 0 := hC 2 0 (by decide)
  have h21 : C 2 1 = 0 := hC 2 1 (by decide)
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- If `C` is upper triangular with unit diagonal `C i i = 1`, so is `wedgeTwo C`. -/
theorem wedgeTwo_diag_eq_one_of_upperTriangular {C : Matrix (Fin 3) (Fin 3) R}
    (hC : ∀ i j : Fin 3, j < i → C i j = 0) (hdiag : ∀ i : Fin 3, C i i = 1) :
    ∀ i : Fin 3, wedgeTwo C i i = 1 := by
  have h10 : C 1 0 = 0 := hC 1 0 (by decide)
  have h20 : C 2 0 = 0 := hC 2 0 (by decide)
  have h21 : C 2 1 = 0 := hC 2 1 (by decide)
  intro i; fin_cases i <;> simp [h10, h20, h21, hdiag 0, hdiag 1, hdiag 2]

/-- For an upper-triangular unipotent matrix `C`, the bottom row of `wedgeTwo C` is `(0, 0, 1)`. -/
theorem wedgeTwo_bottom_row_of_upperTriangular_unipotent {C : Matrix (Fin 3) (Fin 3) R}
    (hC : ∀ i j : Fin 3, j < i → C i j = 0) (hdiag : ∀ i : Fin 3, C i i = 1) :
    wedgeTwo C 2 0 = 0 ∧ wedgeTwo C 2 1 = 0 ∧ wedgeTwo C 2 2 = 1 :=
  ⟨wedgeTwo_upperTriangular hC 2 0 (by decide),
    wedgeTwo_upperTriangular hC 2 1 (by decide),
    wedgeTwo_diag_eq_one_of_upperTriangular hC hdiag 2⟩

/-! ### The first adjugate matrix $\Upsilon^1(A)$ and auxiliary involutive matrices -/

variable (R) in
/-- The $3 \times 3$ anti-diagonal permutation matrix $J$ with $1$ at $(0,2), (1,1), (2,0)$. -/
@[expose, nolint defsWithUnderscore]
def antiDiagThree : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]

variable (R) in
/-- Definitional equation for `Matrix.antiDiagThree`. -/
theorem antiDiagThree_def : antiDiagThree R = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] :=
  rfl

variable (R) in
/-- The $3 \times 3$ alternating sign diagonal matrix $\mathrm{diag}(1, -1, 1)$. -/
@[expose,
  nolint defsWithUnderscore] def altDiagThree : Matrix (Fin 3) (Fin 3) R := diagonal ![1, -1, 1]

variable (R) in
/-- Definitional equation for `Matrix.altDiagThree`. -/
theorem altDiagThree_def : altDiagThree R = diagonal ![1, -1, 1] := rfl

@[simp] theorem antiDiagThree_mul_self : antiDiagThree R * antiDiagThree R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiDiagThree, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem antiDiagThree_transpose : (antiDiagThree R)ᵀ = antiDiagThree R := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem det_antiDiagThree : (antiDiagThree R).det = -1 := by
  simp [antiDiagThree, det_fin_three]

@[simp] theorem altDiagThree_mul_self : altDiagThree R * altDiagThree R = 1 := by
  rw [altDiagThree, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem altDiagThree_transpose : (altDiagThree R)ᵀ = altDiagThree R := by
  rw [altDiagThree, diagonal_transpose]

@[simp] theorem det_altDiagThree : (altDiagThree R).det = -1 := by
  rw [altDiagThree, det_diagonal, Fin.prod_univ_three]; simp

variable (R) in
private def signedAntiDiag : Matrix (Fin 3) (Fin 3) R := altDiagThree R * antiDiagThree R

private theorem signedAntiDiag_def : signedAntiDiag R = altDiagThree R * antiDiagThree R := rfl

private theorem signedAntiDiag_comm : antiDiagThree R * altDiagThree R = signedAntiDiag R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [signedAntiDiag, altDiagThree, antiDiagThree, Matrix.mul_apply, Fin.sum_univ_three]

private theorem signedAntiDiag_mul_self : signedAntiDiag R * signedAntiDiag R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [signedAntiDiag, altDiagThree, antiDiagThree, Matrix.mul_apply, Fin.sum_univ_three]

private theorem signedAntiDiag_transpose : (signedAntiDiag R)ᵀ = signedAntiDiag R := by
  rw [signedAntiDiag_def, transpose_mul, antiDiagThree_transpose, altDiagThree_transpose]
  exact signedAntiDiag_comm

private theorem det_signedAntiDiag : (signedAntiDiag R).det = 1 := by
  rw [signedAntiDiag_def, det_mul, det_altDiagThree, det_antiDiagThree]; ring

/-- The first adjugate matrix $\Upsilon^1(A) \in M_{3 \times 3}(R)$, obtained by reflecting $A$
across the anti-diagonal and alternating signs in checkerboard fashion. -/
@[expose,
  nolint defsWithUnderscore]
def upsilonOne (A : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![A 2 2, -A 1 2, A 0 2], ![-A 2 1, A 1 1, -A 0 1], ![A 2 0, -A 1 0, A 0 0]]

/-- Definitional equation for `Matrix.upsilonOne`. -/
theorem upsilonOne_def (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne A =
      Matrix.of ![![A 2 2, -A 1 2, A 0 2], ![-A 2 1, A 1 1, -A 0 1], ![A 2 0, -A 1 0, A 0 0]] :=
  rfl

section UpsilonOneEntries
variable (A : Matrix (Fin 3) (Fin 3) R)
@[simp, grind =] theorem upsilonOne_zero_zero : upsilonOne A 0 0 = A 2 2 := rfl
@[simp, grind =] theorem upsilonOne_zero_one : upsilonOne A 0 1 = -A 1 2 := rfl
@[simp, grind =] theorem upsilonOne_zero_two : upsilonOne A 0 2 = A 0 2 := rfl
@[simp, grind =] theorem upsilonOne_one_zero : upsilonOne A 1 0 = -A 2 1 := rfl
@[simp, grind =] theorem upsilonOne_one_one : upsilonOne A 1 1 = A 1 1 := rfl
@[simp, grind =] theorem upsilonOne_one_two : upsilonOne A 1 2 = -A 0 1 := rfl
@[simp, grind =] theorem upsilonOne_two_zero : upsilonOne A 2 0 = A 2 0 := rfl
@[simp, grind =] theorem upsilonOne_two_one : upsilonOne A 2 1 = -A 1 0 := rfl
@[simp, grind =] theorem upsilonOne_two_two : upsilonOne A 2 2 = A 0 0 := rfl
end UpsilonOneEntries

/-- Closed-form entry formula `upsilonOne A i j = (-1) ^ (i + j) * A j.rev i.rev`. -/
theorem upsilonOne_apply_eq (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    upsilonOne A i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A j.rev i.rev := by
  fin_cases i <;> fin_cases j <;> (dsimp [Fin.rev]; norm_num)

private theorem upsilonOne_eq_conj_transpose (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne A = signedAntiDiag R * Aᵀ * signedAntiDiag R := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [signedAntiDiag, altDiagThree, antiDiagThree, Matrix.mul_apply, Fin.sum_univ_three]

/-- Conjugation-transpose factorization
$\Upsilon^1(A) = \mathrm{diag}(1, -1, 1)\,(J A^{\mathsf{T}} J)\,\mathrm{diag}(1, -1, 1)$. -/
theorem upsilonOne_eq_altDiagThree_antiDiagThree_conj (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne A =
      altDiagThree R * (antiDiagThree R * Aᵀ * antiDiagThree R) * altDiagThree R := by
  rw [upsilonOne_eq_conj_transpose]
  calc
    signedAntiDiag R * Aᵀ * signedAntiDiag R
      = (altDiagThree R * antiDiagThree R) * Aᵀ * (antiDiagThree R * altDiagThree R) := by
          rw [← signedAntiDiag_def, ← signedAntiDiag_comm]
    _ = altDiagThree R * (antiDiagThree R * Aᵀ * antiDiagThree R) * altDiagThree R := by
          simp only [Matrix.mul_assoc]

/-- `Matrix.upsilonOne` reverses multiplication order:
$\Upsilon^1(A B) = \Upsilon^1(B)\,\Upsilon^1(A)$. -/
theorem upsilonOne_mul (A B : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne (A * B) = upsilonOne B * upsilonOne A := by
  rw [upsilonOne_eq_conj_transpose, upsilonOne_eq_conj_transpose, upsilonOne_eq_conj_transpose,
    transpose_mul]
  calc
    signedAntiDiag R * (Bᵀ * Aᵀ) * signedAntiDiag R
      = signedAntiDiag R * (Bᵀ * ((signedAntiDiag R * signedAntiDiag R) * Aᵀ)) *
          signedAntiDiag R := by rw [signedAntiDiag_mul_self, Matrix.one_mul]
    _ = signedAntiDiag R * Bᵀ * signedAntiDiag R *
          (signedAntiDiag R * Aᵀ * signedAntiDiag R) := by simp only [Matrix.mul_assoc]

/-- The first adjugate of the $3 \times 3$ identity matrix is the identity matrix. -/
@[simp] theorem upsilonOne_one : upsilonOne (1 : Matrix (Fin 3) (Fin 3) R) = 1 := by
  rw [upsilonOne_eq_conj_transpose, transpose_one, Matrix.mul_one, signedAntiDiag_mul_self]

/-- `Matrix.upsilonOne` is an involution: $\Upsilon^1(\Upsilon^1(A)) = A$. -/
@[simp] theorem upsilonOne_upsilonOne (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne (upsilonOne A) = A := by
  rw [upsilonOne_eq_conj_transpose, upsilonOne_eq_conj_transpose, transpose_mul, transpose_mul,
    transpose_transpose, signedAntiDiag_transpose]
  calc
    signedAntiDiag R * (signedAntiDiag R * (A * signedAntiDiag R)) * signedAntiDiag R
      = (signedAntiDiag R * signedAntiDiag R) * A * (signedAntiDiag R * signedAntiDiag R) := by
          simp only [Matrix.mul_assoc]
    _ = A := by rw [signedAntiDiag_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- `Matrix.upsilonOne` preserves determinants: $\det(\Upsilon^1(A)) = \det(A)$. -/
@[simp] theorem det_upsilonOne (A : Matrix (Fin 3) (Fin 3) R) : (upsilonOne A).det = A.det := by
  rw [upsilonOne_eq_conj_transpose, det_mul, det_mul, det_signedAntiDiag, det_transpose,
    one_mul, mul_one]

@[simp] theorem upsilonOne_zero : upsilonOne (0 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  rw [upsilonOne_eq_conj_transpose, transpose_zero, Matrix.mul_zero, Matrix.zero_mul]

@[simp] theorem upsilonOne_add (A B : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne (A + B) = upsilonOne A + upsilonOne B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp] theorem upsilonOne_smul (c : R) (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne (c • A) = c • upsilonOne A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_neg]

variable (R) in
/-- `Matrix.upsilonOne` bundled as a self-inverse $R$-linear equivalence on
`Matrix (Fin 3) (Fin 3) R`. -/
@[nolint defsWithUnderscore]
def upsilonOneLinearEquiv : Matrix (Fin 3) (Fin 3) R ≃ₗ[R] Matrix (Fin 3) (Fin 3) R where
  toFun := upsilonOne
  invFun := upsilonOne
  map_add' := upsilonOne_add
  map_smul' := upsilonOne_smul
  left_inv := upsilonOne_upsilonOne
  right_inv := upsilonOne_upsilonOne

@[simp] theorem upsilonOneLinearEquiv_apply (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOneLinearEquiv R A = upsilonOne A := by rfl

@[simp] theorem upsilonOneLinearEquiv_symm :
    (upsilonOneLinearEquiv R).symm = upsilonOneLinearEquiv R := by rfl

/-- Applying the first adjugate $\Upsilon^1$ to the second wedge product $\Lambda^2(A)$ recovers
the classical adjugate matrix $\mathrm{adj}(A)$. -/
theorem upsilonOne_wedgeTwo_eq_adjugate (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne (wedgeTwo A) = A.adjugate := by
  ext i j
  rw [upsilonOne_apply_eq, wedgeTwo_eq_det_submatrix, adjugate_fin_succ_eq_det_submatrix,
    add_comm (i : ℕ) (j : ℕ)]
  have hrev (k : Fin 3) : (finThreePair k.rev : Fin 2 → Fin 3) = k.succAbove := by
    rw [finThreePair_def, Fin.rev_rev, Fin.coe_succAboveOrderEmb]
  rw [hrev j, hrev i]

/-- Applying $\Upsilon^1$ to the classical adjugate $\mathrm{adj}(A)$ yields $\Lambda^2(A)$. -/
theorem upsilonOne_adjugate_eq_wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne A.adjugate = wedgeTwo A := by
  rw [← upsilonOne_wedgeTwo_eq_adjugate, upsilonOne_upsilonOne]

/-- Right first-adjugate product relation $\Lambda^2(A)\,\Upsilon^1(A) = \det(A)\,I_3$. -/
theorem wedgeTwo_mul_upsilonOne (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeTwo A * upsilonOne A = A.det • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [← upsilonOne_adjugate_eq_wedgeTwo, ← upsilonOne_mul, mul_adjugate, upsilonOne_smul,
    upsilonOne_one]

/-- Left first-adjugate product relation $\Upsilon^1(A)\,\Lambda^2(A) = \det(A)\,I_3$. -/
theorem upsilonOne_mul_wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) :
    upsilonOne A * wedgeTwo A = A.det • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [← upsilonOne_adjugate_eq_wedgeTwo, ← upsilonOne_mul, adjugate_mul, upsilonOne_smul,
    upsilonOne_one]

/-- The determinant of the second wedge product matrix $\Lambda^2(A)$ equals $\det(A)^2$. -/
@[simp] theorem det_wedgeTwo (A : Matrix (Fin 3) (Fin 3) R) : (wedgeTwo A).det = A.det ^ 2 := by
  rw [← upsilonOne_adjugate_eq_wedgeTwo, det_upsilonOne, det_adjugate, Fintype.card_fin]

end WedgeProduct

end Matrix

end Papers.arxiv_2306_12615

end
