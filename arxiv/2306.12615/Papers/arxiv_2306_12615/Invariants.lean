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

public import Papers.arxiv_2306_12615.CongruenceSubgroups

/-!
# Orbit Space $\Gamma_\infty(3) \backslash \Gamma(3)$ and $\Lambda^1, \Lambda^2$ Wedge Invariants

This module formalizes Subsection 2.1 of Yao Ming Chan, *Wedge product matrices and orbits of
principal congruence subgroups* (`arXiv:2306.12615`, `main.tex`):
the left-coset orbit space $\Gamma_\infty(3) \backslash \Gamma(3)$, the $\Lambda^1$ and $\Lambda^2$
orbit invariants $\mathrm{Inv}(A) = (A_1, B_1, C_1, A_2, B_2, C_2)$, the Bump–Hoffstein bottom-row
bridge, the invariant conditions `(I1)`–`(I4)`, admissibility of $\mathrm{Inv}(A)$ for
$A \in \Gamma(3)$, characterization of equal $\Gamma_\infty(3)$-orbits by $\mathrm{Inv}(A) =
\mathrm{Inv}(B)$, and injectivity of the induced map on $\Gamma_\infty(3) \backslash \Gamma(3)$,
along with arithmetic forcing lemmas for the five invariant loci.

## Main declarations

* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.gammaInftyThreeSubgroup`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.gammaInftyLeftCoset`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.GammaThreeOrbitSpace`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.toGammaThreeOrbitSpace`: orbit space
  $\Gamma_\infty(3) \backslash \Gamma(3)$ and left-coset equivalence.
* `Papers.arxiv_2306_12615.Matrix.wedgeInvariants`,
  `Papers.arxiv_2306_12615.Matrix.wedgeInvariants_mul_of_upperTriangular_unipotent`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitInvariants`,
  `Matrix.SpecialLinearGroup.orbitInvariants_mul_of_mem_gammaInftyThree`,
  `Matrix.SpecialLinearGroup.orbitInvariants_eq_bumpHoffstein_bottom_rows`:
  $\Lambda^1$ and $\Lambda^2$ invariants, unipotent left-invariance, and Bump–Hoffstein bridge.
* `Papers.arxiv_2306_12615.EisensteinInt.IsOrbitInvariant`,
  `Papers.arxiv_2306_12615.EisensteinInt.IsOrbitInvariant.dvd_A₂_of_gcdTwo`,
  `Papers.arxiv_2306_12615.EisensteinInt.IsOrbitInvariant.case_five_forces`,
  `Papers.arxiv_2306_12615.EisensteinInt.IsOrbitInvariant.case_four_forces`: invariant conditions
  `(I1)`–`(I4)` and arithmetic forcing lemmas.
* `Matrix.SpecialLinearGroup.isOrbitInvariant_orbitInvariants`,
  `Matrix.SpecialLinearGroup.gammaInftyLeftCoset_eq_iff_orbitInvariants_eq`,
  `Matrix.SpecialLinearGroup.orbitSpaceInvariants`,
  `Matrix.SpecialLinearGroup.orbitSpaceInvariants_injective`: admissibility,
  orbit separation, and injectivity on $\Gamma_\infty(3) \backslash \Gamma(3)$.

## Source correspondence

* Subsection 2.1 (Definition 2.1, lines 362–375):
  `Matrix.SpecialLinearGroup.gammaInftyThreeSubgroup`,
  `Matrix.SpecialLinearGroup.gammaInftyLeftCoset`,
  `Matrix.SpecialLinearGroup.GammaThreeOrbitSpace`,
  `Matrix.SpecialLinearGroup.toGammaThreeOrbitSpace`.
* Subsection 2.1 (Definition 2.3, Eqs. (2.5)–(2.6), & Remark 2.4, lines 437–460 & 605–638):
  `Matrix.wedgeInvariants`, `Matrix.SpecialLinearGroup.orbitInvariants`,
  `Matrix.SpecialLinearGroup.orbitInvariants_eq_bumpHoffstein_bottom_rows`.
* Subsection 2.1 (Definition 2.4, Eqs. (I1)–(I4), lines 465–603):
  `EisensteinInt.IsOrbitInvariant`, `Matrix.SpecialLinearGroup.isOrbitInvariant_orbitInvariants`,
  `Matrix.SpecialLinearGroup.gammaInftyLeftCoset_eq_iff_orbitInvariants_eq`,
  `Matrix.SpecialLinearGroup.orbitSpaceInvariants`,
  `Matrix.SpecialLinearGroup.orbitSpaceInvariants_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace Matrix
open _root_.Matrix

/-! ### $\Lambda^1$ and $\Lambda^2$ invariants at the matrix level -/

section WedgeInvariants

variable {R : Type*} [CommRing R]

/-- The 6-tuple of $\Lambda^1$ and $\Lambda^2$ invariants
$\mathrm{Inv}(A) = (A_{2,0}, A_{2,1}, A_{2,2}, \Lambda^2(A)_{2,0}, \Lambda^2(A)_{2,1},
\Lambda^2(A)_{2,2}) \in R^6$ formed by the bottom rows of $A$ and $\Lambda^2(A)$. -/
@[expose,
  nolint defsWithUnderscore]
def wedgeInvariants (A : Matrix (Fin 3) (Fin 3) R) : R × R × R × R × R × R :=
  (A 2 0, A 2 1, A 2 2, Matrix.wedgeTwo A 2 0, Matrix.wedgeTwo A 2 1, Matrix.wedgeTwo A 2 2)

/-- Definitional equation for `Matrix.wedgeInvariants`. -/
theorem wedgeInvariants_def (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeInvariants A =
      (A 2 0, A 2 1, A 2 2,
        Matrix.wedgeTwo A 2 0, Matrix.wedgeTwo A 2 1, Matrix.wedgeTwo A 2 2) := rfl

/-- The $\Lambda^1$ and $\Lambda^2$ invariants of the $3 \times 3$ identity matrix equal
`(0, 0, 1, 0, 0, 1)`. -/
@[simp] theorem wedgeInvariants_one :
    wedgeInvariants (1 : Matrix (Fin 3) (Fin 3) R) = (0, 0, 1, 0, 0, 1) := by
  rw [wedgeInvariants_def, Matrix.wedgeTwo_one]
  simp

private theorem mul_two_apply_of_bottom_row {M B : Matrix (Fin 3) (Fin 3) R}
    (h0 : M 2 0 = 0) (h1 : M 2 1 = 0) (h2 : M 2 2 = 1) (j : Fin 3) :
    (M * B) 2 j = B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2]
  ring

/-- Left-multiplying $A \in M_{3 \times 3}(R)$ by an upper-triangular unipotent matrix $U$ preserves
`Matrix.wedgeInvariants`. -/
theorem wedgeInvariants_mul_of_upperTriangular_unipotent {U : Matrix (Fin 3) (Fin 3) R}
    (hU : ∀ i j : Fin 3, j < i → U i j = 0) (hdiag : ∀ i : Fin 3, U i i = 1)
    (A : Matrix (Fin 3) (Fin 3) R) :
    wedgeInvariants (U * A) = wedgeInvariants A := by
  have hU0 : U 2 0 = 0 := hU 2 0 (by decide)
  have hU1 : U 2 1 = 0 := hU 2 1 (by decide)
  have hU2 : U 2 2 = 1 := hdiag 2
  obtain ⟨hw0, hw1, hw2⟩ := Matrix.wedgeTwo_bottom_row_of_upperTriangular_unipotent hU hdiag
  rw [wedgeInvariants_def, wedgeInvariants_def, Matrix.wedgeTwo_mul,
    mul_two_apply_of_bottom_row hU0 hU1 hU2,
    mul_two_apply_of_bottom_row hU0 hU1 hU2,
    mul_two_apply_of_bottom_row hU0 hU1 hU2,
    mul_two_apply_of_bottom_row hw0 hw1 hw2,
    mul_two_apply_of_bottom_row hw0 hw1 hw2,
    mul_two_apply_of_bottom_row hw0 hw1 hw2]

end WedgeInvariants

namespace SpecialLinearGroup
open _root_.Matrix.SpecialLinearGroup

/-! ### The orbit space $\Gamma_\infty(3) \backslash \Gamma(3)$ -/

/-- $\Gamma_\infty(3)$ realized as a subgroup of $\Gamma(3)$ via `Subgroup.subgroupOf`. -/
@[nolint defsWithUnderscore] def gammaInftyThreeSubgroup : Subgroup gammaThree :=
  gammaInftyThree.subgroupOf gammaThree

/-- Definitional equation for `Matrix.SpecialLinearGroup.gammaInftyThreeSubgroup`. -/
theorem gammaInftyThreeSubgroup_def :
    gammaInftyThreeSubgroup = gammaInftyThree.subgroupOf gammaThree := by rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.gammaInftyThreeSubgroup`. -/
@[simp, grind =] theorem mem_gammaInftyThreeSubgroup_iff (A : gammaThree) :
    A ∈ gammaInftyThreeSubgroup ↔
      (A : SpecialLinearGroup (Fin 3) EisensteinInt) ∈ gammaInftyThree := by rfl

/-- The left $\Gamma_\infty(3)$-orbit
$\Gamma_\infty(3) \cdot A = \{C A \mid C \in \Gamma_\infty(3)\}$ of a matrix
$A \in \mathrm{SL}_3(\mathbb{Z}[\omega])$. -/
@[nolint defsWithUnderscore]
def gammaInftyLeftCoset (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    Set (SpecialLinearGroup (Fin 3) EisensteinInt) :=
  {B | ∃ C ∈ gammaInftyThree, C * A = B}

/-- Definitional equation for `Matrix.SpecialLinearGroup.gammaInftyLeftCoset`. -/
theorem gammaInftyLeftCoset_def (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    gammaInftyLeftCoset A = {B | ∃ C ∈ gammaInftyThree, C * A = B} := by rfl

/-- Membership criterion for `Matrix.SpecialLinearGroup.gammaInftyLeftCoset`. -/
@[grind =] theorem mem_gammaInftyLeftCoset_iff
    {A B : SpecialLinearGroup (Fin 3) EisensteinInt} :
    B ∈ gammaInftyLeftCoset A ↔ ∃ C ∈ gammaInftyThree, C * A = B := by rfl

/-- Every matrix $A \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ belongs to its own
$\Gamma_\infty(3)$-orbit `gammaInftyLeftCoset A`. -/
theorem mem_gammaInftyLeftCoset_self (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    A ∈ gammaInftyLeftCoset A := by
  exact ⟨1, gammaInftyThree.one_mem, one_mul A⟩

/-- Left-multiplying $A$ by $C \in \Gamma_\infty(3)$ preserves `gammaInftyLeftCoset`. -/
theorem gammaInftyLeftCoset_mul_of_mem_gammaInftyThree
    {C : SpecialLinearGroup (Fin 3) EisensteinInt} (hC : C ∈ gammaInftyThree)
    (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    gammaInftyLeftCoset (C * A) = gammaInftyLeftCoset A := by
  ext B
  simp only [mem_gammaInftyLeftCoset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D * C, gammaInftyThree.mul_mem hD hC, mul_assoc D C A⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨D * C⁻¹, gammaInftyThree.mul_mem hD (gammaInftyThree.inv_mem hC), by simp [mul_assoc]⟩

/-- Two left $\Gamma_\infty(3)$-orbits coincide if and only if $B A^{-1} \in \Gamma_\infty(3)$. -/
theorem gammaInftyLeftCoset_eq_iff {A B : SpecialLinearGroup (Fin 3) EisensteinInt} :
    gammaInftyLeftCoset A = gammaInftyLeftCoset B ↔ B * A⁻¹ ∈ gammaInftyThree := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := (mem_gammaInftyLeftCoset_iff.mp (h ▸ mem_gammaInftyLeftCoset_self B))
    simpa [mul_assoc] using hC
  · have hBA : (B * A⁻¹) * A = B := inv_mul_cancel_right B A
    rw [← hBA]
    exact (gammaInftyLeftCoset_mul_of_mem_gammaInftyThree h A).symm

/-- **The matrix orbit space $\Gamma_\infty(3) \backslash \Gamma(3)$**, realized as the genuine
quotient of $\Gamma(3)$ by left multiplication of $\Gamma_\infty(3)$
(`QuotientGroup.rightRel gammaInftyThreeSubgroup`). -/
@[nolint defsWithUnderscore] abbrev GammaThreeOrbitSpace : Type :=
  Quotient (QuotientGroup.rightRel gammaInftyThreeSubgroup)

/-- Canonical projection $\Gamma(3) \to \Gamma_\infty(3) \backslash \Gamma(3)$ sending $A$ to its
orbit $\Gamma_\infty(3) \cdot A$. -/
@[nolint defsWithUnderscore] def toGammaThreeOrbitSpace (A : gammaThree) : GammaThreeOrbitSpace :=
  Quotient.mk'' A

/-- Definitional equation for `Matrix.SpecialLinearGroup.toGammaThreeOrbitSpace`. -/
theorem toGammaThreeOrbitSpace_def (A : gammaThree) :
    toGammaThreeOrbitSpace A = Quotient.mk'' A := by rfl

/-- The orbit projection `toGammaThreeOrbitSpace` is surjective onto `GammaThreeOrbitSpace`. -/
theorem toGammaThreeOrbitSpace_surjective : Function.Surjective toGammaThreeOrbitSpace :=
  Quotient.mk''_surjective

/-- Two elements of $\Gamma(3)$ project to the same point of `GammaThreeOrbitSpace` if and only if
their $\Gamma_\infty(3)$-cosets in $\mathrm{SL}_3(\mathbb{Z}[\omega])$ are equal. -/
@[simp] theorem toGammaThreeOrbitSpace_eq_iff {A B : gammaThree} :
    toGammaThreeOrbitSpace A = toGammaThreeOrbitSpace B ↔
      gammaInftyLeftCoset (A : SpecialLinearGroup (Fin 3) EisensteinInt) =
        gammaInftyLeftCoset (B : SpecialLinearGroup (Fin 3) EisensteinInt) := by
  rw [toGammaThreeOrbitSpace_def, toGammaThreeOrbitSpace_def, Quotient.eq'',
    QuotientGroup.rightRel_apply, mem_gammaInftyThreeSubgroup_iff, Subgroup.coe_mul,
    Subgroup.coe_inv, gammaInftyLeftCoset_eq_iff]

/-! ### `orbitInvariants` on $\mathrm{SL}_3(R)$ -/

section OrbitInvariantsSL3

variable {R : Type*} [CommRing R]

/-- The $\Lambda^1$ and $\Lambda^2$ orbit invariants $\mathrm{Inv}(A) \in R^6$ of a matrix
$A \in \mathrm{SL}_3(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def orbitInvariants (A : SpecialLinearGroup (Fin 3) R) : R × R × R × R × R × R :=
  Matrix.wedgeInvariants (A : Matrix (Fin 3) (Fin 3) R)

/-- Definitional equation for `Matrix.SpecialLinearGroup.orbitInvariants`. -/
theorem orbitInvariants_def (A : SpecialLinearGroup (Fin 3) R) :
    orbitInvariants A = Matrix.wedgeInvariants (A : Matrix (Fin 3) (Fin 3) R) := rfl

/-- `orbitInvariants 1 = (0, 0, 1, 0, 0, 1)`. -/
@[simp] theorem orbitInvariants_one :
    orbitInvariants (1 : SpecialLinearGroup (Fin 3) R) = (0, 0, 1, 0, 0, 1) := by
  rw [orbitInvariants_def, coe_one, Matrix.wedgeInvariants_one]

/-- Left-multiplication by `mkUpperUnipotent α β γ` leaves `orbitInvariants` unchanged. -/
@[simp] theorem orbitInvariants_mkUpperUnipotent_mul
    (α β γ : R) (A : SpecialLinearGroup (Fin 3) R) :
    orbitInvariants (mkUpperUnipotent α β γ * A) = orbitInvariants A := by
  rw [orbitInvariants_def, orbitInvariants_def, coe_mul]
  refine Matrix.wedgeInvariants_mul_of_upperTriangular_unipotent (fun i j hij ↦ ?_) (fun i ↦ ?_) _
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · fin_cases i <;> simp

/-- **Bump–Hoffstein bottom-row bridge for `orbitInvariants`.** For every $A \in \mathrm{SL}_3(R)$,
`orbitInvariants A` consists of the bottom row of $A$ followed by the bottom row of the
Bump–Hoffstein involution ${}^\iota A$ with its middle `(2, 1)` entry negated. -/
theorem orbitInvariants_eq_bumpHoffstein_bottom_rows (A : SpecialLinearGroup (Fin 3) R) :
    orbitInvariants A =
      ((A : Matrix (Fin 3) (Fin 3) R) 2 0,
        (A : Matrix (Fin 3) (Fin 3) R) 2 1,
        (A : Matrix (Fin 3) (Fin 3) R) 2 2,
        (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 0,
        -((bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 1),
        (bumpHoffsteinInvolution A : Matrix (Fin 3) (Fin 3) R) 2 2) := by
  obtain ⟨h0, h1, h2⟩ := wedgeTwo_bottom_row_bumpHoffsteinInvolution A
  rw [orbitInvariants_def, Matrix.wedgeInvariants_def, h0, h1, h2]

/-- Over any commutative ring $R$, two matrices $A, B \in \mathrm{SL}_3(R)$ have equal
`orbitInvariants` if and only if $B = u(\alpha, \beta, \gamma) A$ for some upper-triangular
unipotent matrix $u(\alpha, \beta, \gamma)$. -/
theorem orbitInvariants_eq_iff_exists_mkUpperUnipotent_mul
    {A B : SpecialLinearGroup (Fin 3) R} :
    orbitInvariants A = orbitInvariants B ↔
      ∃ α β γ : R, mkUpperUnipotent α β γ * A = B := by
  refine ⟨fun hinv ↦ ?_, fun ⟨α, β, γ, h⟩ ↦ by rw [← h, orbitInvariants_mkUpperUnipotent_mul]⟩
  let M : Matrix (Fin 3) (Fin 3) R := A
  let N : Matrix (Fin 3) (Fin 3) R := B
  rw [orbitInvariants_def, orbitInvariants_def,
    Matrix.wedgeInvariants_def, Matrix.wedgeInvariants_def] at hinv
  have h20 : M 2 0 = N 2 0 := congrArg Prod.fst hinv
  have h21 : M 2 1 = N 2 1 := congrArg (fun x ↦ x.2.1) hinv
  have h22 : M 2 2 = N 2 2 := congrArg (fun x ↦ x.2.2.1) hinv
  have hw20 : Matrix.wedgeTwo M 2 0 = Matrix.wedgeTwo N 2 0 :=
    congrArg (fun x ↦ x.2.2.2.1) hinv
  have hw21 : Matrix.wedgeTwo M 2 1 = Matrix.wedgeTwo N 2 1 :=
    congrArg (fun x ↦ x.2.2.2.2.1) hinv
  have hw22 : Matrix.wedgeTwo M 2 2 = Matrix.wedgeTwo N 2 2 :=
    congrArg (fun x ↦ x.2.2.2.2.2) hinv
  let D : SpecialLinearGroup (Fin 3) R := B * A⁻¹
  let MD : Matrix (Fin 3) (Fin 3) R := D
  have hMD : MD = N * Matrix.upsilonOne (Matrix.wedgeTwo M) := by
    change ((B * A⁻¹ : SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = _
    rw [coe_mul, SpecialLinearGroup.coe_inv, ← Matrix.upsilonOne_wedgeTwo_eq_adjugate]
  have hd10 : MD 1 0 = 0 := by
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.upsilonOne_zero_zero, Matrix.upsilonOne_one_zero, Matrix.upsilonOne_two_zero,
      hw22, hw21, hw20, Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
    ring
  have hd20 : MD 2 0 = 0 := by
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.upsilonOne_zero_zero, Matrix.upsilonOne_one_zero, Matrix.upsilonOne_two_zero,
      ← h20, ← h21, ← h22,
      Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
    ring
  have hd21 : MD 2 1 = 0 := by
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.upsilonOne_zero_one, Matrix.upsilonOne_one_one, Matrix.upsilonOne_two_one,
      ← h20, ← h21, ← h22,
      Matrix.wedgeTwo_one_zero, Matrix.wedgeTwo_one_one, Matrix.wedgeTwo_one_two]
    ring
  have hdetA : M.det = 1 := A.det_coe
  rw [det_fin_three] at hdetA
  have hd22 : MD 2 2 = 1 := by
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.upsilonOne_zero_two, Matrix.upsilonOne_one_two, Matrix.upsilonOne_two_two,
      ← h20, ← h21, ← h22,
      Matrix.wedgeTwo_zero_zero, Matrix.wedgeTwo_zero_one, Matrix.wedgeTwo_zero_two]
    linear_combination hdetA
  have hd11 : MD 1 1 = 1 := by
    have hexpand :
        N 1 0 * (-Matrix.wedgeTwo M 1 2) + N 1 1 * Matrix.wedgeTwo M 1 1 +
          N 1 2 * (-Matrix.wedgeTwo M 1 0) =
        M 0 0 * Matrix.wedgeTwo N 2 2 - M 0 1 * Matrix.wedgeTwo N 2 1 +
          M 0 2 * Matrix.wedgeTwo N 2 0 := by
      rw [Matrix.wedgeTwo_one_zero, Matrix.wedgeTwo_one_one, Matrix.wedgeTwo_one_two,
        Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two,
        h20, h21, h22]
      ring
    rw [hMD, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.upsilonOne_zero_one, Matrix.upsilonOne_one_one, Matrix.upsilonOne_two_one, hexpand,
      ← hw20, ← hw21, ← hw22,
      Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
    linear_combination hdetA
  have hd00 : MD 0 0 = 1 := by
    have hdetD : MD.det = 1 := D.det_coe
    rw [det_fin_three, hd10, hd20, hd21, hd11, hd22] at hdetD
    linear_combination hdetD
  have hD_eq : D = mkUpperUnipotent (MD 0 1) (MD 0 2) (MD 1 2) := by
    apply Subtype.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [MD, hd00, hd10, hd11, hd20, hd21, hd22]
  exact ⟨MD 0 1, MD 0 2, MD 1 2, by rw [← hD_eq]; exact inv_mul_cancel_right B A⟩

end OrbitInvariantsSL3

/-- Left-multiplication by any $C \in \Gamma_\infty(3)$ preserves `orbitInvariants`. -/
theorem orbitInvariants_mul_of_mem_gammaInftyThree
    {C : SpecialLinearGroup (Fin 3) EisensteinInt} (hC : C ∈ gammaInftyThree)
    (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    orbitInvariants (C * A) = orbitInvariants A := by
  obtain ⟨_, hU, hdiag⟩ := (mem_gammaInftyThree_iff_unipotent C).mp hC
  rw [orbitInvariants_def, orbitInvariants_def, coe_mul]
  exact Matrix.wedgeInvariants_mul_of_upperTriangular_unipotent (fun _ _ hij ↦ hU hij) hdiag _

/-- Left-multiplication by any $u \in U(3)$ (`unipotentModThree`) preserves `orbitInvariants`. -/
theorem orbitInvariants_mul_of_mem_unipotentModThree
    {u : SpecialLinearGroup (Fin 3) EisensteinInt} (hu : u ∈ unipotentModThree)
    (A : SpecialLinearGroup (Fin 3) EisensteinInt) :
    orbitInvariants (u * A) = orbitInvariants A := by
  rw [unipotentModThree_def] at hu
  obtain ⟨α, β, γ, _, _, _, rfl⟩ := hu
  exact orbitInvariants_mkUpperUnipotent_mul α β γ A

end SpecialLinearGroup

end Matrix

namespace EisensteinInt
open _root_.EisensteinInt

/-! ### Invariant conditions `(I1)`–`(I4)` and arithmetic forcing lemmas -/

/-- **The $\Gamma_\infty(3) \backslash \Gamma(3)$ invariant conditions `(I1)`–`(I4)`** on a 6-tuple
$S = (A_1, B_1, C_1, A_2, B_2, C_2) \in \mathbb{Z}[\omega]^6$:
* `(I1)` $A_1 \equiv A_2 \equiv B_1 \equiv B_2 \equiv 0 \pmod{3\mathfrak{o}}$,
* `(I2)` $C_1 \equiv C_2 \equiv 1 \pmod{3\mathfrak{o}}$,
* `(I3)` $\gcd(A_1, B_1, C_1) = \gcd(A_2, B_2, C_2) = 1$,
* `(I4)` $A_1 C_2 - B_1 B_2 + C_1 A_2 = 0$. -/
@[nolint defsWithUnderscore] def IsOrbitInvariant
    (S : EisensteinInt × EisensteinInt × EisensteinInt ×
      EisensteinInt × EisensteinInt × EisensteinInt) : Prop :=
  ((3 : EisensteinInt) ∣ S.1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.1 ∧
      (3 : EisensteinInt) ∣ S.2.1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.2.1) ∧
    ((3 : EisensteinInt) ∣ S.2.2.1 - 1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.2.2 - 1) ∧
    (gcdThree S.1 S.2.1 S.2.2.1 = 1 ∧ gcdThree S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2 = 1) ∧
    S.1 * S.2.2.2.2.2 - S.2.1 * S.2.2.2.2.1 + S.2.2.1 * S.2.2.2.1 = 0

/-- Definitional equation for `EisensteinInt.IsOrbitInvariant`. -/
theorem isOrbitInvariant_def
    (S : EisensteinInt × EisensteinInt × EisensteinInt ×
      EisensteinInt × EisensteinInt × EisensteinInt) :
    IsOrbitInvariant S =
      (((3 : EisensteinInt) ∣ S.1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.1 ∧
          (3 : EisensteinInt) ∣ S.2.1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.2.1) ∧
        ((3 : EisensteinInt) ∣ S.2.2.1 - 1 ∧ (3 : EisensteinInt) ∣ S.2.2.2.2.2 - 1) ∧
        (gcdThree S.1 S.2.1 S.2.2.1 = 1 ∧ gcdThree S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2 = 1) ∧
        S.1 * S.2.2.2.2.2 - S.2.1 * S.2.2.2.2.1 + S.2.2.1 * S.2.2.2.1 = 0) := by rfl

/-- Explicit tuple characterization of `EisensteinInt.IsOrbitInvariant`. -/
@[grind =] theorem isOrbitInvariant_mk_iff (A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt) :
    IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ↔
      ((3 : EisensteinInt) ∣ A₁ ∧ (3 : EisensteinInt) ∣ A₂ ∧
          (3 : EisensteinInt) ∣ B₁ ∧ (3 : EisensteinInt) ∣ B₂) ∧
        ((3 : EisensteinInt) ∣ C₁ - 1 ∧ (3 : EisensteinInt) ∣ C₂ - 1) ∧
        (gcdThree A₁ B₁ C₁ = 1 ∧ gcdThree A₂ B₂ C₂ = 1) ∧
        A₁ * C₂ - B₁ * B₂ + C₁ * A₂ = 0 := by rfl

/-- Equivalence of condition `(I3)` with unit-ideal generation
`Ideal.span {A₁, B₁, C₁} = ⊤ ∧ Ideal.span {A₂, B₂, C₂} = ⊤`. -/
theorem gcdThree_eq_one_and_gcdThree_eq_one_iff_span_eq_top
    (A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt) :
    (gcdThree A₁ B₁ C₁ = 1 ∧ gcdThree A₂ B₂ C₂ = 1) ↔
      (Ideal.span ({A₁, B₁, C₁} : Set EisensteinInt) = ⊤ ∧
        Ideal.span ({A₂, B₂, C₂} : Set EisensteinInt) = ⊤) := by
  rw [gcdThree_eq_one_iff, gcdThree_eq_one_iff]

/-- Reformulation of `EisensteinInt.IsOrbitInvariant` with `(I3)` expressed via `Ideal.span = ⊤`. -/
theorem isOrbitInvariant_iff_span_eq_top (A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt) :
    IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂) ↔
      ((3 : EisensteinInt) ∣ A₁ ∧ (3 : EisensteinInt) ∣ A₂ ∧
          (3 : EisensteinInt) ∣ B₁ ∧ (3 : EisensteinInt) ∣ B₂) ∧
        ((3 : EisensteinInt) ∣ C₁ - 1 ∧ (3 : EisensteinInt) ∣ C₂ - 1) ∧
        (Ideal.span ({A₁, B₁, C₁} : Set EisensteinInt) = ⊤ ∧
          Ideal.span ({A₂, B₂, C₂} : Set EisensteinInt) = ⊤) ∧
        A₁ * C₂ - B₁ * B₂ + C₁ * A₂ = 0 := by
  rw [isOrbitInvariant_mk_iff, gcdThree_eq_one_and_gcdThree_eq_one_iff_span_eq_top]

/-- The identity invariant tuple `(0, 0, 1, 0, 0, 1)` satisfies `EisensteinInt.IsOrbitInvariant`. -/
theorem isOrbitInvariant_base : IsOrbitInvariant (0, 0, 1, 0, 0, 1) := by
  have hgcd : gcdThree (0 : EisensteinInt) 0 1 = 1 :=
    gcdThree_eq_one_of_bezout (x := 0) (y := 0) (z := 1) (by ring)
  simp [isOrbitInvariant_mk_iff, hgcd]

/-- **Divisibility forcing $\gcd(A_1, B_1) \mid A_2$.** Under
`IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)`, Bézout's identity for `(I3)` combined with the
Plücker relation `(I4)` forces `gcdTwo A₁ B₁ ∣ A₂`. -/
theorem IsOrbitInvariant.dvd_A₂_of_gcdTwo {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (h : IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) : gcdTwo A₁ B₁ ∣ A₂ := by
  rw [isOrbitInvariant_mk_iff] at h
  obtain ⟨_, _, ⟨hgcd1, _⟩, hI4⟩ := h
  obtain ⟨μ, δ, ε, hbez⟩ := exists_bezout_of_gcdThree_eq_one hgcd1
  have hA₂ : A₂ = A₁ * (μ * A₂ - ε * C₂) + B₁ * (δ * A₂ + ε * B₂) := by
    linear_combination -A₂ * hbez + ε * hI4
  rw [hA₂]
  exact dvd_add (dvd_mul_of_dvd_left (gcdTwo_dvd_left A₁ B₁) _)
    (dvd_mul_of_dvd_left (gcdTwo_dvd_right A₁ B₁) _)

/-- Under `IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)`, $3 \mid \gcd(A_1, B_1)$ in
$\mathbb{Z}[\omega]$. -/
theorem IsOrbitInvariant.three_dvd_gcdTwo {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (h : IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) :
    (3 : EisensteinInt) ∣ gcdTwo A₁ B₁ := by
  rw [isOrbitInvariant_mk_iff] at h
  exact dvd_gcdTwo h.1.1 h.1.2.2.1

/-- Under `IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)`, $\gcd(A_1, B_1)$ and $C_1$ are coprime. -/
theorem IsOrbitInvariant.isCoprime_gcdTwo_C₁ {A₁ B₁ C₁ A₂ B₂ C₂ : EisensteinInt}
    (h : IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) :
    IsCoprime (gcdTwo A₁ B₁) C₁ := by
  rw [isOrbitInvariant_mk_iff] at h
  rw [← gcdTwo_eq_one_iff, ← gcdThree_def]
  exact h.2.2.1.1

/-- **Boundary forcing when $A_1 = B_1 = 0$.** Whenever $A_1 = 0$ and $B_1 = 0$, the invariant
conditions `(I1)`–`(I4)` automatically force $C_1 = 1$, $A_2 = 0$, and `IsCoprime B₂ C₂` — in
particular establishing that no admissible tuple has $A_1 = B_1 = 0$ and $A_2 \ne 0$. -/
theorem IsOrbitInvariant.case_five_forces {C₁ A₂ B₂ C₂ : EisensteinInt}
    (h : IsOrbitInvariant (0, 0, C₁, A₂, B₂, C₂)) :
    C₁ = 1 ∧ A₂ = 0 ∧ IsCoprime B₂ C₂ := by
  rw [isOrbitInvariant_mk_iff] at h
  obtain ⟨_, ⟨hC₁_mod, _⟩, ⟨hgcd1, hgcd2⟩, hI4⟩ := h
  obtain ⟨x₁, y₁, z₁, hbez1⟩ := exists_bezout_of_gcdThree_eq_one hgcd1
  have huC₁ : IsUnit C₁ := IsUnit.of_mul_eq_one z₁ (by linear_combination hbez1)
  have hC₁ : C₁ = 1 := eq_one_of_isUnit_of_three_dvd_sub_one huC₁ hC₁_mod
  have hA₂ : A₂ = 0 := by rw [hC₁] at hI4; linear_combination hI4
  rw [hA₂] at hgcd2
  obtain ⟨x₂, y₂, z₂, hbez2⟩ := exists_bezout_of_gcdThree_eq_one hgcd2
  exact ⟨hC₁, hA₂, ⟨y₂, z₂, by linear_combination hbez2⟩⟩

/-- **Boundary forcing when $A_1 = A_2 = 0$ and $B_1 \ne 0$.** Whenever $A_1 = 0$, $A_2 = 0$, and
$B_1 \ne 0$, the invariant conditions `(I1)`–`(I4)` force $B_2 = 0$, $C_2 = 1$, and
`IsCoprime B₁ C₁`. -/
theorem IsOrbitInvariant.case_four_forces {B₁ C₁ B₂ C₂ : EisensteinInt}
    (h : IsOrbitInvariant (0, B₁, C₁, 0, B₂, C₂)) (hB₁ : B₁ ≠ 0) :
    B₂ = 0 ∧ C₂ = 1 ∧ IsCoprime B₁ C₁ := by
  rw [isOrbitInvariant_mk_iff] at h
  obtain ⟨_, ⟨_, hC₂_mod⟩, ⟨hgcd1, hgcd2⟩, hI4⟩ := h
  have hmul0 : B₁ * B₂ = 0 := by linear_combination -hI4
  have hB₂ : B₂ = 0 := (mul_eq_zero.mp hmul0).resolve_left hB₁
  rw [hB₂] at hgcd2
  obtain ⟨x₂, y₂, z₂, hbez2⟩ := exists_bezout_of_gcdThree_eq_one hgcd2
  have huC₂ : IsUnit C₂ := IsUnit.of_mul_eq_one z₂ (by linear_combination hbez2)
  have hC₂ : C₂ = 1 := eq_one_of_isUnit_of_three_dvd_sub_one huC₂ hC₂_mod
  obtain ⟨x₁, y₁, z₁, hbez1⟩ := exists_bezout_of_gcdThree_eq_one hgcd1
  exact ⟨hB₂, hC₂, ⟨y₁, z₁, by linear_combination hbez1⟩⟩

end EisensteinInt

namespace Matrix.SpecialLinearGroup
open _root_.Matrix _root_.Matrix.SpecialLinearGroup

/-! ### Admissibility, orbit separation, and the induced orbit-space invariant map -/

/-- **Admissibility of $\Gamma(3)$ wedge invariants.** For every matrix $A \in \Gamma(3)$, its
6-tuple of $\Lambda^1$ and $\Lambda^2$ invariants $\mathrm{Inv}(A)$ satisfies `(I1)`–`(I4)`
(`EisensteinInt.IsOrbitInvariant`). -/
theorem isOrbitInvariant_orbitInvariants {A : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ gammaThree) :
    EisensteinInt.IsOrbitInvariant (orbitInvariants A) := by
  let M : Matrix (Fin 3) (Fin 3) EisensteinInt := A
  have hW : SpecialLinearGroup.wedgeTwo A ∈ gammaThree := wedgeTwo_mem_gammaThree hA
  have hA' := (mem_gammaThree_iff A).mp hA
  have hW' := (mem_gammaThree_iff (SpecialLinearGroup.wedgeTwo A)).mp hW
  have hdet : M.det = 1 := A.det_coe
  rw [det_fin_three] at hdet
  rw [orbitInvariants_def, Matrix.wedgeInvariants_def, EisensteinInt.isOrbitInvariant_mk_iff]
  refine ⟨⟨by simpa using hA' 2 0, by simpa using hW' 2 0,
      by simpa using hA' 2 1, by simpa using hW' 2 1⟩,
    ⟨by simpa using hA' 2 2, by simpa using hW' 2 2⟩,
    ⟨?_, ?_⟩, ?_⟩
  · exact EisensteinInt.gcdThree_eq_one_of_bezout
      (x := M 0 1 * M 1 2 - M 0 2 * M 1 1)
      (y := M 0 2 * M 1 0 - M 0 0 * M 1 2)
      (z := M 0 0 * M 1 1 - M 0 1 * M 1 0)
      (by linear_combination hdet)
  · refine EisensteinInt.gcdThree_eq_one_of_bezout
      (x := M 0 2) (y := -M 0 1) (z := M 0 0) ?_
    rw [Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
    linear_combination hdet
  · rw [Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
    ring

/-- **Left $\Gamma_\infty(3)$-orbit separation by wedge invariants.** For $A, B \in \Gamma(3)$,
their left $\Gamma_\infty(3)$-orbits coincide ($\Gamma_\infty(3) \cdot A = \Gamma_\infty(3) \cdot
B$) if and only if $\mathrm{Inv}(A) = \mathrm{Inv}(B)$. -/
theorem gammaInftyLeftCoset_eq_iff_orbitInvariants_eq
    {A B : SpecialLinearGroup (Fin 3) EisensteinInt}
    (hA : A ∈ gammaThree) (hB : B ∈ gammaThree) :
    gammaInftyLeftCoset A = gammaInftyLeftCoset B ↔
      orbitInvariants A = orbitInvariants B := by
  refine ⟨fun hcoset ↦ ?_, fun hinv ↦ ?_⟩
  · have hC : B * A⁻¹ ∈ gammaInftyThree := gammaInftyLeftCoset_eq_iff.mp hcoset
    have hmul : B * A⁻¹ * A = B := inv_mul_cancel_right B A
    rw [← hmul, orbitInvariants_mul_of_mem_gammaInftyThree hC A]
  · obtain ⟨α, β, γ, hmul⟩ := orbitInvariants_eq_iff_exists_mkUpperUnipotent_mul.mp hinv
    have hu_eq : mkUpperUnipotent α β γ = B * A⁻¹ :=
      eq_mul_inv_of_mul_eq hmul
    rw [gammaInftyLeftCoset_eq_iff, ← hu_eq, mem_gammaInftyThree_iff]
    refine ⟨hu_eq ▸ gammaThree.mul_mem hB (gammaThree.inv_mem hA), ?_⟩
    rw [mem_upperTriangularSL3_iff_entries]
    exact ⟨mkUpperUnipotent_one_zero α β γ, mkUpperUnipotent_two_zero α β γ,
      mkUpperUnipotent_two_one α β γ⟩

/-- Well-defined invariant map descending `orbitInvariants` to the quotient space
$\Gamma_\infty(3) \backslash \Gamma(3)$ with values in the subtype of 6-tuples satisfying
`(I1)`–`(I4)`. -/
@[nolint defsWithUnderscore] def orbitSpaceInvariants :
    GammaThreeOrbitSpace →
      {S : EisensteinInt × EisensteinInt × EisensteinInt ×
        EisensteinInt × EisensteinInt × EisensteinInt // EisensteinInt.IsOrbitInvariant S} :=
  Quotient.lift
    (fun A : gammaThree ↦
      ⟨orbitInvariants (A : SpecialLinearGroup (Fin 3) EisensteinInt),
        isOrbitInvariant_orbitInvariants A.2⟩)
    fun A B hAB ↦ Subtype.ext <| by
      refine (gammaInftyLeftCoset_eq_iff_orbitInvariants_eq A.2 B.2).mp ?_
      rw [gammaInftyLeftCoset_eq_iff]
      exact (mem_gammaInftyThreeSubgroup_iff (B * A⁻¹)).mp
        (QuotientGroup.rightRel_apply.mp hAB)

/-- Evaluating `orbitSpaceInvariants` on the orbit `toGammaThreeOrbitSpace A` recovers
`orbitInvariants A` as a subtype element. -/
theorem orbitSpaceInvariants_toGammaThreeOrbitSpace (A : gammaThree) :
    orbitSpaceInvariants (toGammaThreeOrbitSpace A) =
      ⟨orbitInvariants (A : SpecialLinearGroup (Fin 3) EisensteinInt),
        isOrbitInvariant_orbitInvariants A.2⟩ := by rfl

/-- Underlying 6-tuple of `orbitSpaceInvariants (toGammaThreeOrbitSpace A)`. -/
@[simp] theorem coe_orbitSpaceInvariants_toGammaThreeOrbitSpace (A : gammaThree) :
    (orbitSpaceInvariants (toGammaThreeOrbitSpace A) :
      EisensteinInt × EisensteinInt × EisensteinInt ×
        EisensteinInt × EisensteinInt × EisensteinInt) =
      orbitInvariants (A : SpecialLinearGroup (Fin 3) EisensteinInt) := by rfl

/-- **Injectivity of the orbit-space invariant map.** The map `orbitSpaceInvariants` from
$\Gamma_\infty(3) \backslash \Gamma(3)$ to admissible invariant 6-tuples is injective. -/
theorem orbitSpaceInvariants_injective : Function.Injective orbitSpaceInvariants := by
  intro x y hxy
  obtain ⟨A, rfl⟩ := toGammaThreeOrbitSpace_surjective x
  obtain ⟨B, rfl⟩ := toGammaThreeOrbitSpace_surjective y
  rw [toGammaThreeOrbitSpace_eq_iff, gammaInftyLeftCoset_eq_iff_orbitInvariants_eq A.2 B.2]
  exact congrArg Subtype.val hxy

end Matrix.SpecialLinearGroup

end Papers.arxiv_2306_12615

end
