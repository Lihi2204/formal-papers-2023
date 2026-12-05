module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedran Krčadinac, Mario Osvin Pavčević,
   Kristijan Tabak, "Three-dimensional Hadamard matrices of Paley type", arXiv:2305.12415,
   https://arxiv.org/abs/2305.12415v2, DOI: https://doi.org/10.1016/j.ffa.2023.102306. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.HigherDim
public import PaperLib.Combinatorics.HadamardMatrix.Paley

/-!
# The Hammer–Seberry Paley Cube and Almost-Hadamard Layers

This module formalizes the Hammer–Seberry $n$-dimensional Paley cube construction and its
structural properties from Section 2 of V. Krčadinac, M. O. Pavčević, and K. Tabak,
*Three-dimensional Hadamard matrices of Paley type* (`arXiv:2305.12415v2`).

Over a finite field `F` of odd order $q$ with projective line `OnePoint F`
($\mathrm{PG}(1, q) = \{\infty\} \cup F$), Hammer and Seberry extend the quadratic character to
$0 \in F$ by setting $\chi(0) = -1$ (`Papers.arxiv_2305_12415.hammerSeberryChar`) and define the
$n$-dimensional Paley cube (`Papers.arxiv_2305_12415.paleyCube`) on `(Fin n → OnePoint F)` by
assigning $1$ whenever at least one coordinate equals $\infty$ and $\chi(x_1 + \dots + x_n)$ when
all coordinates lie in $F$. We establish all properties stated in Section 2:

1. **Extended character and $n$-dimensional Paley cube**: `{1, -1}` (`unitary ℤ`) values,
   odd-characteristic character sum $\sum_{a \in F} \chi(a) = -1$, coordinate-permutation
   symmetry, and finite/infinite evaluation formulas.
2. **Dimension $n = 2$ equivalence to Paley Type I**: when $q \equiv 3 \pmod{4}$, the
   $2$-dimensional Paley cube matrix `Papers.arxiv_2305_12415.paleyCubeMatrix2D` is monomially
   Hadamard equivalent to `Papers.arxiv_2305_12415.paleyTypeIMatrix` (via coordinate negation on
   the second axis and explicit row/column signs), hence is both a Hadamard matrix and a proper
   $2$-dimensional Hadamard array.
3. **Failure of hyperplane orthogonality for $n \ge 3$**: in odd characteristic for every $n \ge 2$,
   the inner product of the parallel $(n - 1)$-dimensional slices $x_0 = \infty$ and $x_0 = 0$
   equals $(q + 1)\bigl((q + 1)^{n - 2} - q^{n - 2}\bigr)$. For $n \ge 3$ this inner product is
   strictly positive, proving `¬ Matrix.IsHadamardArray (paleyCube n F)`.
4. **"Almost Hadamard" dichotomy for $2$-dimensional layers**: when $q \equiv 3 \pmod{4}$, every
   $2$-dimensional layer `Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` ($j_1 \neq j_2$) is either a
   Hadamard matrix (Hadamard equivalent to `Papers.arxiv_2305_12415.paleyTypeIMatrix F`) or the
   all-ones matrix, with concrete witnesses over `ZMod 3` in dimension $3$ realizing both
   outcomes.

## Main declarations

- `Papers.arxiv_2305_12415.paleyTypeIMatrix`,
  `Papers.arxiv_2305_12415.isHadamard_paleyTypeIMatrix`,
  `Papers.arxiv_2305_12415.isHadamard_paleyTypeIIMatrix`: 1-to-1 Section 2 review recalls of
  the Paley Type I and Type II constructions (`FiniteField.paleyTypeIMatrix` and
  `FiniteField.paleyTypeIIMatrix`).
- `Papers.arxiv_2305_12415.hammerSeberryChar`, `Papers.arxiv_2305_12415.sum_hammerSeberryChar`:
  Hammer–Seberry extended quadratic character ($\chi(0) = -1$) and its odd-characteristic sum $-1$.
- `Papers.arxiv_2305_12415.paleyCube`, `Papers.arxiv_2305_12415.paleyCube_of_exists_eq_infty`,
  `Papers.arxiv_2305_12415.paleyCube_coe`, `Papers.arxiv_2305_12415.paleyCube_mem_unitary`,
  `Papers.arxiv_2305_12415.paleyCube_comp_equiv`: the $n$-dimensional Paley cube on `OnePoint F`
  and its evaluation, unitarity, and coordinate-symmetry API.
- `Papers.arxiv_2305_12415.paleyCubeMatrix2D`,
  `Papers.arxiv_2305_12415.isHadamardEquiv_paleyCubeMatrix2D_paleyTypeIMatrix`,
  `Papers.arxiv_2305_12415.isHadamard_paleyCubeMatrix2D`,
  `Papers.arxiv_2305_12415.isHadamardArray_paleyCube_two`,
  `Papers.arxiv_2305_12415.isProperHadamardArray_paleyCube_two`:
  monomial Hadamard equivalence with the Paley Type I matrix and Hadamardness in dimension $2$
  when $q \equiv 3 \pmod{4}$.
- `Papers.arxiv_2305_12415.sum_insertCoord_zero_infty_zero_paleyCube`,
  `Papers.arxiv_2305_12415.sum_insertCoord_zero_infty_zero_paleyCube_pos`,
  `Papers.arxiv_2305_12415.not_isHadamardArray_paleyCube`: exact slice inner-product formula and
  nonexistence of the Hadamard array property for $n \ge 3$ in odd characteristic.
- `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_eq_ones_of_exists_infty`,
  `Papers.arxiv_2305_12415.isHadamardEquiv_twoDimLayer_paleyCube_paleyTypeIMatrix`,
  `Papers.arxiv_2305_12415.isHadamard_twoDimLayer_paleyCube_of_forall_ne_infty`,
  `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_isHadamard_or_eq_ones`,
  `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_three_zmod_three_infty_eq_ones`,
  `Papers.arxiv_2305_12415.isHadamard_twoDimLayer_paleyCube_three_zmod_three_zero`,
  `Papers.arxiv_2305_12415.not_isHadamardArray_paleyCube_three_zmod_three`: the "almost Hadamard"
  layer dichotomy and concrete order-$4$ (`ZMod 3`) witnesses in dimension $3$.

## Source correspondence

- `main.tex` (`arXiv:2305.12415v2`, Section 2, ):
  - Equation  and Paley Type I / Type II review (lines 136–153):
    `Papers.arxiv_2305_12415.paleyTypeIMatrix`,
    `Papers.arxiv_2305_12415.isHadamard_paleyTypeIMatrix`,
    `Papers.arxiv_2305_12415.isHadamard_paleyTypeIIMatrix`.
  - Hammer–Seberry $\chi(0) = -1$ convention and $n$-dimensional Paley cube definition
    (lines 155–160): `Papers.arxiv_2305_12415.hammerSeberryChar`,
    `Papers.arxiv_2305_12415.hammerSeberryChar_def`,
    `Papers.arxiv_2305_12415.hammerSeberryChar_zero`,
    `Papers.arxiv_2305_12415.hammerSeberryChar_of_ne_zero`,
    `Papers.arxiv_2305_12415.hammerSeberryChar_mem_unitary`,
    `Papers.arxiv_2305_12415.sum_hammerSeberryChar`, `Papers.arxiv_2305_12415.paleyCube`,
    `Papers.arxiv_2305_12415.paleyCube_def`,
    `Papers.arxiv_2305_12415.paleyCube_of_exists_eq_infty`,
    `Papers.arxiv_2305_12415.paleyCube_of_eq_infty`,
    `Papers.arxiv_2305_12415.paleyCube_of_forall_ne_infty`,
    `Papers.arxiv_2305_12415.paleyCube_coe`, `Papers.arxiv_2305_12415.paleyCube_mem_unitary`,
    `Papers.arxiv_2305_12415.paleyCube_comp_equiv`.
  - Equivalence of the $2$-dimensional Paley cube to the Paley Type I matrix (line 161):
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D`,
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D_def`,
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D_apply`,
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D_infty_left`,
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D_infty_right`,
    `Papers.arxiv_2305_12415.paleyCubeMatrix2D_coe_coe`,
    `Papers.arxiv_2305_12415.isHadamardEquiv_paleyCubeMatrix2D_paleyTypeIMatrix`,
    `Papers.arxiv_2305_12415.isHadamard_paleyCubeMatrix2D`,
    `Papers.arxiv_2305_12415.isHadamardArray_paleyCube_two`,
    `Papers.arxiv_2305_12415.isProperHadamardArray_paleyCube_two`.
  - Non-orthogonality of $(n - 1)$-dimensional layers for $n \ge 3$ (lines 161–163):
    `Papers.arxiv_2305_12415.sum_insertCoord_zero_infty_zero_paleyCube`,
    `Papers.arxiv_2305_12415.sum_insertCoord_zero_infty_zero_paleyCube_pos`,
    `Papers.arxiv_2305_12415.not_isHadamardArray_paleyCube`,
    `Papers.arxiv_2305_12415.not_isHadamardArray_paleyCube_three_zmod_three`.
  - "Almost Hadamard" property of $2$-dimensional layers (lines 163–165):
    `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_eq_ones_of_exists_infty`,
    `Papers.arxiv_2305_12415.isHadamardEquiv_twoDimLayer_paleyCube_paleyCubeMatrix2D`,
    `Papers.arxiv_2305_12415.isHadamardEquiv_twoDimLayer_paleyCube_paleyTypeIMatrix`,
    `Papers.arxiv_2305_12415.isHadamard_twoDimLayer_paleyCube_of_forall_ne_infty`,
    `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_isHadamard_or_eq_ones`,
    `Papers.arxiv_2305_12415.twoDimLayer_paleyCube_three_zmod_three_infty_eq_ones`,
    `Papers.arxiv_2305_12415.isHadamard_twoDimLayer_paleyCube_three_zmod_three_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_12415

open FiniteField Matrix
open scoped Matrix OnePoint

/-! ### 0. Section 2 Review: Paley Type I and Type II Matrices -/

/-- Section 2 review recall of the Paley Type I matrix on `OnePoint F` (`\eqref{paley}`),
aliasing `FiniteField.paleyTypeIMatrix`. -/
abbrev paleyTypeIMatrix := FiniteField.paleyTypeIMatrix

/-- Section 2 review recall of Paley's Type I Hadamard matrix theorem (`Fintype.card F % 4 = 3`). -/
theorem isHadamard_paleyTypeIMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 3) :
    (paleyTypeIMatrix F).IsHadamard :=
  FiniteField.isHadamard_paleyTypeIMatrix hF

/-- Section 2 review recall of Paley's Type II Hadamard matrix theorem
(`Fintype.card F % 4 = 1`). -/
theorem isHadamard_paleyTypeIIMatrix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    (FiniteField.paleyTypeIIMatrix F).IsHadamard :=
  FiniteField.isHadamard_paleyTypeIIMatrix hF

/-! ### 1. Hammer–Seberry Extended Character and $n$-Dimensional Paley Cube -/

/-- The Hammer–Seberry extended quadratic character on a finite field `F`: equals `-1` at `0` and
`quadraticChar F a` on nonzero `a : F`. -/
@[expose] def hammerSeberryChar (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  if a = 0 then -1 else quadraticChar F a

/-- Definitional unfolding of `Papers.arxiv_2305_12415.hammerSeberryChar`. -/
theorem hammerSeberryChar_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) :
    hammerSeberryChar F a = if a = 0 then -1 else quadraticChar F a :=
  rfl

section HammerSeberryChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

@[simp, grind =]
theorem hammerSeberryChar_zero : hammerSeberryChar F 0 = -1 := by
  simp [hammerSeberryChar_def]

@[simp, grind =]
theorem hammerSeberryChar_of_ne_zero {a : F} (ha : a ≠ 0) :
    hammerSeberryChar F a = quadraticChar F a := by
  simp [hammerSeberryChar_def, ha]

/-- Every value of `Papers.arxiv_2305_12415.hammerSeberryChar` belongs to `unitary ℤ`
(`{1, -1}`). -/
@[simp]
theorem hammerSeberryChar_mem_unitary (a : F) : hammerSeberryChar F a ∈ unitary ℤ := by
  rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
  by_cases ha : a = 0
  · simp [ha]
  · simpa [ha] using quadraticChar_dichotomy ha

/-- Over a finite field `F` of odd characteristic, summing
`Papers.arxiv_2305_12415.hammerSeberryChar` over all `a : F` yields `-1`. -/
theorem sum_hammerSeberryChar (hF : ringChar F ≠ 2) :
    ∑ a : F, hammerSeberryChar F a = -1 := by
  have hpt : ∀ a : F, hammerSeberryChar F a = quadraticChar F a - if a = 0 then 1 else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]
  simp_rw [hpt, Finset.sum_sub_distrib, quadraticChar_sum_zero hF, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_sub]

end HammerSeberryChar

/-- The Hammer–Seberry `n`-dimensional Paley cube over a finite field `F`, indexed by
`Fin n → OnePoint F`: equals `1` if at least one coordinate is `∞`, and otherwise applies
`Papers.arxiv_2305_12415.hammerSeberryChar F` to the sum of the finite coordinates. -/
@[expose] def paleyCube (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : Fin n → OnePoint F) : ℤ :=
  if ∃ i : Fin n, x i = ∞ then 1 else hammerSeberryChar F (∑ i : Fin n, (x i).elim 0 id)

/-- Definitional unfolding of `Papers.arxiv_2305_12415.paleyCube`. -/
theorem paleyCube_def (n : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (x : Fin n → OnePoint F) :
    paleyCube n F x =
      if ∃ i : Fin n, x i = ∞ then 1 else hammerSeberryChar F (∑ i : Fin n, (x i).elim 0 id) :=
  rfl

section PaleyCube

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

@[simp, grind =]
theorem paleyCube_of_exists_eq_infty {n : ℕ} {x : Fin n → OnePoint F}
    (hx : ∃ i : Fin n, x i = ∞) :
    paleyCube n F x = 1 := by
  simp [paleyCube_def, hx]

/-- If coordinate `i` of `x` equals `∞`, then
`Papers.arxiv_2305_12415.paleyCube n F x = 1`. -/
theorem paleyCube_of_eq_infty {n : ℕ} {x : Fin n → OnePoint F} {i : Fin n} (hi : x i = ∞) :
    paleyCube n F x = 1 :=
  paleyCube_of_exists_eq_infty ⟨i, hi⟩

/-- When no coordinate of `x` equals `∞`, `Papers.arxiv_2305_12415.paleyCube n F x` evaluates
`Papers.arxiv_2305_12415.hammerSeberryChar F` at the sum of the finite coordinates. -/
theorem paleyCube_of_forall_ne_infty {n : ℕ} {x : Fin n → OnePoint F}
    (hx : ∀ i : Fin n, x i ≠ ∞) :
    paleyCube n F x = hammerSeberryChar F (∑ i : Fin n, (x i).elim 0 id) := by
  have hno : ¬ ∃ i : Fin n, x i = ∞ := fun ⟨i, hi⟩ ↦ hx i hi
  simp [paleyCube_def, hno]

@[simp]
theorem paleyCube_coe {n : ℕ} (a : Fin n → F) :
    paleyCube n F (fun i ↦ (a i : OnePoint F)) = hammerSeberryChar F (∑ i : Fin n, a i) := by
  rw [paleyCube_of_forall_ne_infty (fun i ↦ OnePoint.coe_ne_infty (a i))]
  rfl

/-- Every entry of `Papers.arxiv_2305_12415.paleyCube` belongs to `unitary ℤ` (`{1, -1}`). -/
@[simp]
theorem paleyCube_mem_unitary {n : ℕ} (x : Fin n → OnePoint F) :
    paleyCube n F x ∈ unitary ℤ := by
  rw [paleyCube_def]
  split_ifs
  · exact one_mem (unitary ℤ)
  · exact hammerSeberryChar_mem_unitary _

/-- `Papers.arxiv_2305_12415.paleyCube` is invariant under arbitrary permutations of the `n`
coordinates. -/
theorem paleyCube_comp_equiv {n : ℕ} (σ : Fin n ≃ Fin n) (x : Fin n → OnePoint F) :
    paleyCube n F (x ∘ σ) = paleyCube n F x := by
  have hex : (∃ i : Fin n, (x ∘ σ) i = ∞) ↔ ∃ i : Fin n, x i = ∞ :=
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
  by_cases hx : ∃ i : Fin n, x i = ∞
  · rw [paleyCube_of_exists_eq_infty (hex.mpr hx), paleyCube_of_exists_eq_infty hx]
  · have hx' : ∀ i : Fin n, (x ∘ σ) i ≠ ∞ := fun i hi ↦ hx ⟨σ i, hi⟩
    have hx₀ : ∀ i : Fin n, x i ≠ ∞ := fun i hi ↦ hx ⟨i, hi⟩
    rw [paleyCube_of_forall_ne_infty hx', paleyCube_of_forall_ne_infty hx₀]
    congr 1
    exact σ.sum_comp (fun i ↦ (x i).elim 0 id)

end PaleyCube

/-! ### 2. Dimension $n = 2$: Equivalence to the Paley Type I Matrix -/

/-- The `2`-dimensional Hammer–Seberry Paley cube viewed as a square matrix indexed by
`OnePoint F`. -/
@[expose] def paleyCubeMatrix2D (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (OnePoint F) (OnePoint F) ℤ :=
  Matrix.of fun x y ↦ paleyCube 2 F ![x, y]

/-- Definitional unfolding of `Papers.arxiv_2305_12415.paleyCubeMatrix2D`. -/
theorem paleyCubeMatrix2D_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    paleyCubeMatrix2D F = Matrix.of fun x y ↦ paleyCube 2 F ![x, y] :=
  rfl

section DimTwo

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

@[simp, grind =]
theorem paleyCubeMatrix2D_apply (x y : OnePoint F) :
    paleyCubeMatrix2D F x y = paleyCube 2 F ![x, y] :=
  rfl

/-- Row `∞` of `Papers.arxiv_2305_12415.paleyCubeMatrix2D` is identically `1`. -/
theorem paleyCubeMatrix2D_infty_left (y : OnePoint F) :
    paleyCubeMatrix2D F ∞ y = 1 := by
  rw [paleyCubeMatrix2D_apply]
  exact paleyCube_of_eq_infty (i := 0) rfl

/-- Column `∞` of `Papers.arxiv_2305_12415.paleyCubeMatrix2D` is identically `1`. -/
theorem paleyCubeMatrix2D_infty_right (x : OnePoint F) :
    paleyCubeMatrix2D F x ∞ = 1 := by
  rw [paleyCubeMatrix2D_apply]
  exact paleyCube_of_eq_infty (i := 1) rfl

/-- On finite coordinates `(a, b)`, `Papers.arxiv_2305_12415.paleyCubeMatrix2D` evaluates
`Papers.arxiv_2305_12415.hammerSeberryChar F (a + b)`. -/
theorem paleyCubeMatrix2D_coe_coe (a b : F) :
    paleyCubeMatrix2D F (a : OnePoint F) (b : OnePoint F) = hammerSeberryChar F (a + b) := by
  have hvec : ![(a : OnePoint F), (b : OnePoint F)] = fun i : Fin 2 ↦ (![a, b] i : OnePoint F) := by
    ext i; fin_cases i <;> rfl
  rw [paleyCubeMatrix2D_apply, hvec, paleyCube_coe, Fin.sum_univ_two]
  rfl

private lemma quadraticChar_neg_one_eq_neg_one (hF : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, isSquare_neg_one_iff]
  omega

/-- When `Fintype.card F % 4 = 3`, the `2`-dimensional Hammer–Seberry Paley cube matrix
`Papers.arxiv_2305_12415.paleyCubeMatrix2D F` is monomially Hadamard equivalent to
`Papers.arxiv_2305_12415.paleyTypeIMatrix F`. -/
theorem isHadamardEquiv_paleyCubeMatrix2D_paleyTypeIMatrix (hF : Fintype.card F % 4 = 3) :
    (paleyCubeMatrix2D F).IsHadamardEquiv (paleyTypeIMatrix F) := by
  rw [Matrix.isHadamardEquiv_int_iff]
  refine ⟨Equiv.refl (OnePoint F), OnePoint.negEquiv F,
    fun p ↦ p.elim 1 (fun _ ↦ -1), fun q ↦ q.elim (-1) (fun _ ↦ 1), ?_, ?_, ?_⟩
  · intro p; cases p using OnePoint.rec <;> simp
  · intro q; cases q using OnePoint.rec <;> simp
  · intro p q
    cases p using OnePoint.rec <;> cases q using OnePoint.rec
    · rw [paleyCubeMatrix2D_infty_left]
      simp
    · rename_i y
      rw [paleyCubeMatrix2D_infty_left]
      simp
    · rename_i x
      rw [paleyCubeMatrix2D_infty_right]
      simp
    · rename_i x y
      rw [paleyCubeMatrix2D_coe_coe]
      simp only [Equiv.refl_apply, OnePoint.negEquiv_coe, OnePoint.elim_some,
        paleyTypeIMatrix_coe_coe, mul_one, neg_one_mul]
      by_cases hxy : x + y = 0
      · have hx : x = -y := eq_neg_of_add_eq_zero_left hxy
        simp [hx]
      · have hx : x ≠ -y := fun h ↦ hxy (by rw [h]; ring)
        simp only [hx, ↓reduceIte]
        rw [hammerSeberryChar_of_ne_zero hxy,
          show -y - x = (-1 : F) * (x + y) by ring, map_mul,
          quadraticChar_neg_one_eq_neg_one hF]
        ring

/-- When `Fintype.card F % 4 = 3`, `Papers.arxiv_2305_12415.paleyCubeMatrix2D F` is a Hadamard
matrix. -/
theorem isHadamard_paleyCubeMatrix2D (hF : Fintype.card F % 4 = 3) :
    (paleyCubeMatrix2D F).IsHadamard :=
  (isHadamardEquiv_paleyCubeMatrix2D_paleyTypeIMatrix hF).isHadamard
    (FiniteField.isHadamard_paleyTypeIMatrix hF)

/-- When `Fintype.card F % 4 = 3`, the `2`-dimensional Paley cube `paleyCube 2 F` is a
`2`-dimensional Hadamard array. -/
theorem isHadamardArray_paleyCube_two (hF : Fintype.card F % 4 = 3) :
    Matrix.IsHadamardArray (paleyCube 2 F) := by
  have heq : paleyCube 2 F = fun x : Fin 2 → OnePoint F ↦ paleyCubeMatrix2D F (x 0) (x 1) := by
    ext x
    rw [paleyCubeMatrix2D_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [heq, Matrix.isHadamardArray_fin_two_iff]
  exact isHadamard_paleyCubeMatrix2D hF

/-- When `Fintype.card F % 4 = 3`, the `2`-dimensional Paley cube `paleyCube 2 F` is a proper
`2`-dimensional Hadamard array. -/
theorem isProperHadamardArray_paleyCube_two (hF : Fintype.card F % 4 = 3) :
    Matrix.IsProperHadamardArray (paleyCube 2 F) := by
  have heq : paleyCube 2 F = fun x : Fin 2 → OnePoint F ↦ paleyCubeMatrix2D F (x 0) (x 1) := by
    ext x
    rw [paleyCubeMatrix2D_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [heq, Matrix.isProperHadamardArray_fin_two_iff]
  exact isHadamard_paleyCubeMatrix2D hF

end DimTwo

/-! ### 3. Dimensions $n \ge 3$: Non-Orthogonality of $(n - 1)$-Dimensional Layers -/

section NonOrthogonality

private def subtypeSplitEquiv {α ι : Type*} [DecidableEq α] (k₁ : α) :
    ι × ({r : α // r ≠ k₁} → ι) ≃ (α → ι) where
  toFun p s := if hs : s = k₁ then p.1 else p.2 ⟨s, hs⟩
  invFun x := (x k₁, fun r ↦ x r.1)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext1
    · simp
    · ext ⟨r, hr⟩; simp [hr]
  right_inv x := by
    ext s; by_cases hs : s = k₁ <;> simp [hs]

private lemma card_filter_exists_eq_infty {α X : Type*} [Fintype α] [DecidableEq α]
    [Fintype X] [DecidableEq X] [Zero X] :
    ((Finset.univ : Finset (α → OnePoint X)).filter (fun z ↦ ∃ r : α, z r = ∞)).card =
      (Fintype.card X + 1) ^ Fintype.card α - Fintype.card X ^ Fintype.card α := by
  let emb : (α → X) ↪ (α → OnePoint X) :=
    ⟨fun a r ↦ (a r : OnePoint X), fun a b hab ↦ by
      ext r
      exact OnePoint.coe_eq_coe.mp (congr_fun hab r)⟩
  have hfin :
      ((Finset.univ : Finset (α → OnePoint X)).filter (fun z ↦ ¬ ∃ r : α, z r = ∞)) =
        Finset.univ.map emb := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, Finset.mem_map]
    refine ⟨fun hz ↦ ⟨fun r ↦ (z r).elim 0 id, ?_⟩, ?_⟩
    · ext r
      cases hzr : z r using OnePoint.rec with
      | infty => exact False.elim (hz r hzr)
      | coe c =>
        change (((z r).elim 0 id : X) : OnePoint X) = c
        rw [hzr]
        rfl
    · rintro ⟨a, rfl⟩ r
      exact OnePoint.coe_ne_infty (a r)
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (α → OnePoint X))) (p := fun z ↦ ∃ r : α, z r = ∞)
  rw [hfin, Finset.card_map, Finset.card_univ, Fintype.card_fun, Finset.card_univ,
    Fintype.card_fun, OnePoint.card_onePoint] at hcompl
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Over a finite field `F` of odd characteristic and dimension `2 ≤ n`, the inner product of the
parallel `(n - 1)`-dimensional Paley-cube slices `x 0 = ∞` and `x 0 = (0 : F)` equals
`(|F| + 1) * ((|F| + 1) ^ (n - 2) - |F| ^ (n - 2))`. -/
theorem sum_insertCoord_zero_infty_zero_paleyCube {n : ℕ} (hn : 2 ≤ n) (hF : ringChar F ≠ 2) :
    ∑ x : {k : Fin n // k ≠ ⟨0, by omega⟩} → OnePoint F,
      paleyCube n F (Matrix.insertCoord ⟨0, by omega⟩ ∞ x) *
        paleyCube n F (Matrix.insertCoord ⟨0, by omega⟩ (0 : F) x) =
      ((Fintype.card F : ℤ) + 1) *
        (((Fintype.card F : ℤ) + 1) ^ (n - 2) - (Fintype.card F : ℤ) ^ (n - 2)) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj₁ : j₁ ≠ j₀ := by simp [j₀, j₁, Fin.ext_iff]
  let k₁ : {k : Fin n // k ≠ j₀} := ⟨j₁, hj₁⟩
  have hleft : ∀ x : {k : Fin n // k ≠ j₀} → OnePoint F,
      paleyCube n F (Matrix.insertCoord j₀ ∞ x) = 1 := fun x ↦
    paleyCube_of_eq_infty (i := j₀) (Matrix.insertCoord_self j₀ ∞ x)
  change ∑ x : {k : Fin n // k ≠ j₀} → OnePoint F,
      paleyCube n F (Matrix.insertCoord j₀ ∞ x) *
        paleyCube n F (Matrix.insertCoord j₀ (0 : F) x) = _
  simp_rw [hleft, one_mul]
  let e := subtypeSplitEquiv (ι := OnePoint F) k₁
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ z : {r : {k : Fin n // k ≠ j₀} // r ≠ k₁} → OnePoint F,
      (∑ y : OnePoint F,
          paleyCube n F (Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e (y, z)))) =
        if ∃ r, z r = ∞ then ((Fintype.card F : ℤ) + 1) else 0 := by
    intro z
    by_cases hz : ∃ r, z r = ∞
    · simp only [hz, ↓reduceIte]
      rcases hz with ⟨r, hr⟩
      have hterm : ∀ y : OnePoint F,
          paleyCube n F (Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e (y, z))) = 1 := fun y ↦ by
        refine paleyCube_of_eq_infty (i := r.1.1) ?_
        rw [Matrix.insertCoord_ne j₀ ((0 : F) : OnePoint F) (e (y, z)) r.1.2]
        simpa [e, subtypeSplitEquiv, r.2] using hr
      simp_rw [hterm]
      simp [OnePoint.card_onePoint]
    · simp only [hz, ↓reduceIte, OnePoint.sum_onePoint]
      have hinf : paleyCube n F (Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e (∞, z))) = 1 := by
        refine paleyCube_of_eq_infty (i := j₁) ?_
        rw [Matrix.insertCoord_ne j₀ ((0 : F) : OnePoint F) (e (∞, z)) hj₁]
        simp [e, subtypeSplitEquiv, k₁]
      let w₀ : Fin n → OnePoint F :=
        Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e ((0 : F), z))
      let s : F := ∑ i ∈ Finset.univ.erase j₁, (w₀ i).elim 0 id
      have hfin : ∀ a : F,
          paleyCube n F (Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e ((a : F), z))) =
            hammerSeberryChar F (a + s) := by
        intro a
        let w : Fin n → OnePoint F :=
          Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e ((a : F), z))
        have hw_ne : ∀ i : Fin n, w i ≠ ∞ := by
          intro i
          by_cases hi₀ : i = j₀
          · subst hi₀
            simp [w]
          · by_cases hi₁ : (⟨i, hi₀⟩ : {k : Fin n // k ≠ j₀}) = k₁
            · have hij : i = j₁ := congrArg Subtype.val hi₁
              subst hij
              simp [w, hj₁, e, subtypeSplitEquiv, k₁]
            · intro hwi
              apply hz ⟨⟨⟨i, hi₀⟩, hi₁⟩, ?_⟩
              simpa [w, hi₀, hi₁, e, subtypeSplitEquiv] using hwi
        rw [show Matrix.insertCoord j₀ ((0 : F) : OnePoint F) (e ((a : F), z)) = w from rfl,
          paleyCube_of_forall_ne_infty hw_ne]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hwj₁ : (w j₁).elim 0 id = a := by
          simp [w, hj₁, e, subtypeSplitEquiv, k₁]
        have hrest : ∑ i ∈ Finset.univ.erase j₁, (w i).elim 0 id = s := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij₁ : i ≠ j₁ := (Finset.mem_erase.mp hi).1
          congr 1
          by_cases hi₀ : i = j₀
          · subst hi₀; simp [w, w₀]
          · have hk : (⟨i, hi₀⟩ : {k : Fin n // k ≠ j₀}) ≠ k₁ :=
              fun h ↦ hij₁ (congrArg Subtype.val h)
            simp [w, w₀, hi₀, hk, e, subtypeSplitEquiv]
        rw [hwj₁, hrest]
      simp_rw [hinf, hfin]
      have hsum_a : ∑ a : F, hammerSeberryChar F (a + s) = -1 := by
        change ∑ a : F, hammerSeberryChar F (Equiv.addRight s a) = -1
        rw [Equiv.sum_comp (Equiv.addRight s) (fun v : F ↦ hammerSeberryChar F v)]
        exact sum_hammerSeberryChar hF
      omega
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcardT : Fintype.card {r : {k : Fin n // k ≠ j₀} // r ≠ k₁} = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Fintype.card_unique]
    omega
  have hle : Fintype.card F ^ (n - 2) ≤ (Fintype.card F + 1) ^ (n - 2) :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  rw [card_filter_exists_eq_infty, hcardT, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, mul_comm]

/-- For `3 ≤ n` and `ringChar F ≠ 2`, the parallel `(n - 1)`-dimensional Paley-cube slices
`x 0 = ∞` and `x 0 = (0 : F)` have strictly positive inner product. -/
theorem sum_insertCoord_zero_infty_zero_paleyCube_pos {n : ℕ} (hn : 3 ≤ n) (hF : ringChar F ≠ 2) :
    0 < ∑ x : {k : Fin n // k ≠ ⟨0, by omega⟩} → OnePoint F,
      paleyCube n F (Matrix.insertCoord ⟨0, by omega⟩ ∞ x) *
        paleyCube n F (Matrix.insertCoord ⟨0, by omega⟩ (0 : F) x) := by
  rw [sum_insertCoord_zero_infty_zero_paleyCube (by omega) hF]
  have hq : (0 : ℤ) ≤ Fintype.card F := Nat.cast_nonneg _
  have hpow : (Fintype.card F : ℤ) ^ (n - 2) < ((Fintype.card F : ℤ) + 1) ^ (n - 2) :=
    pow_lt_pow_left₀ (by linarith) hq (by omega)
  exact mul_pos (by linarith) (sub_pos.mpr hpow)

/-- For dimension `3 ≤ n` over any finite field `F` of odd characteristic, the Hammer–Seberry Paley
cube `Papers.arxiv_2305_12415.paleyCube n F` is not an `n`-dimensional Hadamard array. -/
theorem not_isHadamardArray_paleyCube {n : ℕ} (hn : 3 ≤ n) (hF : ringChar F ≠ 2) :
    ¬ Matrix.IsHadamardArray (paleyCube n F) := by
  intro hH
  have horth := hH.orthog_ne ⟨0, by omega⟩ (OnePoint.infty_ne_coe (0 : F))
  have hpos := sum_insertCoord_zero_infty_zero_paleyCube_pos hn hF
  omega

end NonOrthogonality

/-! ### 4. "Almost Hadamard" Dichotomy for $2$-Dimensional Layers -/

section AlmostHadamard

private def addRightOnePointEquiv {G : Type*} [AddGroup G] (s : G) :
    OnePoint G ≃ OnePoint G where
  toFun
    | ∞ => ∞
    | (y : G) => ((y + s : G) : OnePoint G)
  invFun
    | ∞ => ∞
    | (y : G) => ((y - s : G) : OnePoint G)
  left_inv z := by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y => simp
  right_inv z := by
    cases z using OnePoint.rec with
    | infty => rfl
    | coe y => simp

@[simp]
private lemma addRightOnePointEquiv_infty {G : Type*} [AddGroup G] (s : G) :
    addRightOnePointEquiv s ∞ = ∞ :=
  rfl

@[simp]
private lemma addRightOnePointEquiv_coe {G : Type*} [AddGroup G] (s y : G) :
    addRightOnePointEquiv s (y : OnePoint G) = ((y + s : G) : OnePoint G) :=
  rfl

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Whenever a fixed coordinate `k ∉ {j₁, j₂}` of `c` equals `∞`, the `2`-dimensional layer
`Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` is the all-ones matrix. -/
theorem twoDimLayer_paleyCube_eq_ones_of_exists_infty {n : ℕ} (j₁ j₂ : Fin n)
    (c : Fin n → OnePoint F) (hc : ∃ k : Fin n, k ≠ j₁ ∧ k ≠ j₂ ∧ c k = ∞) :
    Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  rcases hc with ⟨k, hk₁, hk₂, hck⟩
  ext x y
  rw [Matrix.twoDimLayer_apply, Matrix.of_apply]
  refine paleyCube_of_eq_infty (i := k) ?_
  rw [Function.update_of_ne hk₂, Function.update_of_ne hk₁, hck]

/-- When all fixed coordinates `k ∉ {j₁, j₂}` of `c` are finite (`c k ≠ ∞`) and `j₁ ≠ j₂`, the
`2`-dimensional layer `Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` is Hadamard equivalent to
`Papers.arxiv_2305_12415.paleyCubeMatrix2D F` via a column translation on `OnePoint F`. -/
theorem isHadamardEquiv_twoDimLayer_paleyCube_paleyCubeMatrix2D {n : ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) {c : Fin n → OnePoint F}
    (hc : ∀ k : Fin n, k ≠ j₁ → k ≠ j₂ → c k ≠ ∞) :
    (Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c).IsHadamardEquiv (paleyCubeMatrix2D F) := by
  let s : F := ∑ k ∈ (Finset.univ.erase j₂).erase j₁, (c k).elim 0 id
  have hsub :
      Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c =
        (paleyCubeMatrix2D F).submatrix (Equiv.refl (OnePoint F)) (addRightOnePointEquiv s) := by
    ext x y
    rw [Matrix.twoDimLayer_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    cases x using OnePoint.rec with
    | infty =>
      rw [paleyCubeMatrix2D_infty_left]
      refine paleyCube_of_eq_infty (i := j₁) ?_
      rw [Function.update_of_ne hne, Function.update_self]
    | coe a =>
      cases y using OnePoint.rec with
      | infty =>
        rw [addRightOnePointEquiv_infty, paleyCubeMatrix2D_infty_right]
        exact paleyCube_of_eq_infty (i := j₂) (Function.update_self _ _ _)
      | coe b =>
        rw [addRightOnePointEquiv_coe, paleyCubeMatrix2D_coe_coe]
        let u : Fin n → OnePoint F := Function.update (Function.update c j₁ (a : F)) j₂ (b : F)
        have hu_ne : ∀ k : Fin n, u k ≠ ∞ := by
          intro k
          by_cases hk₂ : k = j₂
          · subst hk₂; simp [u]
          · by_cases hk₁ : k = j₁
            · subst hk₁; simp [u, hk₂]
            · simpa [u, hk₁, hk₂] using hc k hk₁ hk₂
        rw [show Function.update (Function.update c j₁ (a : F)) j₂ (b : F) = u from rfl,
          paleyCube_of_forall_ne_infty hu_ne]
        congr 1
        have hj₁_mem : j₁ ∈ Finset.univ.erase j₂ :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₂),
          ← Finset.add_sum_erase _ _ hj₁_mem]
        have huj₂ : (u j₂).elim 0 id = b := by simp [u]
        have huj₁ : (u j₁).elim 0 id = a := by simp [u, hne]
        have hrest : ∑ k ∈ (Finset.univ.erase j₂).erase j₁, (u k).elim 0 id = s := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk₁ : k ≠ j₁ := (Finset.mem_erase.mp hk).1
          have hk₂ : k ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [u, hk₁, hk₂]
        rw [huj₂, huj₁, hrest]
        ring
  rw [hsub]
  exact Matrix.IsHadamardEquiv.of_submatrix_equiv _ _ _

/-- When `Fintype.card F % 4 = 3`, `j₁ ≠ j₂`, and all fixed coordinates `k ∉ {j₁, j₂}` of `c` are
finite, `Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` is monomially Hadamard equivalent to
`Papers.arxiv_2305_12415.paleyTypeIMatrix F`. -/
theorem isHadamardEquiv_twoDimLayer_paleyCube_paleyTypeIMatrix {n : ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) {c : Fin n → OnePoint F}
    (hc : ∀ k : Fin n, k ≠ j₁ → k ≠ j₂ → c k ≠ ∞) (hF : Fintype.card F % 4 = 3) :
    (Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c).IsHadamardEquiv (paleyTypeIMatrix F) :=
  (isHadamardEquiv_twoDimLayer_paleyCube_paleyCubeMatrix2D hne hc).trans
    (isHadamardEquiv_paleyCubeMatrix2D_paleyTypeIMatrix hF)

/-- When `Fintype.card F % 4 = 3`, `j₁ ≠ j₂`, and all fixed coordinates `k ∉ {j₁, j₂}` of `c` are
finite, `Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` is a Hadamard matrix. -/
theorem isHadamard_twoDimLayer_paleyCube_of_forall_ne_infty {n : ℕ} {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) {c : Fin n → OnePoint F}
    (hc : ∀ k : Fin n, k ≠ j₁ → k ≠ j₂ → c k ≠ ∞) (hF : Fintype.card F % 4 = 3) :
    (Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c).IsHadamard :=
  (isHadamardEquiv_twoDimLayer_paleyCube_paleyTypeIMatrix hne hc hF).isHadamard
    (FiniteField.isHadamard_paleyTypeIMatrix hF)

/-- Hammer–Seberry "almost Hadamard" layer dichotomy: when `Fintype.card F % 4 = 3`, every
`2`-dimensional layer `Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c` along distinct coordinates
`j₁ ≠ j₂` is either a Hadamard matrix or the all-ones matrix. -/
theorem twoDimLayer_paleyCube_isHadamard_or_eq_ones {n : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (c : Fin n → OnePoint F) (hF : Fintype.card F % 4 = 3) :
    (Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c).IsHadamard ∨
      Matrix.twoDimLayer (paleyCube n F) j₁ j₂ c = Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  by_cases hc : ∃ k : Fin n, k ≠ j₁ ∧ k ≠ j₂ ∧ c k = ∞
  · exact Or.inr (twoDimLayer_paleyCube_eq_ones_of_exists_infty j₁ j₂ c hc)
  · refine Or.inl (isHadamard_twoDimLayer_paleyCube_of_forall_ne_infty hne ?_ hF)
    intro k hk₁ hk₂ hck
    exact hc ⟨k, hk₁, hk₂, hck⟩

/-! ### 5. Concrete Dimension-$3$ Witnesses over `ZMod 3` -/

/-- Concrete order-`4` all-ones layer witness: fixing the third coordinate of `paleyCube 3 (ZMod 3)`
at `∞` produces the `4 × 4` all-ones matrix. -/
theorem twoDimLayer_paleyCube_three_zmod_three_infty_eq_ones :
    Matrix.twoDimLayer (paleyCube 3 (ZMod 3)) 0 1 (fun _ ↦ ∞) =
      Matrix.of (fun _ _ ↦ (1 : ℤ)) :=
  twoDimLayer_paleyCube_eq_ones_of_exists_infty 0 1 _ ⟨2, by decide, by decide, rfl⟩

/-- Concrete order-`4` Hadamard layer witness: fixing the third coordinate of
`paleyCube 3 (ZMod 3)` at `(0 : ZMod 3)` produces a `4 × 4` Hadamard matrix. -/
theorem isHadamard_twoDimLayer_paleyCube_three_zmod_three_zero :
    (Matrix.twoDimLayer (paleyCube 3 (ZMod 3)) 0 1
      (fun _ ↦ ((0 : ZMod 3) : OnePoint (ZMod 3)))).IsHadamard :=
  isHadamard_twoDimLayer_paleyCube_of_forall_ne_infty (by decide)
    (fun _ _ _ ↦ OnePoint.coe_ne_infty 0) (by simp)

/-- Concrete order-`4` non-Hadamard array witness: `paleyCube 3 (ZMod 3)` is not a `3`-dimensional
Hadamard array despite its `2`-dimensional layers being Hadamard or all-ones. -/
theorem not_isHadamardArray_paleyCube_three_zmod_three :
    ¬ Matrix.IsHadamardArray (paleyCube 3 (ZMod 3)) :=
  not_isHadamardArray_paleyCube (by decide) (by rw [ZMod.ringChar_zmod_n]; decide)

end AlmostHadamard

end Papers.arxiv_2305_12415
