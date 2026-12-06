module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitry Leites, Irina Shchepochkina,
   "Supertraces on queerified algebras", arXiv:2302.11857, https://arxiv.org/abs/2302.11857v1,
   DOI: https://doi.org/10.1007/s40598-023-00232-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2302_11857.SupertraceGeneralities

/-!
# Supertraces on Queerified Superalgebras: Bigraded Supercommutant (Case 3)

Formalization of Section 2, Theorem 2.1, Case 3 of Dimitry Leites and Irina
Shchepochkina, *"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`), proved for general
(possibly non-unital) associative superalgebras over a commutative ring together with unital
specializations and a finite-dimensional non-unital counterexample, under standard Lean axioms.

## Main declarations

- **Bigraded supercommutant table**:
  - `Papers.arxiv_2302_11857.case3TableCell00`,
    `Papers.arxiv_2302_11857.case3TableCell01`,
    `Papers.arxiv_2302_11857.case3TableCell10`,
    `Papers.arxiv_2302_11857.case3TableCell11`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_bigrading_eq`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_eq_sup_bigrading`:
    exact spanning descriptions of the four `(ZMod 2 × ZMod 2)` homogeneous components `u_{i,j}`
    of `u = (q(A))'` and decomposition `u = u_{0,0} ⊔ u_{0,1} ⊔ u_{1,0} ⊔ u_{1,1}`.
  - `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_zero_one`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_one_one`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_one_one_eq_map_proj_lieDerived`:
    identifications `u_{0,1} = queerInl ((g')₁)` and
    `u_{1,1} = queerPi (Span([x, y]_-, [a, b]_-)) = queerPi (proj 𝒜 0 [A^L, A^L])`.
  - `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_zero_zero_of_invertible_two`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_one_zero_of_invertible_two`:
    when `2` is invertible in `R`, `u_{0,0} = queerInl (A₀² + A₁²)` and the sharp non-unital
    identification `u_{1,0} = queerPi (A₀ · A₁ + A₁ · A₀)`.
  - `Papers.arxiv_2302_11857.oddSupertraceQueerSuper_iff`,
    `Papers.arxiv_2302_11857.IsEvenGradedLieTrace`,
    `Papers.arxiv_2302_11857.oddSupertraceQueerSuperEquiv`:
    canonical `R`-linear equivalence between odd supertraces on `q(A)` and pairs consisting of an
    odd supertrace on `A^S` and an even graded Lie trace on `A^L`.
- **Unital specialization**:
  - `Papers.arxiv_2302_11857.case3_unital_derivedSubmodule_inf_zero_zero`,
    `Papers.arxiv_2302_11857.case3_unital_derivedSubmodule_inf_one_zero`,
    `Papers.arxiv_2302_11857.case3_derivedSubmodule_inf_zero_eq_of_invertible_two`,
    `Papers.arxiv_2302_11857.evenSupertrace_queerSuper_eq_zero_of_invertible_two`:
    when `(A, 𝒜)` is unital and `2` is invertible, `u_{0,0} = (qg)_{0,0}` and
    `u_{1,0} = (qg)_{1,0}`, so `(q(A))' ⊓ q(A)₀ = q(A)₀` and every even supertrace on `q(A)` is
    zero.
- **Non-unital counterexample**:
  - `Papers.arxiv_2302_11857.RightColAlg`,
    `Papers.arxiv_2302_11857.Case3CounterexampleAlg`,
    `Papers.arxiv_2302_11857.case3Counterexample_errata_field`,
    `Papers.arxiv_2302_11857.case3Counterexample_errata_algClosureRat`,
    `Papers.arxiv_2302_11857.case3Counterexample_errata_rat`:
    `6`-dimensional non-unital associative superalgebra inside `Mat(2|2, K)` witnessing
    `u_{1,0} ≠ Π(A₀ · A₁)` over any field `K` of characteristic `≠ 2`, instantiated
    unconditionally over `AlgebraicClosure ℚ` and over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 2, Theorem 2.1, Case 3 (`\label{2.2}`, lines 217–253).

## Formalization Notes

- In `main.tex`, Section 2, Theorem 2.1, Case 3 (`\label{2.2}`,
  line 246 of `arXiv:2302.11857v1`), after listing `[x, Π(a)] = Π(x a - a x)` and
  `[a, Π(x)] = Π(a x + x a)` in column 3 of the spanning table (lines 238–241), the text writes
  `u_{od,ev} = Π(A_{ev} · A_{od})` before specializing to unital `A` on line 248. Because half
  the sum and half the difference of `Π(x a - a x)` and `Π(a x + x a)` yield `Π(x a)` and
  `Π(a x)` independently, for a general (non-unital) associative superalgebra `A` in
  characteristic `≠ 2` the sharp identity is `u_{od,ev} = Π(A_{ev} · A_{od} + A_{od} · A_{ev})`
  (`case3_derivedSubmodule_inf_one_zero_of_invertible_two`). When `A` is unital, both expressions
  equal `Π(A_{od})` (line 248, `case3_unital_derivedSubmodule_inf_one_zero`). For non-unital
  associative superalgebras, `Case3CounterexampleAlg` (`case3Counterexample_errata_field`,
  `case3Counterexample_errata_algClosureRat`, `case3Counterexample_errata_rat`) provides a
  `6`-dimensional parity-dependent counterexample with `u_{1,0} ≠ Π(A₀ · A₁)`.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open Superalgebra

/-! ### Non-unital Case 3: Bigraded supercommutant table cells -/

section Case3TableCells

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]

/-- Column `(0, 0)` span of homogeneous brackets in `q(A)`:
`Span([x, y] = xy - yx, [a, b] = ab + ba, [Π(a), Π(b)] = ab - ba, [Π(x), Π(y)] = xy + yx)`
for `x, y ∈ 𝒜 0` and `a, b ∈ 𝒜 1`. -/
def case3TableCell00 (𝒜 : ZMod 2 → Submodule R A) : Submodule R (QueerAssoc A) :=
  Submodule.span R
    ({queerInl (x * y - y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)} ∪
     {queerInl (a * b + b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)} ∪
     {queerInl (a * b - b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)} ∪
     {queerInl (x * y + y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)})

/-- Definitional unfolding of `case3TableCell00 𝒜`. -/
theorem case3TableCell00_def (𝒜 : ZMod 2 → Submodule R A) :
    case3TableCell00 𝒜 =
      Submodule.span R
        ({queerInl (x * y - y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)} ∪
         {queerInl (a * b + b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)} ∪
         {queerInl (a * b - b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)} ∪
         {queerInl (x * y + y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)}) := rfl

/-- Column `(0, 1)` span of homogeneous brackets in `q(A)`:
`Span([x, a] = xa - ax, [Π(a), Π(x)] = ax - xa)` for `x ∈ 𝒜 0` and `a ∈ 𝒜 1`. -/
def case3TableCell01 (𝒜 : ZMod 2 → Submodule R A) : Submodule R (QueerAssoc A) :=
  Submodule.span R
    ({queerInl (x * a - a * x) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} ∪
     {queerInl (a * x - x * a) | (a ∈ 𝒜 1) (x ∈ 𝒜 0)})

/-- Definitional unfolding of `case3TableCell01 𝒜`. -/
theorem case3TableCell01_def (𝒜 : ZMod 2 → Submodule R A) :
    case3TableCell01 𝒜 =
      Submodule.span R
        ({queerInl (x * a - a * x) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} ∪
         {queerInl (a * x - x * a) | (a ∈ 𝒜 1) (x ∈ 𝒜 0)}) := rfl

/-- Because `a * x - x * a = -(x * a - a * x)`, `case3TableCell01 𝒜` equals the span of
`{queerInl (x * a - a * x) | x ∈ 𝒜 0, a ∈ 𝒜 1}`. -/
theorem case3TableCell01_eq_span (𝒜 : ZMod 2 → Submodule R A) :
    case3TableCell01 𝒜 =
      Submodule.span R {queerInl (x * a - a * x) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} := by
  rw [case3TableCell01_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, x, hx, rfl⟩)
    · exact Submodule.subset_span ⟨x, hx, a, ha, rfl⟩
    · rw [show queerInl (a * x - x * a) = -queerInl (x * a - a * x) by ext <;> simp]
      exact neg_mem (Submodule.subset_span ⟨x, hx, a, ha, rfl⟩)
  · exact Submodule.span_mono Set.subset_union_left

/-- Column `(1, 0)` span of homogeneous brackets in `q(A)`:
`Span([x, Π(a)] = Π(xa - ax), [a, Π(x)] = Π(ax + xa))` for `x ∈ 𝒜 0` and `a ∈ 𝒜 1`. -/
def case3TableCell10 (𝒜 : ZMod 2 → Submodule R A) : Submodule R (QueerAssoc A) :=
  Submodule.span R
    ({queerPi (x * a - a * x) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} ∪
     {queerPi (a * x + x * a) | (a ∈ 𝒜 1) (x ∈ 𝒜 0)})

/-- Definitional unfolding of `case3TableCell10 𝒜`. -/
theorem case3TableCell10_def (𝒜 : ZMod 2 → Submodule R A) :
    case3TableCell10 𝒜 =
      Submodule.span R
        ({queerPi (x * a - a * x) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} ∪
         {queerPi (a * x + x * a) | (a ∈ 𝒜 1) (x ∈ 𝒜 0)}) := rfl

/-- Column `(1, 1)` span of homogeneous brackets in `q(A)`:
`Span([x, Π(y)] = Π(xy - yx), [a, Π(b)] = Π(ab - ba))` for `x, y ∈ 𝒜 0` and `a, b ∈ 𝒜 1`. -/
def case3TableCell11 (𝒜 : ZMod 2 → Submodule R A) : Submodule R (QueerAssoc A) :=
  Submodule.span R
    ({queerPi (x * y - y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)} ∪
     {queerPi (a * b - b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)})

/-- Definitional unfolding of `case3TableCell11 𝒜`. -/
theorem case3TableCell11_def (𝒜 : ZMod 2 → Submodule R A) :
    case3TableCell11 𝒜 =
      Submodule.span R
        ({queerPi (x * y - y * x) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)} ∪
         {queerPi (a * b - b * a) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)}) := rfl

private lemma case3TableCell00_le_bigrading (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    case3TableCell00 𝒜 ≤ queerSuperBigrading 𝒜 (0, 0) := by
  rw [case3TableCell00_def, Submodule.span_le, queerSuperBigrading_zero_zero]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rintro _ (((⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
    ⟨x, hx, y, hy, rfl⟩)
  · exact ⟨_, sub_mem (by simpa using SetLike.mul_mem_graded hx hy)
      (by simpa using SetLike.mul_mem_graded hy hx), rfl⟩
  · exact ⟨_, add_mem (by simpa [h11] using SetLike.mul_mem_graded ha hb)
      (by simpa [h11] using SetLike.mul_mem_graded hb ha), rfl⟩
  · exact ⟨_, sub_mem (by simpa [h11] using SetLike.mul_mem_graded ha hb)
      (by simpa [h11] using SetLike.mul_mem_graded hb ha), rfl⟩
  · exact ⟨_, add_mem (by simpa using SetLike.mul_mem_graded hx hy)
      (by simpa using SetLike.mul_mem_graded hy hx), rfl⟩

private lemma case3TableCell01_le_bigrading (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    case3TableCell01 𝒜 ≤ queerSuperBigrading 𝒜 (0, 1) := by
  rw [case3TableCell01_eq_span, Submodule.span_le, queerSuperBigrading_zero_one]
  rintro _ ⟨x, hx, a, ha, rfl⟩
  exact ⟨_, sub_mem (by simpa [zero_add] using SetLike.mul_mem_graded hx ha)
    (by simpa [add_zero] using SetLike.mul_mem_graded ha hx), rfl⟩

private lemma case3TableCell10_le_bigrading (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    case3TableCell10 𝒜 ≤ queerSuperBigrading 𝒜 (1, 0) := by
  rw [case3TableCell10_def, Submodule.span_le, queerSuperBigrading_one_zero]
  rintro _ (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, x, hx, rfl⟩)
  · exact ⟨_, sub_mem (by simpa [zero_add] using SetLike.mul_mem_graded hx ha)
      (by simpa [add_zero] using SetLike.mul_mem_graded ha hx), rfl⟩
  · exact ⟨_, add_mem (by simpa [add_zero] using SetLike.mul_mem_graded ha hx)
      (by simpa [zero_add] using SetLike.mul_mem_graded hx ha), rfl⟩

private lemma case3TableCell11_le_bigrading (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMul 𝒜] :
    case3TableCell11 𝒜 ≤ queerSuperBigrading 𝒜 (1, 1) := by
  rw [case3TableCell11_def, Submodule.span_le, queerSuperBigrading_one_one]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
  · exact ⟨_, sub_mem (by simpa using SetLike.mul_mem_graded hx hy)
      (by simpa using SetLike.mul_mem_graded hy hx), rfl⟩
  · exact ⟨_, sub_mem (by simpa [h11] using SetLike.mul_mem_graded ha hb)
      (by simpa [h11] using SetLike.mul_mem_graded hb ha), rfl⟩

private lemma case3_bigrading_components_eq
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜]
    {x0 x0' x1 x1' a0 a0' a1 a1' : A}
    (hx0 : x0 ∈ 𝒜 0) (hx0' : x0' ∈ 𝒜 0) (hx1 : x1 ∈ 𝒜 0) (hx1' : x1' ∈ 𝒜 0)
    (ha0 : a0 ∈ 𝒜 1) (ha0' : a0' ∈ 𝒜 1) (ha1 : a1 ∈ 𝒜 1) (ha1' : a1' ∈ 𝒜 1)
    {w : QueerAssoc A}
    (heq : queerInl x0 + queerPi a1 + queerInl a0 + queerPi x1 = w)
    (hfst' : w.fst = x0' + a0') (hsnd' : w.snd = a1' + x1') :
    x0 = x0' ∧ a1 = a1' ∧ a0 = a0' ∧ x1 = x1' := by
  have hfst : x0 + a0 = x0' + a0' := by rw [← hfst', ← heq]; simp
  have hsnd : a1 + x1 = a1' + x1' := by rw [← hsnd', ← heq]; simp
  have hdx : x0 - x0' = a0' - a0 :=
    sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hfst)
  have hdx0 : x0 - x0' = 0 := eq_zero_of_mem_of_mem_add_one 𝒜 (sub_mem hx0 hx0')
    (hdx ▸ sub_mem ha0' ha0)
  have hda : a1 - a1' = x1' - x1 :=
    sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hsnd)
  have hda0 : a1 - a1' = 0 := eq_zero_of_mem_of_mem_add_one 𝒜 (sub_mem ha1 ha1')
    (hda ▸ sub_mem hx1' hx1)
  exact ⟨sub_eq_zero.mp hdx0, sub_eq_zero.mp hda0,
    (sub_eq_zero.mp (hdx ▸ hdx0)).symm, (sub_eq_zero.mp (hda ▸ hda0)).symm⟩

end Case3TableCells

section Case3NonUnitalDerived

attribute [local instance] assocLieRing case2LieAlgebra case2LieSuperalgebra
  queerSuperLieSuperalgebra

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private lemma case3TableCell00_le_derived (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    case3TableCell00 𝒜 ≤ LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) := by
  rw [case3TableCell00_def, Submodule.span_le]
  rintro _ (((⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
    ⟨x, hx, y, hy, rfl⟩)
  · rw [← case3_bracket_even_even 𝒜 hx hy]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [← case3_bracket_odd_odd 𝒜 ha hb]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [← case3_bracket_piOdd_piOdd 𝒜 ha hb]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [← case3_bracket_piEven_piEven 𝒜 hx hy]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _

private lemma case3TableCell01_le_derived (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    case3TableCell01 𝒜 ≤ LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) := by
  rw [case3TableCell01_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, a, ha, rfl⟩
  rw [← case3_bracket_even_odd 𝒜 hx ha]
  exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _

private lemma case3TableCell10_le_derived (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    case3TableCell10 𝒜 ≤ LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) := by
  rw [case3TableCell10_def, Submodule.span_le]
  rintro _ (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, x, hx, rfl⟩)
  · rw [← case3_bracket_even_piOdd 𝒜 hx ha]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [← case3_bracket_odd_piEven 𝒜 ha hx]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _

private lemma case3TableCell11_le_derived (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    case3TableCell11 𝒜 ≤ LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) := by
  rw [case3TableCell11_def, Submodule.span_le]
  rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
  · rw [← case3_bracket_even_piEven 𝒜 hx hy]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
  · rw [← case3_bracket_odd_piOdd 𝒜 ha hb]
    exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _

private lemma case3_derivedSubmodule_le_sup_cells (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ≤
      case3TableCell00 𝒜 ⊔ case3TableCell10 𝒜 ⊔ case3TableCell01 𝒜 ⊔ case3TableCell11 𝒜 := by
  rw [LieSuperalgebra.derivedSubmodule_le_iff]
  intro z₁ z₂
  set S := case3TableCell00 𝒜 ⊔ case3TableCell10 𝒜 ⊔ case3TableCell01 𝒜 ⊔ case3TableCell11 𝒜
  have h00 : case3TableCell00 𝒜 ≤ S := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have h10 : case3TableCell10 𝒜 ≤ S := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have h01 : case3TableCell01 𝒜 ≤ S := le_sup_right.trans le_sup_left
  have h11 : case3TableCell11 𝒜 ≤ S := le_sup_right
  have hx₁ := proj_mem 𝒜 0 z₁.fst; have ha₁ := proj_mem 𝒜 1 z₁.snd
  have hb₁ := proj_mem 𝒜 1 z₁.fst; have hy₁ := proj_mem 𝒜 0 z₁.snd
  have hx₂ := proj_mem 𝒜 0 z₂.fst; have ha₂ := proj_mem 𝒜 1 z₂.snd
  have hb₂ := proj_mem 𝒜 1 z₂.fst; have hy₂ := proj_mem 𝒜 0 z₂.snd
  set z₁₀ := queerInl (proj 𝒜 0 z₁.fst) + queerPi (proj 𝒜 1 z₁.snd)
  set z₁₁ := queerInl (proj 𝒜 1 z₁.fst) + queerPi (proj 𝒜 0 z₁.snd)
  set z₂₀ := queerInl (proj 𝒜 0 z₂.fst) + queerPi (proj 𝒜 1 z₂.snd)
  set z₂₁ := queerInl (proj 𝒜 1 z₂.fst) + queerPi (proj 𝒜 0 z₂.snd)
  have hz₁ : z₁ = z₁₀ + z₁₁ := by ext <;> simp [z₁₀, z₁₁, add_comm (proj 𝒜 1 z₁.snd)]
  have hz₂ : z₂ = z₂₀ + z₂₁ := by ext <;> simp [z₂₀, z₂₁, add_comm (proj 𝒜 1 z₂.snd)]
  have h_ee : (queerSuperLieSuperalgebra 𝒜).bracket z₁₀ z₂₀ ∈ S := by
    dsimp only [z₁₀, z₂₀]; simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [case3_bracket_even_even 𝒜 hx₁ hx₂]
      exact h00 (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨_, hx₁, _, hx₂, rfl⟩))))
    · rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (queerSuperGrading 𝒜) _
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx₂, (𝒜 1).zero_mem⟩),
        case3_bracket_even_piOdd 𝒜 hx₂ ha₁]
      exact neg_mem (h10 (Submodule.subset_span (Or.inl ⟨_, hx₂, _, ha₁, rfl⟩)))
    · rw [case3_bracket_even_piOdd 𝒜 hx₁ ha₂]
      exact h10 (Submodule.subset_span (Or.inl ⟨_, hx₁, _, ha₂, rfl⟩))
    · rw [case3_bracket_piOdd_piOdd 𝒜 ha₁ ha₂]
      exact h00 (Submodule.subset_span (Or.inl (Or.inr ⟨_, ha₁, _, ha₂, rfl⟩)))
  have h_eo : (queerSuperLieSuperalgebra 𝒜).bracket z₁₀ z₂₁ ∈ S := by
    dsimp only [z₁₀, z₂₁]; simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [case3_bracket_even_odd 𝒜 hx₁ hb₂]
      exact h01 (Submodule.subset_span (Or.inl ⟨_, hx₁, _, hb₂, rfl⟩))
    · have hskew :
          (queerSuperLieSuperalgebra 𝒜).bracket (queerPi (proj 𝒜 1 z₁.snd))
            (queerInl (proj 𝒜 1 z₂.fst)) =
          -(queerSuperLieSuperalgebra 𝒜).bracket (queerInl (proj 𝒜 1 z₂.fst))
            (queerPi (proj 𝒜 1 z₁.snd)) := by
        rw [(queerSuperLieSuperalgebra 𝒜).bracket_skew
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨(𝒜 0).zero_mem, ha₁⟩)
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨hb₂, (𝒜 0).zero_mem⟩),
          koszulSign_zero_left, one_smul]
      rw [hskew, case3_bracket_odd_piOdd 𝒜 hb₂ ha₁]
      exact neg_mem (h11 (Submodule.subset_span (Or.inr ⟨_, hb₂, _, ha₁, rfl⟩)))
    · rw [case3_bracket_even_piEven 𝒜 hx₁ hy₂]
      exact h11 (Submodule.subset_span (Or.inl ⟨_, hx₁, _, hy₂, rfl⟩))
    · rw [case3_bracket_piOdd_piEven 𝒜 ha₁ hy₂]
      exact h01 (Submodule.subset_span (Or.inr ⟨_, ha₁, _, hy₂, rfl⟩))
  have h_oe : (queerSuperLieSuperalgebra 𝒜).bracket z₁₁ z₂₀ ∈ S := by
    dsimp only [z₁₁, z₂₀]; simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (queerSuperGrading 𝒜) _
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx₂, (𝒜 1).zero_mem⟩),
        case3_bracket_even_odd 𝒜 hx₂ hb₁]
      exact neg_mem (h01 (Submodule.subset_span (Or.inl ⟨_, hx₂, _, hb₁, rfl⟩)))
    · rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (queerSuperGrading 𝒜) _
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨hx₂, (𝒜 1).zero_mem⟩),
        case3_bracket_even_piEven 𝒜 hx₂ hy₁]
      exact neg_mem (h11 (Submodule.subset_span (Or.inl ⟨_, hx₂, _, hy₁, rfl⟩)))
    · rw [case3_bracket_odd_piOdd 𝒜 hb₁ ha₂]
      exact h11 (Submodule.subset_span (Or.inr ⟨_, hb₁, _, ha₂, rfl⟩))
    · rw [LieSuperalgebra.bracket_skew_of_mem_zero_right (queerSuperGrading 𝒜) _
          ((mem_queerSuperGrading_zero_iff 𝒜).mpr ⟨(𝒜 0).zero_mem, ha₂⟩),
        case3_bracket_piOdd_piEven 𝒜 ha₂ hy₁]
      exact neg_mem (h01 (Submodule.subset_span (Or.inr ⟨_, ha₂, _, hy₁, rfl⟩)))
  have h_oo : (queerSuperLieSuperalgebra 𝒜).bracket z₁₁ z₂₁ ∈ S := by
    dsimp only [z₁₁, z₂₁]; simp only [map_add, LinearMap.add_apply]
    refine add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)
    · rw [case3_bracket_odd_odd 𝒜 hb₁ hb₂]
      exact h00 (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨_, hb₁, _, hb₂, rfl⟩))))
    · have hskew :
          (queerSuperLieSuperalgebra 𝒜).bracket (queerPi (proj 𝒜 0 z₁.snd))
            (queerInl (proj 𝒜 1 z₂.fst)) =
          (queerSuperLieSuperalgebra 𝒜).bracket (queerInl (proj 𝒜 1 z₂.fst))
            (queerPi (proj 𝒜 0 z₁.snd)) := by
        rw [(queerSuperLieSuperalgebra 𝒜).bracket_skew
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨(𝒜 1).zero_mem, hy₁⟩)
          ((mem_queerSuperGrading_one_iff 𝒜).mpr ⟨hb₂, (𝒜 0).zero_mem⟩),
          koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      rw [hskew, case3_bracket_odd_piEven 𝒜 hb₂ hy₁]
      exact h10 (Submodule.subset_span (Or.inr ⟨_, hb₂, _, hy₁, rfl⟩))
    · rw [case3_bracket_odd_piEven 𝒜 hb₁ hy₂]
      exact h10 (Submodule.subset_span (Or.inr ⟨_, hb₁, _, hy₂, rfl⟩))
    · rw [case3_bracket_piEven_piEven 𝒜 hy₁ hy₂]
      exact h00 (Submodule.subset_span (Or.inr ⟨_, hy₁, _, hy₂, rfl⟩))
  rw [hz₁, hz₂, (queerSuperLieSuperalgebra 𝒜).bracket.map_add z₁₀ z₁₁, LinearMap.add_apply,
    ((queerSuperLieSuperalgebra 𝒜).bracket z₁₀).map_add z₂₀ z₂₁,
    ((queerSuperLieSuperalgebra 𝒜).bracket z₁₁).map_add z₂₀ z₂₁]
  exact add_mem (add_mem h_ee h_eo) (add_mem h_oe h_oo)

private lemma case3_extract_cells (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] {w : QueerAssoc A}
    (hw : w ∈ LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜)) :
    ∃ x0 ∈ 𝒜 0, ∃ a1 ∈ 𝒜 1, ∃ a0 ∈ 𝒜 1, ∃ x1 ∈ 𝒜 0,
      queerInl x0 ∈ case3TableCell00 𝒜 ∧ queerPi a1 ∈ case3TableCell10 𝒜 ∧
      queerInl a0 ∈ case3TableCell01 𝒜 ∧ queerPi x1 ∈ case3TableCell11 𝒜 ∧
      w = queerInl x0 + queerPi a1 + queerInl a0 + queerPi x1 := by
  rcases Submodule.mem_sup.mp (case3_derivedSubmodule_le_sup_cells 𝒜 hw) with
    ⟨w3, hw3, b11, hb11, rfl⟩
  rcases Submodule.mem_sup.mp hw3 with ⟨w2, hw2, b01, hb01, rfl⟩
  rcases Submodule.mem_sup.mp hw2 with ⟨b00, hb00, b10, hb10, rfl⟩
  rcases Submodule.mem_map.mp (case3TableCell00_le_bigrading 𝒜 hb00) with ⟨x0, hx0, rfl⟩
  rcases Submodule.mem_map.mp (case3TableCell10_le_bigrading 𝒜 hb10) with ⟨a1, ha1, rfl⟩
  rcases Submodule.mem_map.mp (case3TableCell01_le_bigrading 𝒜 hb01) with ⟨a0, ha0, rfl⟩
  rcases Submodule.mem_map.mp (case3TableCell11_le_bigrading 𝒜 hb11) with ⟨x1, hx1, rfl⟩
  exact ⟨x0, hx0, a1, ha1, a0, ha0, x1, hx1, hb00, hb10, hb01, hb11, rfl⟩

/-- Exact identification of all four `(ZMod 2 × ZMod 2)` homogeneous cells
`u_{i,j} = (q(A))' ⊓ queerSuperBigrading 𝒜 (i, j)` with the four spanning columns of the Case 3
table, valid for any (possibly non-unital) associative `R`-superalgebra `(A, 𝒜)`. -/
theorem case3_derivedSubmodule_inf_bigrading_eq (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] (p : ZMod 2 × ZMod 2) :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 p =
      if p = (0, 0) then case3TableCell00 𝒜
      else if p = (1, 0) then case3TableCell10 𝒜
      else if p = (0, 1) then case3TableCell01 𝒜
      else case3TableCell11 𝒜 := by
  have hq0 : queerInl (0 : A) = 0 := rfl
  have hp0 : queerPi (0 : A) = 0 := rfl
  rcases p with ⟨i, j⟩
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · simp only [↓reduceIte]
    refine le_antisymm ?_
      (le_inf (case3TableCell00_le_derived 𝒜) (case3TableCell00_le_bigrading 𝒜))
    intro w ⟨hwu, hwp⟩
    rcases case3_extract_cells 𝒜 hwu with
      ⟨x0, hx0, a1, ha1, a0, ha0, x1, hx1, hb00, _, _, _, heq⟩
    rcases Submodule.mem_map.mp hwp with ⟨xw, hxw, rfl⟩
    have hc := case3_bigrading_components_eq 𝒜 hx0 hxw hx1 (𝒜 0).zero_mem
      ha0 (𝒜 1).zero_mem ha1 (𝒜 1).zero_mem heq.symm (by simp) (by simp)
    rw [heq, hc.2.1, hc.2.2.1, hc.2.2.2, hq0, hp0, add_zero, add_zero, add_zero]
    exact hb00
  · have hne1 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
    have hne2 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    simp only [hne1, hne2, ↓reduceIte]
    refine le_antisymm ?_
      (le_inf (case3TableCell01_le_derived 𝒜) (case3TableCell01_le_bigrading 𝒜))
    intro w ⟨hwu, hwp⟩
    rcases case3_extract_cells 𝒜 hwu with
      ⟨x0, hx0, a1, ha1, a0, ha0, x1, hx1, _, _, hb01, _, heq⟩
    rcases Submodule.mem_map.mp hwp with ⟨aw, haw, rfl⟩
    have hc := case3_bigrading_components_eq 𝒜 hx0 (𝒜 0).zero_mem hx1 (𝒜 0).zero_mem
      ha0 haw ha1 (𝒜 1).zero_mem heq.symm (by simp) (by simp)
    rw [heq, hc.1, hc.2.1, hc.2.2.2, hq0, hp0, zero_add, zero_add, add_zero]
    exact hb01
  · have hne1 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
    simp only [hne1, ↓reduceIte]
    refine le_antisymm ?_
      (le_inf (case3TableCell10_le_derived 𝒜) (case3TableCell10_le_bigrading 𝒜))
    intro w ⟨hwu, hwp⟩
    rcases case3_extract_cells 𝒜 hwu with
      ⟨x0, hx0, a1, ha1, a0, ha0, x1, hx1, _, hb10, _, _, heq⟩
    rcases Submodule.mem_map.mp hwp with ⟨aw, haw, rfl⟩
    have hc := case3_bigrading_components_eq 𝒜 hx0 (𝒜 0).zero_mem hx1 (𝒜 0).zero_mem
      ha0 (𝒜 1).zero_mem ha1 haw heq.symm (by simp) (by simp)
    rw [heq, hc.1, hc.2.2.1, hc.2.2.2, hq0, hp0, zero_add, add_zero, add_zero]
    exact hb10
  · have hne1 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
    have hne2 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    have hne3 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
    simp only [hne1, hne2, hne3, ↓reduceIte]
    refine le_antisymm ?_
      (le_inf (case3TableCell11_le_derived 𝒜) (case3TableCell11_le_bigrading 𝒜))
    intro w ⟨hwu, hwp⟩
    rcases case3_extract_cells 𝒜 hwu with
      ⟨x0, hx0, a1, ha1, a0, ha0, x1, hx1, _, _, _, hb11, heq⟩
    rcases Submodule.mem_map.mp hwp with ⟨xw, hxw, rfl⟩
    have hc := case3_bigrading_components_eq 𝒜 hx0 (𝒜 0).zero_mem hx1 hxw
      ha0 (𝒜 1).zero_mem ha1 (𝒜 1).zero_mem heq.symm (by simp) (by simp)
    rw [heq, hc.1, hc.2.1, hc.2.2.1, hq0, hp0, zero_add, zero_add, zero_add]
    exact hb11

/-- Explicit table-column identification `u_{0,0} = case3TableCell00 𝒜`. -/
theorem case3_derivedSubmodule_inf_zero_zero_eq_tableCell00 (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0) =
      case3TableCell00 𝒜 := by
  simpa using case3_derivedSubmodule_inf_bigrading_eq 𝒜 (0, 0)

/-- Explicit table-column identification `u_{0,1} = case3TableCell01 𝒜`. -/
theorem case3_derivedSubmodule_inf_zero_one_eq_tableCell01 (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 1) =
      case3TableCell01 𝒜 := by
  have hne1 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
  have hne2 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
  simpa [hne1, hne2] using case3_derivedSubmodule_inf_bigrading_eq 𝒜 (0, 1)

/-- Explicit table-column identification `u_{1,0} = case3TableCell10 𝒜`. -/
theorem case3_derivedSubmodule_inf_one_zero_eq_tableCell10 (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0) =
      case3TableCell10 𝒜 := by
  have hne1 : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0) := by decide
  simpa [hne1] using case3_derivedSubmodule_inf_bigrading_eq 𝒜 (1, 0)

/-- Explicit table-column identification `u_{1,1} = case3TableCell11 𝒜`. -/
theorem case3_derivedSubmodule_inf_one_one_eq_tableCell11 (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 1) =
      case3TableCell11 𝒜 := by
  have hne1 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0) := by decide
  have hne2 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
  have hne3 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
  simpa [hne1, hne2, hne3] using case3_derivedSubmodule_inf_bigrading_eq 𝒜 (1, 1)

/-- Bigraded decomposition `u = u_{0,0} ⊔ u_{0,1} ⊔ u_{1,0} ⊔ u_{1,1}` of
`u := LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜)`. -/
theorem case3_derivedSubmodule_eq_sup_bigrading (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) =
      (LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0)) ⊔
      (LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 1)) ⊔
      (LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0)) ⊔
      (LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 1)) := by
  refine le_antisymm ?_
    (sup_le (sup_le (sup_le inf_le_left inf_le_left) inf_le_left) inf_le_left)
  rw [case3_derivedSubmodule_inf_zero_zero_eq_tableCell00 𝒜,
    case3_derivedSubmodule_inf_zero_one_eq_tableCell01 𝒜,
    case3_derivedSubmodule_inf_one_zero_eq_tableCell10 𝒜,
    case3_derivedSubmodule_inf_one_one_eq_tableCell11 𝒜]
  refine (case3_derivedSubmodule_le_sup_cells 𝒜).trans ?_
  exact sup_le_sup_right
    (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (le_sup_right.trans le_sup_left)) _

/-- In Case 3, `u_{0,1} = u ⊓ queerSuperBigrading 𝒜 (0, 1)` equals the `queerInlLinearMap R A`
image of `(g')₁ = LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 1`. -/
theorem case3_derivedSubmodule_inf_zero_one (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 1) =
      (LieSuperalgebra.derivedSubmodule 𝒜 ⊓ 𝒜 1).map (queerInlLinearMap R A) := by
  rw [case3_derivedSubmodule_inf_zero_one_eq_tableCell01 𝒜, case3TableCell01_eq_span,
    case2_superDerived_inf_one 𝒜]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    exact ⟨x * a - a * x, Submodule.subset_span ⟨x, hx, a, ha, rfl⟩, rfl⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    exact Submodule.subset_span ⟨x, hx, a, ha, rfl⟩

/-- In Case 3, `u_{1,1} = u ⊓ queerSuperBigrading 𝒜 (1, 1)` equals the `queerPiLinearMap R A`
image of `Span([x, y]_-, [a, b]_-)`. -/
theorem case3_derivedSubmodule_inf_one_one (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 1) =
      (Submodule.span R
        ({z | ∃ x ∈ 𝒜 0, ∃ y ∈ 𝒜 0, x * y - y * x = z} ∪
         {z | ∃ a ∈ 𝒜 1, ∃ b ∈ 𝒜 1, a * b - b * a = z})).map (queerPiLinearMap R A) := by
  rw [case3_derivedSubmodule_inf_one_one_eq_tableCell11 𝒜, case3TableCell11_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact ⟨x * y - y * x, Submodule.subset_span (Or.inl ⟨x, hx, y, hy, rfl⟩), rfl⟩
    · exact ⟨a * b - b * a, Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩), rfl⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨x, hx, y, hy, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩)

/-- Equivalently, `u_{1,1}` equals the `queerPiLinearMap R A` image of the even part
`[A^L, A^L] ⊓ 𝒜 0` of the ordinary Lie derived ideal `[A^L, A^L]`. -/
theorem case3_derivedSubmodule_inf_one_one_eq_map_lieDerived_inf_zero
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 1) =
      ((LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0).map (queerPiLinearMap R A) := by
  rw [case3_derivedSubmodule_inf_one_one 𝒜, case2_lieDerived_inf_zero 𝒜]

/-- Equivalently, `u_{1,1}` equals `queerPi (proj 𝒜 0 [A^L, A^L])`. -/
theorem case3_derivedSubmodule_inf_one_one_eq_map_proj_lieDerived
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 1) =
      ((LieAlgebra.derivedSeries R A 1 : Submodule R A).map (proj 𝒜 0)).map
        (queerPiLinearMap R A) := by
  rw [case3_derivedSubmodule_inf_one_one_eq_map_lieDerived_inf_zero 𝒜]
  congr 1
  apply le_antisymm
  · intro w ⟨hwL, hw0⟩
    exact ⟨w, hwL, proj_of_mem_same 𝒜 hw0⟩
  · rw [Submodule.map_le_iff_le_comap]
    conv_lhs => rw [LieAlgebra.coe_derivedSeries_one_eq]
    rw [Submodule.span_le]
    rintro _ ⟨u, v, rfl⟩
    change proj 𝒜 0 ⁅u, v⁆ ∈ (LieAlgebra.derivedSeries R A 1 : Submodule R A) ⊓ 𝒜 0
    have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
    have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have heq : ⁅u, v⁆ =
        (⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆) +
        (⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
      rw [add_lie, lie_add, lie_add]; abel
    have heven : ⁅proj 𝒜 0 u, proj 𝒜 0 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 1 v⁆ ∈ 𝒜 0 :=
      add_mem (by have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv0; rwa [zero_add] at h)
        (by have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv1; rwa [h11] at h)
    have hodd : ⁅proj 𝒜 0 u, proj 𝒜 1 v⁆ + ⁅proj 𝒜 1 u, proj 𝒜 0 v⁆ ∈ 𝒜 1 :=
      add_mem (by have h := case2LieAlgebra_bracket_mem 𝒜 hu0 hv1; rwa [zero_add] at h)
        (by have h := case2LieAlgebra_bracket_mem 𝒜 hu1 hv0; rwa [add_zero] at h)
    rw [heq, map_add, proj_of_mem_same 𝒜 heven, proj_of_mem_ne 𝒜 hodd (by decide), add_zero]
    refine ⟨add_mem ?_ ?_, heven⟩
    · rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨_, _, rfl⟩
    · rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨_, _, rfl⟩

/-- When `2` is invertible in `R`, `u_{0,0} = u ⊓ queerSuperBigrading 𝒜 (0, 0)` equals
`queerInl (A₀² + A₁²)` for any (possibly non-unital) associative `R`-superalgebra `(A, 𝒜)`. -/
theorem case3_derivedSubmodule_inf_zero_zero_of_invertible_two
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0) =
      Submodule.span R
        ({queerInl (x * y) | (x ∈ 𝒜 0) (y ∈ 𝒜 0)} ∪
         {queerInl (a * b) | (a ∈ 𝒜 1) (b ∈ 𝒜 1)}) := by
  rw [case3_derivedSubmodule_inf_zero_zero_eq_tableCell00 𝒜, case3TableCell00_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (((⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
      ⟨x, hx, y, hy, rfl⟩)
    · rw [show queerInl (x * y - y * x) = queerInl (x * y) - queerInl (y * x) by ext <;> simp]
      exact sub_mem (Submodule.subset_span (Or.inl ⟨x, hx, y, hy, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨y, hy, x, hx, rfl⟩))
    · rw [show queerInl (a * b + b * a) = queerInl (a * b) + queerInl (b * a) by ext <;> simp]
      exact add_mem (Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨b, hb, a, ha, rfl⟩))
    · rw [show queerInl (a * b - b * a) = queerInl (a * b) - queerInl (b * a) by ext <;> simp]
      exact sub_mem (Submodule.subset_span (Or.inr ⟨a, ha, b, hb, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨b, hb, a, ha, rfl⟩))
    · rw [show queerInl (x * y + y * x) = queerInl (x * y) + queerInl (y * x) by ext <;> simp]
      exact add_mem (Submodule.subset_span (Or.inl ⟨x, hx, y, hy, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨y, hy, x, hx, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · have hsum : queerInl (x * y - y * x) + queerInl (x * y + y * x) =
          (2 : R) • queerInl (x * y) := by ext <;> simp [two_smul]
      have hid : queerInl (x * y) =
          ⅟(2 : R) • (queerInl (x * y - y * x) + queerInl (x * y + y * x)) := by
        rw [hsum, smul_smul, invOf_mul_self, one_smul]
      rw [hid]
      exact Submodule.smul_mem _ _ (add_mem
        (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨x, hx, y, hy, rfl⟩))))
        (Submodule.subset_span (Or.inr ⟨x, hx, y, hy, rfl⟩)))
    · have hsum : queerInl (a * b + b * a) + queerInl (a * b - b * a) =
          (2 : R) • queerInl (a * b) := by ext <;> simp [two_smul]
      have hid : queerInl (a * b) =
          ⅟(2 : R) • (queerInl (a * b + b * a) + queerInl (a * b - b * a)) := by
        rw [hsum, smul_smul, invOf_mul_self, one_smul]
      rw [hid]
      exact Submodule.smul_mem _ _ (add_mem
        (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))
        (Submodule.subset_span (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))))

/-- Sharp non-unital identification of `u_{1,0}` when `2` is invertible in `R`:
`u ⊓ queerSuperBigrading 𝒜 (1, 0) = Π(A₀ · A₁ + A₁ · A₀)`, the span of
`{queerPi (x * a) | x ∈ 𝒜 0, a ∈ 𝒜 1} ∪ {queerPi (a * x) | a ∈ 𝒜 1, x ∈ 𝒜 0}`. -/
theorem case3_derivedSubmodule_inf_one_zero_of_invertible_two
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0) =
      Submodule.span R
        ({queerPi (x * a) | (x ∈ 𝒜 0) (a ∈ 𝒜 1)} ∪
         {queerPi (a * x) | (a ∈ 𝒜 1) (x ∈ 𝒜 0)}) := by
  rw [case3_derivedSubmodule_inf_one_zero_eq_tableCell10 𝒜, case3TableCell10_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, x, hx, rfl⟩)
    · rw [show queerPi (x * a - a * x) = queerPi (x * a) - queerPi (a * x) by ext <;> simp]
      exact sub_mem (Submodule.subset_span (Or.inl ⟨x, hx, a, ha, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨a, ha, x, hx, rfl⟩))
    · rw [show queerPi (a * x + x * a) = queerPi (a * x) + queerPi (x * a) by ext <;> simp]
      exact add_mem (Submodule.subset_span (Or.inr ⟨a, ha, x, hx, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨x, hx, a, ha, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ (⟨x, hx, a, ha, rfl⟩ | ⟨a, ha, x, hx, rfl⟩)
    · have hsum : queerPi (x * a - a * x) + queerPi (a * x + x * a) =
          (2 : R) • queerPi (x * a) := by
        ext <;> simp [two_smul]
        abel
      have hid : queerPi (x * a) =
          ⅟(2 : R) • (queerPi (x * a - a * x) + queerPi (a * x + x * a)) := by
        rw [hsum, smul_smul, invOf_mul_self, one_smul]
      rw [hid]
      exact Submodule.smul_mem _ _ (add_mem
        (Submodule.subset_span (Or.inl ⟨x, hx, a, ha, rfl⟩))
        (Submodule.subset_span (Or.inr ⟨a, ha, x, hx, rfl⟩)))
    · have hsum : queerPi (a * x + x * a) - queerPi (x * a - a * x) =
          (2 : R) • queerPi (a * x) := by
        ext <;> simp [two_smul]
        abel
      have hid : queerPi (a * x) =
          ⅟(2 : R) • (queerPi (a * x + x * a) - queerPi (x * a - a * x)) := by
        rw [hsum, smul_smul, invOf_mul_self, one_smul]
      rw [hid]
      exact Submodule.smul_mem _ _ (sub_mem
        (Submodule.subset_span (Or.inr ⟨a, ha, x, hx, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨x, hx, a, ha, rfl⟩)))

/-! ### Odd supertraces on `q(A)` in Case 3 -/

/-- Characterization of odd supertraces on `q(A)` in Case 3 for any (possibly non-unital)
associative `R`-superalgebra `(A, 𝒜)`. -/
theorem oddSupertraceQueerSuper_iff (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] (T : QueerAssoc A →ₗ[R] R) :
    IsOddSupertrace (queerSuperGrading 𝒜) T ↔
      (∀ x ∈ 𝒜 0, T (queerInl x) = 0) ∧
      (∀ a ∈ 𝒜 1, T (queerPi a) = 0) ∧
      (∀ x ∈ 𝒜 0, ∀ a ∈ 𝒜 1, T (queerInl (x * a - a * x)) = 0) ∧
      (∀ x ∈ 𝒜 0, ∀ y ∈ 𝒜 0, T (queerPi (x * y - y * x)) = 0) ∧
      (∀ a ∈ 𝒜 1, ∀ b ∈ 𝒜 1, T (queerPi (a * b - b * a)) = 0) := by
  refine ⟨fun ⟨hT, h0⟩ ↦ ?_, fun ⟨hx0, ha1, hxa, hxy, hab⟩ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨fun x hx ↦ h0 (queerInl x) ((mem_queerSuperGrading_zero_iff 𝒜).mpr
        ⟨hx, (𝒜 1).zero_mem⟩),
      fun a ha ↦ h0 (queerPi a) ((mem_queerSuperGrading_zero_iff 𝒜).mpr
        ⟨(𝒜 0).zero_mem, ha⟩),
      fun x hx a ha ↦ ?_, fun x hx y hy ↦ ?_, fun a ha b hb ↦ ?_⟩
    · rw [← case3_bracket_even_odd 𝒜 hx ha]; exact hT _ _
    · rw [← case3_bracket_even_piEven 𝒜 hx hy]; exact hT _ _
    · rw [← case3_bracket_odd_piOdd 𝒜 ha hb]; exact hT _ _
  · have hker0 : queerSuperGrading 𝒜 0 ≤ LinearMap.ker T := by
      intro z hz
      rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz with ⟨hfst, hsnd⟩
      rw [LinearMap.mem_ker, eq_queerInl_add_queerPi z, map_add, hx0 _ hfst, ha1 _ hsnd, add_zero]
    rw [isSupertrace_iff_derivedSubmodule_le (queerSuperGrading 𝒜),
      case3_derivedSubmodule_eq_sup_bigrading 𝒜]
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact inf_le_right.trans ((queerSuperGrading_zero 𝒜 ▸ le_sup_left :
        queerSuperBigrading 𝒜 (0, 0) ≤ queerSuperGrading 𝒜 0).trans hker0)
    · rw [case3_derivedSubmodule_inf_zero_one_eq_tableCell01 𝒜, case3TableCell01_eq_span,
        Submodule.span_le]
      rintro _ ⟨x, hx, a, ha, rfl⟩
      exact hxa x hx a ha
    · exact inf_le_right.trans ((queerSuperGrading_zero 𝒜 ▸ le_sup_right :
        queerSuperBigrading 𝒜 (1, 0) ≤ queerSuperGrading 𝒜 0).trans hker0)
    · rw [case3_derivedSubmodule_inf_one_one_eq_tableCell11 𝒜, case3TableCell11_def,
        Submodule.span_le]
      rintro _ (⟨x, hx, y, hy, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact hxy x hx y hy
      · exact hab a ha b hb
  · intro z hz
    rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz with ⟨hfst, hsnd⟩
    rw [eq_queerInl_add_queerPi z, map_add, hx0 _ hfst, ha1 _ hsnd, add_zero]

/-- An `R`-linear functional `T : A →ₗ[R] R` is an even graded Lie trace on `(A^L, 𝒜)` if it is a
Lie trace on `A^L` vanishing on `𝒜 1`. -/
def IsEvenGradedLieTrace (𝒜 : ZMod 2 → Submodule R A) (T : A →ₗ[R] R) : Prop :=
  IsLieTrace R A T ∧ ∀ a ∈ 𝒜 1, T a = 0

/-- Definitional unfolding of `IsEvenGradedLieTrace 𝒜 T`. -/
theorem isEvenGradedLieTrace_def (𝒜 : ZMod 2 → Submodule R A) (T : A →ₗ[R] R) :
    IsEvenGradedLieTrace 𝒜 T = (IsLieTrace R A T ∧ ∀ a ∈ 𝒜 1, T a = 0) := rfl

/-- Characterization of `IsEvenGradedLieTrace 𝒜 T`. -/
@[simp, grind =]
theorem isEvenGradedLieTrace_iff (𝒜 : ZMod 2 → Submodule R A) {T : A →ₗ[R] R} :
    IsEvenGradedLieTrace 𝒜 T ↔ IsLieTrace R A T ∧ ∀ a ∈ 𝒜 1, T a = 0 := Iff.rfl

/-- The `R`-submodule of even graded Lie traces on `(A^L, 𝒜)`. -/
def evenGradedLieTraceSubmodule (𝒜 : ZMod 2 → Submodule R A) : Submodule R (A →ₗ[R] R) where
  carrier := {T | IsEvenGradedLieTrace 𝒜 T}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' h₁ h₂ :=
    ⟨fun x y ↦ by simp [h₁.1 x y, h₂.1 x y], fun a ha ↦ by simp [h₁.2 a ha, h₂.2 a ha]⟩
  smul_mem' r _ h := ⟨fun x y ↦ by simp [h.1 x y], fun a ha ↦ by simp [h.2 a ha]⟩

/-- Additive commutative group structure on the subtype of even graded Lie traces on `(A^L, 𝒜)`. -/
instance instAddCommGroupEvenGradedLieTraceSubtype (𝒜 : ZMod 2 → Submodule R A) :
    AddCommGroup {T : A →ₗ[R] R // IsEvenGradedLieTrace 𝒜 T} :=
  (evenGradedLieTraceSubmodule 𝒜).addCommGroup

/-- `R`-module structure on the subtype of even graded Lie traces on `(A^L, 𝒜)`. -/
instance instModuleEvenGradedLieTraceSubtype (𝒜 : ZMod 2 → Submodule R A) :
    Module R {T : A →ₗ[R] R // IsEvenGradedLieTrace 𝒜 T} :=
  (evenGradedLieTraceSubmodule 𝒜).module

/-- Canonical `R`-linear equivalence identifying odd supertraces on `q(A)` in Case 3 with pairs
`(τ₀, τ₁)` consisting of an odd supertrace `τ₀` on `A^S` and an even graded Lie trace `τ₁` on
`A^L`. -/
def oddSupertraceQueerSuperEquiv (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜] :
    {T : QueerAssoc A →ₗ[R] R // IsOddSupertrace (queerSuperGrading 𝒜) T} ≃ₗ[R]
      {τ₀ : A →ₗ[R] R // IsOddSupertrace 𝒜 τ₀} ×
      {τ₁ : A →ₗ[R] R // IsEvenGradedLieTrace 𝒜 τ₁} where
  toFun T :=
    have hT := (oddSupertraceQueerSuper_iff 𝒜 T.1).mp T.2
    ⟨⟨T.1.comp (queerInlLinearMap R A), (isOddSupertrace_iff 𝒜).mpr
      ⟨(isSupertrace_iff 𝒜).mpr fun u v ↦ by
        have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
        have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
        have heq : (case2LieSuperalgebra 𝒜).bracket u v =
            ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 0 v) +
              (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 1 v)) +
            ((case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 1 v) +
              (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 0 v)) := by
          conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
          simp only [map_add, LinearMap.add_apply]; abel
        have h00_mem : (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 0 u) (proj 𝒜 0 v) ∈ 𝒜 0 := by
          have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu0 hv0; rwa [zero_add] at h
        have h11_mem : (case2LieSuperalgebra 𝒜).bracket (proj 𝒜 1 u) (proj 𝒜 1 v) ∈ 𝒜 0 := by
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          have h := LieSuperalgebra.bracket_mem_grading (ℒ := 𝒜) hu1 hv1; rwa [h11] at h
        rw [heq, map_add, map_add, map_add]
        simp only [LinearMap.comp_apply, queerInlLinearMap_apply]
        rw [hT.1 _ h00_mem, hT.1 _ h11_mem,
          zero_add, zero_add, case2LieSuperalgebra_bracket_even_odd 𝒜 hu0 hv1,
          case2LieSuperalgebra_bracket_odd_even 𝒜 hu1 hv0,
          show queerInl (proj 𝒜 1 u * proj 𝒜 0 v - proj 𝒜 0 v * proj 𝒜 1 u) =
            -queerInl (proj 𝒜 0 v * proj 𝒜 1 u - proj 𝒜 1 u * proj 𝒜 0 v) by ext <;> simp,
          hT.2.2.1 _ hu0 _ hv1, map_neg, hT.2.2.1 _ hv0 _ hu1, neg_zero, add_zero],
      fun x hx ↦ hT.1 x hx⟩⟩,
     ⟨T.1.comp (queerPiLinearMap R A), (isEvenGradedLieTrace_iff 𝒜).mpr
      ⟨(isLieTrace_iff R A).mpr fun u v ↦ by
        rw [Ring.lie_def]
        have hu0 := proj_mem 𝒜 0 u; have hu1 := proj_mem 𝒜 1 u
        have hv0 := proj_mem 𝒜 0 v; have hv1 := proj_mem 𝒜 1 v
        have heq : u * v - v * u =
            ((proj 𝒜 0 u * proj 𝒜 0 v - proj 𝒜 0 v * proj 𝒜 0 u) +
              (proj 𝒜 1 u * proj 𝒜 1 v - proj 𝒜 1 v * proj 𝒜 1 u)) +
            ((proj 𝒜 0 u * proj 𝒜 1 v - proj 𝒜 1 v * proj 𝒜 0 u) +
              (proj 𝒜 1 u * proj 𝒜 0 v - proj 𝒜 0 v * proj 𝒜 1 u)) := by
          conv_lhs => rw [← proj_zero_add_proj_one 𝒜 u, ← proj_zero_add_proj_one 𝒜 v]
          simp only [mul_add, add_mul]; abel
        rw [heq, map_add, map_add, map_add]
        simp only [LinearMap.comp_apply, queerPiLinearMap_apply]
        rw [hT.2.2.2.1 _ hu0 _ hv0, hT.2.2.2.2 _ hu1 _ hv1,
          hT.2.1 _ (sub_mem (by simpa [zero_add] using SetLike.mul_mem_graded hu0 hv1)
            (by simpa [add_zero] using SetLike.mul_mem_graded hv1 hu0)),
          hT.2.1 _ (sub_mem (by simpa [add_zero] using SetLike.mul_mem_graded hu1 hv0)
            (by simpa [zero_add] using SetLike.mul_mem_graded hv0 hu1))]
        simp,
      fun a ha ↦ hT.2.1 a ha⟩⟩⟩
  invFun p :=
    ⟨p.1.1.comp (queerFstLinearMap R A) + p.2.1.comp (queerSndLinearMap R A),
      (oddSupertraceQueerSuper_iff 𝒜 _).mpr
        ⟨fun x hx ↦ by simp [p.1.2.2 x hx],
         fun a ha ↦ by simp [p.2.2.2 a ha],
         fun x hx a ha ↦ by
           simp [← case2LieSuperalgebra_bracket_even_odd 𝒜 hx ha, p.1.2.1 x a],
         fun x _ y _ ↦ by
           simp [← Ring.lie_def, p.2.2.1 x y],
         fun a _ b _ ↦ by
           simp [← Ring.lie_def, p.2.2.1 a b]⟩⟩
  left_inv T := Subtype.ext <| LinearMap.ext fun z ↦ by
    conv_rhs => rw [eq_queerInl_add_queerPi z]
    simp
  right_inv _ := Prod.ext (Subtype.ext <| LinearMap.ext fun _ ↦ by simp)
    (Subtype.ext <| LinearMap.ext fun _ ↦ by simp)
  map_add' _ _ := Prod.ext (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
    (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Prod.ext (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)
    (Subtype.ext <| LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem oddSupertraceQueerSuperEquiv_symm_apply (𝒜 : ZMod 2 → Submodule R A)
    [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
    (p : let _ := case2LieSuperalgebra 𝒜
      let _ := assocLieRing A
      let _ := assocLieAlgebra R A
      {τ₀ : A →ₗ[R] R // IsOddSupertrace 𝒜 τ₀} ×
        {τ₁ : A →ₗ[R] R // IsEvenGradedLieTrace 𝒜 τ₁}) :
    ((oddSupertraceQueerSuperEquiv 𝒜).symm p : QueerAssoc A →ₗ[R] R) =
      p.1.1.comp (queerFstLinearMap R A) + p.2.1.comp (queerSndLinearMap R A) := rfl

end Case3NonUnitalDerived

/-! ### Unital specialization in Case 3 -/

section Case3Unital

attribute [local instance] assocLieRing case2LieAlgebra case2LieSuperalgebra
  queerSuperLieSuperalgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- When `(A, 𝒜)` is unital and `2` is invertible in `R`, `u_{0,0} = queerSuperBigrading 𝒜 (0, 0) =
queerInl (𝒜 0)`. -/
theorem case3_unital_derivedSubmodule_inf_zero_zero
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [GradedAlgebra 𝒜]
    [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0) =
      queerSuperBigrading 𝒜 (0, 0) := by
  refine le_antisymm inf_le_right fun z hz ↦ ⟨?_, hz⟩
  rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
  have hm : queerInl ((1 : A) * x) ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0) := by
    rw [case3_derivedSubmodule_inf_zero_zero_of_invertible_two 𝒜]
    exact Submodule.subset_span (Or.inl ⟨1, SetLike.GradedOne.one_mem, x, hx, rfl⟩)
  simpa [one_mul] using hm.1

/-- When `(A, 𝒜)` is unital and `2` is invertible in `R`, `u_{1,0} = queerSuperBigrading 𝒜 (1, 0) =
queerPi (𝒜 1)`. -/
theorem case3_unital_derivedSubmodule_inf_one_zero
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [GradedAlgebra 𝒜]
    [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0) =
      queerSuperBigrading 𝒜 (1, 0) := by
  refine le_antisymm inf_le_right fun z hz ↦ ⟨?_, hz⟩
  rcases Submodule.mem_map.mp hz with ⟨a, ha, rfl⟩
  have hm : queerPi ((1 : A) * a) ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0) := by
    rw [case3_derivedSubmodule_inf_one_zero_of_invertible_two 𝒜]
    exact Submodule.subset_span (Or.inl ⟨1, SetLike.GradedOne.one_mem, a, ha, rfl⟩)
  simpa [one_mul] using hm.1

/-- When `(A, 𝒜)` is unital and `2` is invertible in `R`, `(q(A))' ⊓ q(A)₀ = q(A)₀`. -/
theorem case3_derivedSubmodule_inf_zero_eq_of_invertible_two
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [GradedAlgebra 𝒜]
    [Invertible (2 : R)] :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperGrading 𝒜 0 =
      queerSuperGrading 𝒜 0 := by
  refine le_antisymm inf_le_right fun z hz ↦ ⟨?_, hz⟩
  rcases (mem_queerSuperGrading_zero_iff 𝒜).mp hz with ⟨hfst, hsnd⟩
  have h00 : queerInl z.fst ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (0, 0) := by
    rw [case3_unital_derivedSubmodule_inf_zero_zero 𝒜, queerSuperBigrading_zero_zero]
    exact ⟨z.fst, hfst, rfl⟩
  have h10 : queerPi z.snd ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperBigrading 𝒜 (1, 0) := by
    rw [case3_unital_derivedSubmodule_inf_one_zero 𝒜, queerSuperBigrading_one_zero]
    exact ⟨z.snd, hsnd, rfl⟩
  rw [eq_queerInl_add_queerPi z]
  exact add_mem h00.1 h10.1

/-- Unital vanishing in Case 3: when `2` is invertible in `R`, every even supertrace on `q(A)`
vanishes identically. -/
theorem evenSupertrace_queerSuper_eq_zero_of_invertible_two
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [GradedAlgebra 𝒜]
    [Invertible (2 : R)] {T : QueerAssoc A →ₗ[R] R}
    (hT : IsEvenSupertrace (queerSuperGrading 𝒜) T) :
    T = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  rw [← proj_zero_add_proj_one (queerSuperGrading 𝒜) z, map_add,
    hT.2 _ (proj_mem (queerSuperGrading 𝒜) 1 z), add_zero, LinearMap.zero_apply]
  have hp0 : proj (queerSuperGrading 𝒜) 0 z ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading 𝒜) ⊓ queerSuperGrading 𝒜 0 := by
    rw [case3_derivedSubmodule_inf_zero_eq_of_invertible_two 𝒜]
    exact proj_mem (queerSuperGrading 𝒜) 0 z
  exact (isSupertrace_iff_derivedSubmodule_le (queerSuperGrading 𝒜) T).mp hT.1 hp0.1

/-- When `(A, 𝒜)` is unital and `2` is invertible in `R`,
`evenSupertraceSubmodule (queerSuperGrading 𝒜)` is trivial (`⊥`). -/
theorem evenSupertraceSubmodule_queerSuper_eq_bot_of_invertible_two
    (𝒜 : ZMod 2 → Submodule R A) [DirectSum.Decomposition 𝒜] [GradedAlgebra 𝒜]
    [Invertible (2 : R)] :
    evenSupertraceSubmodule (queerSuperGrading 𝒜) = ⊥ :=
  eq_bot_iff.mpr fun _ hT ↦
    (Submodule.mem_bot R).mpr (evenSupertrace_queerSuper_eq_zero_of_invertible_two 𝒜 hT)

end Case3Unital

/-! ### Finite-dimensional non-unital counterexample to `u_{1,0} = Π(A₀ · A₁)` -/

section Case3Counterexample

/-- Two-dimensional non-unital `K`-algebra `RightColAlg K` modeling the right-column subalgebra
`{ [[0, a], [0, x]] }` of `Mat(1|1, K)` with multiplication `⟨x₁, a₁⟩ * ⟨x₂, a₂⟩ = ⟨x₁ x₂, a₁ x₂⟩`,
for which `B₀ · B₁ = 0` while `B₁ · B₀ ≠ 0`. -/
@[ext]
structure RightColAlg (K : Type*) where
  /-- Bottom-right `(1, 1)` coordinate (even parity `0`). -/
  x : K
  /-- Top-right `(0, 1)` coordinate (odd parity `1`). -/
  a : K

instance instZeroRightColAlg (K : Type*) [Zero K] : Zero (RightColAlg K) := ⟨⟨0, 0⟩⟩
instance instAddRightColAlg (K : Type*) [Add K] : Add (RightColAlg K) :=
  ⟨fun u v ↦ ⟨u.x + v.x, u.a + v.a⟩⟩
instance instNegRightColAlg (K : Type*) [Neg K] : Neg (RightColAlg K) :=
  ⟨fun u ↦ ⟨-u.x, -u.a⟩⟩
instance instSubRightColAlg (K : Type*) [Sub K] : Sub (RightColAlg K) :=
  ⟨fun u v ↦ ⟨u.x - v.x, u.a - v.a⟩⟩
instance instSMulRightColAlg (R K : Type*) [SMul R K] : SMul R (RightColAlg K) :=
  ⟨fun r u ↦ ⟨r • u.x, r • u.a⟩⟩
instance instMulRightColAlg (K : Type*) [Mul K] : Mul (RightColAlg K) :=
  ⟨fun u v ↦ ⟨u.x * v.x, u.a * v.x⟩⟩

@[simp]
private lemma rightColAlg_zero_x (K : Type*) [Zero K] : (0 : RightColAlg K).x = 0 := rfl
@[simp]
private lemma rightColAlg_zero_a (K : Type*) [Zero K] : (0 : RightColAlg K).a = 0 := rfl
@[simp]
private lemma rightColAlg_add_x {K : Type*} [Add K] (u v : RightColAlg K) :
    (u + v).x = u.x + v.x := rfl
@[simp]
private lemma rightColAlg_add_a {K : Type*} [Add K] (u v : RightColAlg K) :
    (u + v).a = u.a + v.a := rfl
@[simp]
private lemma rightColAlg_neg_x {K : Type*} [Neg K] (u : RightColAlg K) : (-u).x = -u.x := rfl
@[simp]
private lemma rightColAlg_neg_a {K : Type*} [Neg K] (u : RightColAlg K) : (-u).a = -u.a := rfl
@[simp]
private lemma rightColAlg_sub_x {K : Type*} [Sub K] (u v : RightColAlg K) :
    (u - v).x = u.x - v.x := rfl
@[simp]
private lemma rightColAlg_sub_a {K : Type*} [Sub K] (u v : RightColAlg K) :
    (u - v).a = u.a - v.a := rfl
@[simp]
private lemma rightColAlg_smul_x {R K : Type*} [SMul R K] (r : R) (u : RightColAlg K) :
    (r • u).x = r • u.x := rfl
@[simp]
private lemma rightColAlg_smul_a {R K : Type*} [SMul R K] (r : R) (u : RightColAlg K) :
    (r • u).a = r • u.a := rfl
@[simp]
private lemma rightColAlg_mul_x {K : Type*} [Mul K] (u v : RightColAlg K) :
    (u * v).x = u.x * v.x := rfl
@[simp]
private lemma rightColAlg_mul_a {K : Type*} [Mul K] (u v : RightColAlg K) :
    (u * v).a = u.a * v.x := rfl

instance instAddCommGroupRightColAlg (K : Type*) [AddCommGroup K] :
    AddCommGroup (RightColAlg K) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instNonUnitalRingRightColAlg (K : Type*) [CommRing K] :
    NonUnitalRing (RightColAlg K) where
  __ := instAddCommGroupRightColAlg K
  left_distrib _ _ _ := by ext <;> simp [left_distrib]
  right_distrib _ _ _ := by ext <;> simp [right_distrib]
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp [mul_assoc]

instance instModuleRightColAlg (K : Type*) [CommRing K] : Module K (RightColAlg K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [smul_eq_mul, mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_eq_mul, left_distrib]
  add_smul _ _ _ := by ext <;> simp [smul_eq_mul, right_distrib]
  zero_smul _ := by ext <;> simp

instance instIsScalarTowerRightColAlg (K : Type*) [CommRing K] :
    IsScalarTower K (RightColAlg K) (RightColAlg K) where
  smul_assoc _ _ _ := by ext <;> simp [smul_eq_mul, mul_assoc]

instance instSMulCommClassRightColAlg (K : Type*) [CommRing K] :
    SMulCommClass K (RightColAlg K) (RightColAlg K) where
  smul_comm _ _ _ := by ext <;> simp [smul_eq_mul, mul_left_comm]

/-- Canonical `K`-linear equivalence `RightColAlg K ≃ₗ[K] K × K`. -/
def rightColAlgLinearEquivProd (K : Type*) [CommRing K] :
    RightColAlg K ≃ₗ[K] K × K where
  toFun u := (u.x, u.a)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instModuleFiniteRightColAlg (K : Type*) [CommRing K] :
    Module.Finite K (RightColAlg K) := by
  classical
  exact ⟨⟨{⟨1, 0⟩, ⟨0, 1⟩}, eq_top_iff.mpr fun u _ ↦ by
    have hu : u = u.x • (⟨1, 0⟩ : RightColAlg K) + u.a • ⟨0, 1⟩ := by ext <;> simp
    rw [hu]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩⟩

/-- Injective non-unital `K`-algebra embedding `⟨x, a⟩ ↦ [[0, a], [0, x]]` of `RightColAlg K`
into `Matrix (Fin 2) (Fin 2) K`. -/
def rightColToMatrix2 (K : Type*) [CommRing K] :
    RightColAlg K →ₙₐ[K] Matrix (Fin 2) (Fin 2) K where
  toFun u := Matrix.of fun i j ↦ if j = 0 then 0 else if i = 0 then u.a else u.x
  map_smul' r u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `rightColToMatrix2 K` is injective. -/
theorem rightColToMatrix2_injective (K : Type*) [CommRing K] :
    Function.Injective (rightColToMatrix2 K) := by
  intro u v h
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [rightColToMatrix2, NonUnitalAlgHom.coe_mk, Matrix.of_apply,
    Fin.one_eq_zero_iff, ↓reduceIte] at h11 h01
  exact RightColAlg.ext h11 h01

/-- Six-dimensional non-unital associative superalgebra
`Case3CounterexampleAlg K := RightColAlg K × Matrix (Fin 2) (Fin 2) K`, realized inside
`Mat(2|2, K)`, combining the non-unital factor `RightColAlg K` (`B₀ · B₁ = 0 ≠ B₁ · B₀`) with
`Mat(1|1, K)` so that `A^S` genuinely depends on parity. -/
abbrev Case3CounterexampleAlg (K : Type*) :=
  RightColAlg K × Matrix (Fin 2) (Fin 2) K

/-- Injective block-matrix realization of `Case3CounterexampleAlg K` inside
`Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K`. -/
def case3CounterexampleToBlockMatrix (K : Type*) [CommRing K] :
    Case3CounterexampleAlg K →ₙₐ[K] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K where
  toFun z := Matrix.fromBlocks (rightColToMatrix2 K z.1) 0 0 z.2
  map_smul' r z := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  map_zero' := by simp [Matrix.fromBlocks_zero]
  map_add' z₁ z₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    simpa using (Matrix.fromBlocks_add (rightColToMatrix2 K z₁.1) 0 0 z₁.2
      (rightColToMatrix2 K z₂.1) 0 0 z₂.2).symm
  map_mul' z₁ z₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Matrix.fromBlocks_multiply, mul_zero,
      zero_mul, add_zero, zero_add]

/-- `case3CounterexampleToBlockMatrix K` is injective. -/
theorem case3CounterexampleToBlockMatrix_injective (K : Type*) [CommRing K] :
    Function.Injective (case3CounterexampleToBlockMatrix K) := by
  intro z₁ z₂ h
  have h' : Matrix.fromBlocks (rightColToMatrix2 K z₁.1) 0 0 z₁.2 =
      Matrix.fromBlocks (rightColToMatrix2 K z₂.1) 0 0 z₂.2 := h
  rw [Matrix.fromBlocks_inj] at h'
  exact Prod.ext (rightColToMatrix2_injective K h'.1) h'.2.2.2

/-- Even homogeneous projection on `Case3CounterexampleAlg K`. -/
def case3CounterexampleEvenProj (K : Type*) [CommRing K] :
    Case3CounterexampleAlg K →ₗ[K] Case3CounterexampleAlg K where
  toFun z :=
    (⟨z.1.x, 0⟩, Matrix.of fun i j ↦ if i = j then z.2 i j else 0)
  map_add' z₁ z₂ := by
    refine Prod.ext (by ext <;> simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r z := by
    refine Prod.ext (by ext <;> simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Odd homogeneous projection on `Case3CounterexampleAlg K`. -/
def case3CounterexampleOddProj (K : Type*) [CommRing K] :
    Case3CounterexampleAlg K →ₗ[K] Case3CounterexampleAlg K where
  toFun z :=
    (⟨0, z.1.a⟩, Matrix.of fun i j ↦ if i = j then 0 else z.2 i j)
  map_add' z₁ z₂ := by
    refine Prod.ext (by ext <;> simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r z := by
    refine Prod.ext (by ext <;> simp) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `ZMod 2`-grading on `Case3CounterexampleAlg K` combining `(x, a)` parity on `RightColAlg K`
with the standard `(1|1)` checkerboard parity on `Matrix (Fin 2) (Fin 2) K`. -/
def case3CounterexampleGrading (K : Type*) [CommRing K] (i : ZMod 2) :
    Submodule K (Case3CounterexampleAlg K) :=
  if i = 0 then LinearMap.range (case3CounterexampleEvenProj K)
  else LinearMap.range (case3CounterexampleOddProj K)

/-- Definitional unfolding of `case3CounterexampleGrading K`. -/
theorem case3CounterexampleGrading_def (K : Type*) [CommRing K] (i : ZMod 2) :
    case3CounterexampleGrading K i =
      if i = 0 then LinearMap.range (case3CounterexampleEvenProj K)
      else LinearMap.range (case3CounterexampleOddProj K) := rfl

/-- Membership in `case3CounterexampleGrading K 0`. -/
@[simp, grind =]
theorem mem_case3CounterexampleGrading_zero_iff {K : Type*} [CommRing K]
    {z : Case3CounterexampleAlg K} :
    z ∈ case3CounterexampleGrading K 0 ↔
      z.1.a = 0 ∧ z.2 0 1 = 0 ∧ z.2 1 0 = 0 := by
  rw [case3CounterexampleGrading_def]
  simp only [↓reduceIte, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    simp [case3CounterexampleEvenProj]
  · rintro ⟨ha, h01, h10⟩
    refine ⟨z, Prod.ext (RightColAlg.ext rfl ha.symm) ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp_all [case3CounterexampleEvenProj]

/-- Membership in `case3CounterexampleGrading K 1`. -/
@[simp, grind =]
theorem mem_case3CounterexampleGrading_one_iff {K : Type*} [CommRing K]
    {z : Case3CounterexampleAlg K} :
    z ∈ case3CounterexampleGrading K 1 ↔
      z.1.x = 0 ∧ z.2 0 0 = 0 ∧ z.2 1 1 = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [case3CounterexampleGrading_def]
  simp only [h10, ↓reduceIte, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    simp [case3CounterexampleOddProj]
  · rintro ⟨hx, h00, h11⟩
    refine ⟨z, Prod.ext (RightColAlg.ext hx.symm rfl) ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp_all [case3CounterexampleOddProj]

/-- Internal `ZMod 2`-direct-sum decomposition on `Case3CounterexampleAlg K`. -/
instance instDecompositionCase3CounterexampleGrading (K : Type*) [CommRing K] :
    DirectSum.Decomposition (case3CounterexampleGrading K) :=
  let p0 : Case3CounterexampleAlg K →ₗ[K] ↥(case3CounterexampleGrading K 0) :=
    (case3CounterexampleEvenProj K).codRestrict (case3CounterexampleGrading K 0) fun z ↦
      mem_case3CounterexampleGrading_zero_iff.mpr (by simp [case3CounterexampleEvenProj])
  let p1 : Case3CounterexampleAlg K →ₗ[K] ↥(case3CounterexampleGrading K 1) :=
    (case3CounterexampleOddProj K).codRestrict (case3CounterexampleGrading K 1) fun z ↦
      mem_case3CounterexampleGrading_one_iff.mpr (by simp [case3CounterexampleOddProj])
  DirectSum.Decomposition.ofLinearMap (case3CounterexampleGrading K)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(case3CounterexampleGrading K i)) 0).comp p0 +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(case3CounterexampleGrading K i)) 1).comp p1)
    (LinearMap.ext fun z ↦ by
      refine Prod.ext (by ext <;>
        simp [p0, p1, case3CounterexampleEvenProj, case3CounterexampleOddProj]) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [p0, p1, case3CounterexampleEvenProj, case3CounterexampleOddProj])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rcases mem_case3CounterexampleGrading_zero_iff.mp y.2 with ⟨ha, h01, h10⟩
        have h0 : p0 y.1 = y := Subtype.ext <| Prod.ext
          (RightColAlg.ext rfl ha.symm)
          (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [p0, case3CounterexampleEvenProj])
        have h1 : p1 y.1 = 0 := Subtype.ext <| Prod.ext
          (RightColAlg.ext rfl ha)
          (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [p1, case3CounterexampleOddProj])
        rw [h0, h1, map_zero, add_zero]
      · rcases mem_case3CounterexampleGrading_one_iff.mp y.2 with ⟨hx, h00, h11⟩
        have h0 : p0 y.1 = 0 := Subtype.ext <| Prod.ext
          (RightColAlg.ext hx rfl)
          (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [p0, case3CounterexampleEvenProj])
        have h1 : p1 y.1 = y := Subtype.ext <| Prod.ext
          (RightColAlg.ext hx.symm rfl)
          (by ext i j; fin_cases i <;> fin_cases j <;> simp_all [p1, case3CounterexampleOddProj])
        rw [h0, h1, map_zero, zero_add])

/-- `ZMod 2`-graded multiplication on `Case3CounterexampleAlg K`. -/
instance instGradedMulCase3CounterexampleGrading (K : Type*) [CommRing K] :
    SetLike.GradedMul (case3CounterexampleGrading K) where
  mul_mem {i j u v} hu hv := by
    have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    have h10 : (1 : ZMod 2) + 0 = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases eq_zero_or_eq_one i with rfl | rfl <;>
      rcases eq_zero_or_eq_one j with rfl | rfl
    · rcases mem_case3CounterexampleGrading_zero_iff.mp hu with ⟨hua, hu01, hu10⟩
      rcases mem_case3CounterexampleGrading_zero_iff.mp hv with ⟨hva, hv01, hv10⟩
      rw [add_zero, mem_case3CounterexampleGrading_zero_iff]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hua, hu01, hu10, hv01, hv10]
    · rcases mem_case3CounterexampleGrading_zero_iff.mp hu with ⟨_, hu01, hu10⟩
      rcases mem_case3CounterexampleGrading_one_iff.mp hv with ⟨hvx, hv00, hv11⟩
      rw [h01, mem_case3CounterexampleGrading_one_iff]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hvx, hu01, hu10, hv00, hv11]
    · rcases mem_case3CounterexampleGrading_one_iff.mp hu with ⟨hux, hu00, hu11⟩
      rcases mem_case3CounterexampleGrading_zero_iff.mp hv with ⟨_, hv01, hv10⟩
      rw [h10, mem_case3CounterexampleGrading_one_iff]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hux, hu00, hu11, hv01, hv10]
    · rcases mem_case3CounterexampleGrading_one_iff.mp hu with ⟨_, hu00, hu11⟩
      rcases mem_case3CounterexampleGrading_one_iff.mp hv with ⟨hvx, hv00, hv11⟩
      rw [h11, mem_case3CounterexampleGrading_zero_iff]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hvx, hu00, hu11, hv00, hv11]

/-- Over a field `K`, `Case3CounterexampleAlg K` has dimension `6`. -/
theorem finrank_case3CounterexampleAlg (K : Type*) [Field K] :
    Module.finrank K (Case3CounterexampleAlg K) = 6 := by
  rw [Module.finrank_prod, LinearEquiv.finrank_eq (rightColAlgLinearEquivProd K),
    Module.finrank_prod, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin]
  norm_num

/-- `Case3CounterexampleAlg K` has no left multiplicative identity over any nontrivial ring `K`. -/
theorem case3CounterexampleAlg_not_hasLeftOne (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ ∃ e : Case3CounterexampleAlg K, ∀ z : Case3CounterexampleAlg K, e * z = z := by
  rintro ⟨e, he⟩
  have h := congrArg (fun z : Case3CounterexampleAlg K ↦ z.1.a) (he (⟨0, 1⟩, 0))
  simp only [Prod.fst_mul, rightColAlg_mul_a, mul_zero] at h
  exact zero_ne_one h

attribute [local instance] assocLieRing queerSuperLieSuperalgebra

/-- Over any commutative ring `K` with `(2 : K) ≠ 0`, the supercommutator on
`(Case3CounterexampleAlg K)^S` differs from the ordinary commutator on
`(Case3CounterexampleAlg K)^L`, witnessing genuine parity-dependence. -/
theorem case3CounterexampleAlg_superbracket_ne_commutator (K : Type*) [CommRing K]
    (h2 : (2 : K) ≠ 0) :
    (fun z₁ z₂ : Case3CounterexampleAlg K ↦
      (case2LieSuperalgebra (case3CounterexampleGrading K)).bracket z₁ z₂) ≠
      fun z₁ z₂ ↦ ⁅z₁, z₂⁆ := by
  intro h
  let z₁ : Case3CounterexampleAlg K := (0, Matrix.single 0 1 1)
  let z₂ : Case3CounterexampleAlg K := (0, Matrix.single 1 0 1)
  have hz₁ : z₁ ∈ case3CounterexampleGrading K 1 := by
    rw [mem_case3CounterexampleGrading_one_iff]
    simp [z₁]
  have hz₂ : z₂ ∈ case3CounterexampleGrading K 1 := by
    rw [mem_case3CounterexampleGrading_one_iff]
    simp [z₂]
  have heval := congrFun (congrFun h z₁) z₂
  rw [case2LieSuperalgebra_bracket_odd_odd (case3CounterexampleGrading K) hz₁ hz₂,
    Ring.lie_def] at heval
  have hmat := congrFun (congrFun (congrArg Prod.snd heval) 1) 1
  simp only [z₁, z₂, Prod.snd_add, Prod.snd_sub, Prod.snd_mul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply,
    zero_ne_one, and_self, and_false, false_and, ↓reduceIte, mul_one,
    mul_zero, zero_add, add_zero, zero_sub] at hmat
  have htwo : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact add_eq_zero_iff_eq_neg.mpr hmat
  exact h2 htwo

/-- Counterexample over any field `K` of characteristic `≠ 2`: on the `6`-dimensional non-unital
parity-dependent associative superalgebra `(Case3CounterexampleAlg K,
case3CounterexampleGrading K)`, the `(1, 0)`-cell `u_{1,0}` of `(q(A))'` is strictly larger than
`Π(A₀ · A₁)`. -/
theorem case3Counterexample_errata_field (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (Case3CounterexampleAlg K) = 6 ∧
    (¬ ∃ e : Case3CounterexampleAlg K, ∀ z, e * z = z) ∧
    ((fun z₁ z₂ : Case3CounterexampleAlg K ↦
        (case2LieSuperalgebra (case3CounterexampleGrading K)).bracket z₁ z₂) ≠
      fun z₁ z₂ ↦ ⁅z₁, z₂⁆) ∧
    LieSuperalgebra.derivedSubmodule (queerSuperGrading (case3CounterexampleGrading K)) ⊓
        queerSuperBigrading (case3CounterexampleGrading K) (1, 0) ≠
      Submodule.span K
        {queerPi (x * a) |
          (x ∈ case3CounterexampleGrading K 0) (a ∈ case3CounterexampleGrading K 1)} := by
  refine ⟨finrank_case3CounterexampleAlg K, case3CounterexampleAlg_not_hasLeftOne K,
    case3CounterexampleAlg_superbracket_ne_commutator K h2, fun heq ↦ ?_⟩
  let a₀ : Case3CounterexampleAlg K := (⟨0, 1⟩, 0)
  let x₀ : Case3CounterexampleAlg K := (⟨1, 0⟩, 0)
  have ha₀ : a₀ ∈ case3CounterexampleGrading K 1 := by
    rw [mem_case3CounterexampleGrading_one_iff]; simp [a₀]
  have hx₀ : x₀ ∈ case3CounterexampleGrading K 0 := by
    rw [mem_case3CounterexampleGrading_zero_iff]; simp [x₀]
  have hw_mem : queerPi a₀ ∈
      LieSuperalgebra.derivedSubmodule (queerSuperGrading (case3CounterexampleGrading K)) ⊓
        queerSuperBigrading (case3CounterexampleGrading K) (1, 0) := by
    have hprod : a₀ * x₀ + x₀ * a₀ = a₀ := by
      refine Prod.ext (by ext <;> simp [a₀, x₀]) ?_
      simp [a₀, x₀]
    refine ⟨?_, ?_⟩
    · rw [← hprod, ← case3_bracket_odd_piEven (case3CounterexampleGrading K) ha₀ hx₀]
      exact LieSuperalgebra.bracket_mem_derivedSubmodule _ _ _
    · rw [queerSuperBigrading_one_zero]
      exact ⟨a₀, ha₀, rfl⟩
  rw [heq] at hw_mem
  let φ : QueerAssoc (Case3CounterexampleAlg K) →ₗ[K] K :=
    { toFun := fun z ↦ z.snd.1.a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : Submodule.span K
      {queerPi (x * a) |
        (x ∈ case3CounterexampleGrading K 0) (a ∈ case3CounterexampleGrading K 1)} ≤
      LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, a, ha, rfl⟩
    rcases mem_case3CounterexampleGrading_zero_iff.mp hx with ⟨hxa, _, _⟩
    rcases mem_case3CounterexampleGrading_one_iff.mp ha with ⟨hax, _, _⟩
    change (x * a).1.a = 0
    simp [hxa, hax]
  have hzero : φ (queerPi a₀) = 0 := hker hw_mem
  exact one_ne_zero hzero

/-- Unconditional instantiation of the Case 3 non-unital counterexample over the algebraically
closed characteristic-`0` field `AlgebraicClosure ℚ`. -/
theorem case3Counterexample_errata_algClosureRat :
    LieSuperalgebra.derivedSubmodule
        (queerSuperGrading (case3CounterexampleGrading (AlgebraicClosure ℚ))) ⊓
      queerSuperBigrading (case3CounterexampleGrading (AlgebraicClosure ℚ)) (1, 0) ≠
    Submodule.span (AlgebraicClosure ℚ)
      {queerPi (x * a) |
        (x ∈ case3CounterexampleGrading (AlgebraicClosure ℚ) 0)
        (a ∈ case3CounterexampleGrading (AlgebraicClosure ℚ) 1)} :=
  (case3Counterexample_errata_field (AlgebraicClosure ℚ) two_ne_zero).2.2.2

/-- Unconditional instantiation of the Case 3 non-unital counterexample over `ℚ`. -/
theorem case3Counterexample_errata_rat :
    LieSuperalgebra.derivedSubmodule (queerSuperGrading (case3CounterexampleGrading ℚ)) ⊓
      queerSuperBigrading (case3CounterexampleGrading ℚ) (1, 0) ≠
    Submodule.span ℚ
      {queerPi (x * a) |
        (x ∈ case3CounterexampleGrading ℚ 0) (a ∈ case3CounterexampleGrading ℚ 1)} :=
  (case3Counterexample_errata_field ℚ two_ne_zero).2.2.2

end Case3Counterexample

end

end Papers.arxiv_2302_11857
