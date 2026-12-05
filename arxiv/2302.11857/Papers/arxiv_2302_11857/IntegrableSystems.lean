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

public import Papers.arxiv_2302_11857.Queerification
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Invariant Bilinear Forms, Lax Equations, and Integrals in Involution

Formalization of Section 4 ("An application of traces: integrals in involution") of Dimitry
Leites and Irina Shchepochkina,
*"Supertraces on queerified algebras"* (`arXiv:2302.11857v1`).

## Main declarations

- `Papers.arxiv_2302_11857.traceBilinearForm`,
  `Papers.arxiv_2302_11857.traceBilinearForm_mul_left`,
  `Papers.arxiv_2302_11857.traceBilinearForm_symm_of_even`,
  `Papers.arxiv_2302_11857.traceBilinearForm_bracket_left_of_even`,
  `Papers.arxiv_2302_11857.traceBilinearForm_superSymm_of_odd`,
  `Papers.arxiv_2302_11857.traceBilinearForm_bracket_left_of_odd`:
  the associative bilinear form `b(X, Y) := T (X * Y)` induced by a supertrace `T`, its symmetry
  and Koszul supersymmetry properties, and its invariance under the superbracket.
- `Papers.arxiv_2302_11857.traceBilinearEquiv`,
  `Papers.arxiv_2302_11857.coadjoint_intertwine_of_even`,
  `Papers.arxiv_2302_11857.coadjoint_intertwine_of_odd`,
  `Papers.arxiv_2302_11857.traceBilinearForm_matrixTrace_nondegenerate`,
  `Papers.arxiv_2302_11857.traceBilinearForm_queerTrace_nondegenerate`:
  non-degenerate invariant forms (NIS), intertwining between the adjoint and (parity-shifted)
  coadjoint actions `\mathfrak{g} \simeq \mathfrak{g}^*` and
  `\mathfrak{g} \simeq \Pi\mathfrak{g}^*`,
  and explicit instantiations on `Matrix n n R` and `QueerAssoc (Matrix n n R)`.
- `Papers.arxiv_2302_11857.derivation_pow_eq_lie_of_lax`,
  `Papers.arxiv_2302_11857.lax_supertrace_pow_eq_zero`,
  `Papers.arxiv_2302_11857.lax_oddSupertrace_pow_eq_zero`:
  inductive preservation of the Lax equation `\delta L = [L, P]` on powers `L ^ k` and
  conservation `T (\delta (L ^ k)) = 0` of trace integrals of motion.
- `Papers.arxiv_2302_11857.SuperTimeAlgebra`,
  `Papers.arxiv_2302_11857.superTimeDiff`,
  `Papers.arxiv_2302_11857.superTimeDiff_pow_eq_bracket_of_superLax`,
  `Papers.arxiv_2302_11857.superLax_supertrace_pow_eq_zero`:
  `(1|1)`-dimensional super-time algebra `A[\tau]/(\tau^2)` with odd superderivation
  `D_{1|1} = \partial_\tau + \tau \partial_t`, power propagation for Shander's super-Lax equation
  `D_{1|1} L = [L, H]_s`, and conservation of all supertrace integrals.
- `Papers.arxiv_2302_11857.kksPoissonBracket`,
  `Papers.arxiv_2302_11857.kksPoissonBracket_tracePow_eq_zero`,
  `Papers.arxiv_2302_11857.kksAntibracket`,
  `Papers.arxiv_2302_11857.kksAntibracket_oddSupertracePow_eq_zero`:
  Kirillov–Kostant–Souriau Poisson bracket and odd antibracket on
  `\Pi\mathfrak{g}^*`, proving pairwise and self-involution of trace and odd-supertrace Casimir
  functionals `L ↦ T (L ^ k)`.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `main.tex` (`arXiv:2302.11857v1`):
  Section 4 (`\label{intinv}`, lines 294–320), `\label{PoiB}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_11857

@[expose] public section

open Superalgebra LieSuperalgebra

/-! ### Section 4.1: Invariant symmetric and supersymmetric bilinear forms -/

section TraceBilinearForm

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The `R`-bilinear form `b(X, Y) := T (X * Y)` induced by an `R`-linear functional
`T : A →ₗ[R] R`. -/
def traceBilinearForm (T : A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R (fun X Y ↦ T (X * Y))
    (fun _ _ _ ↦ by rw [add_mul, map_add])
    (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
    (fun _ _ _ ↦ by rw [mul_add, map_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul])

/-- Definitional unfolding of `traceBilinearForm T`. -/
theorem traceBilinearForm_def (T : A →ₗ[R] R) :
    traceBilinearForm T =
      LinearMap.mk₂ R (fun X Y ↦ T (X * Y))
        (fun _ _ _ ↦ by rw [add_mul, map_add])
        (fun _ _ _ ↦ by rw [smul_mul_assoc, map_smul])
        (fun _ _ _ ↦ by rw [mul_add, map_add])
        (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul]) := rfl

/-- Pointwise evaluation `traceBilinearForm T X Y = T (X * Y)`. -/
@[simp, grind =]
theorem traceBilinearForm_apply (T : A →ₗ[R] R) (X Y : A) :
    traceBilinearForm T X Y = T (X * Y) := rfl

end TraceBilinearForm

section TraceBilinearFormAssoc

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Associativity of `traceBilinearForm T`: `b(X * Y, Z) = b(X, Y * Z)`. -/
theorem traceBilinearForm_mul_left (T : A →ₗ[R] R) (X Y Z : A) :
    traceBilinearForm T (X * Y) Z = traceBilinearForm T X (Y * Z) := by
  simp [traceBilinearForm_apply, mul_assoc]

end TraceBilinearFormAssoc

section SupertraceBilinearForm

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- For every supertrace `T` on `(A, 𝒜)` and homogeneous elements `x ∈ 𝒜 i`, `y ∈ 𝒜 j`,
`traceBilinearForm T` is Koszul-supersymmetric: `b(x, y) = (-1)^(i * j) • b(y, x)`. -/
theorem traceBilinearForm_superSymm_of_supertrace {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsSupertrace 𝒜 T)
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    traceBilinearForm T x y = koszulSign i j • traceBilinearForm T y x := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  have h0 := hT x y
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hx hy, supercommutator_def,
    Units.smul_def, map_sub, map_zsmul, sub_eq_zero] at h0
  rw [traceBilinearForm_apply, traceBilinearForm_apply, Units.smul_def]
  exact h0

/-- For every supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T` is super-invariant under the
Lie superbracket: `b([X, Y]_s, Z) = b(X, [Y, Z]_s)` for all `X, Y, Z : A`. -/
theorem traceBilinearForm_bracket_left_of_supertrace {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsSupertrace 𝒜 T) (X Y Z : A) :
    traceBilinearForm T ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) Z =
      traceBilinearForm T X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket Y Z) := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  have hhom : ∀ (i j k : ZMod 2) (a b c : A), a ∈ 𝒜 i → b ∈ 𝒜 j → c ∈ 𝒜 k →
      traceBilinearForm T ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket a b) c =
        traceBilinearForm T a ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket b c) := by
    intro i j k a b c ha hb hc
    rw [traceBilinearForm_apply, traceBilinearForm_apply,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hb hc,
      supercommutator_def, supercommutator_def,
      sub_mul, mul_sub, Units.smul_def, Units.smul_def, smul_mul_assoc, mul_smul_comm,
      map_sub, map_sub, map_zsmul, map_zsmul, mul_assoc]
    have hswap : T (b * (a * c)) = koszulSign j (i + k) • T ((a * c) * b) :=
      traceBilinearForm_superSymm_of_supertrace 𝒜 hT hb (SetLike.mul_mem_graded ha hc)
    rw [mul_assoc] at hswap
    have hsign : (koszulSign i j : ℤ) • T (b * (a * c)) =
        (koszulSign j k : ℤ) • T (a * (c * b)) := by
      rw [← Units.smul_def, ← Units.smul_def, hswap, smul_smul, koszulSign_add_right,
        koszulSign_comm j i, ← mul_assoc, koszulSign_mul_self, one_mul]
    rw [mul_assoc, hsign]
  induction X using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i a =>
    induction Y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous j b =>
      induction Z using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous k c => exact hhom i j k a b c a.2 b.2 c.2
      | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- For an even supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T x y = 0` whenever `x ∈ 𝒜 i`,
`y ∈ 𝒜 j`, and `i + j = 1` (opposite parities). -/
theorem traceBilinearForm_eq_zero_of_even_of_add_eq_one {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsEvenSupertrace 𝒜 T)
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hij : i + j = 1) :
    traceBilinearForm T x y = 0 :=
  hT.2 (x * y) (hij ▸ SetLike.mul_mem_graded hx hy)

/-- For an even supertrace `T` on a purely even graded algebra (`𝒜 1 = ⊥`), `traceBilinearForm T`
is symmetric: `b(X, Y) = b(Y, X)` for all `X, Y : A`. -/
theorem traceBilinearForm_symm_of_even {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsEvenSupertrace 𝒜 T)
    (h𝒜1 : 𝒜 1 = ⊥) (X Y : A) :
    traceBilinearForm T X Y = traceBilinearForm T Y X := by
  have hX0 : X ∈ 𝒜 0 := by
    have h1 : proj 𝒜 1 X = 0 := by rw [← Submodule.mem_bot (R := R), ← h𝒜1]; exact proj_mem 𝒜 1 X
    rw [← proj_zero_add_proj_one 𝒜 X, h1, add_zero]
    exact proj_mem 𝒜 0 X
  have hY0 : Y ∈ 𝒜 0 := by
    have h1 : proj 𝒜 1 Y = 0 := by rw [← Submodule.mem_bot (R := R), ← h𝒜1]; exact proj_mem 𝒜 1 Y
    rw [← proj_zero_add_proj_one 𝒜 Y, h1, add_zero]
    exact proj_mem 𝒜 0 Y
  rw [traceBilinearForm_superSymm_of_supertrace 𝒜 hT.1 hX0 hY0, koszulSign_zero_left, one_smul]

/-- For an even supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T` is invariant under the Lie
superbracket: `b([X, Y]_s, Z) = b(X, [Y, Z]_s)` for all `X, Y, Z : A`. -/
theorem traceBilinearForm_bracket_left_of_even {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsEvenSupertrace 𝒜 T) (X Y Z : A) :
    traceBilinearForm T ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) Z =
      traceBilinearForm T X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket Y Z) :=
  traceBilinearForm_bracket_left_of_supertrace 𝒜 hT.1 X Y Z

/-- For an odd supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T x y = 0` whenever `x ∈ 𝒜 i`,
`y ∈ 𝒜 j`, and `i + j = 0` (equal parities). -/
theorem traceBilinearForm_eq_zero_of_odd_of_add_eq_zero {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T)
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) (hij : i + j = 0) :
    traceBilinearForm T x y = 0 :=
  hT.2 (x * y) (hij ▸ SetLike.mul_mem_graded hx hy)

/-- For an odd supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T` is Koszul-supersymmetric on
homogeneous elements: `b(x, y) = (-1)^(i * j) • b(y, x)` for `x ∈ 𝒜 i`, `y ∈ 𝒜 j`. -/
theorem traceBilinearForm_superSymm_of_odd {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T)
    {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    traceBilinearForm T x y = koszulSign i j • traceBilinearForm T y x :=
  traceBilinearForm_superSymm_of_supertrace 𝒜 hT.1 hx hy

/-- Because an odd supertrace vanishes on `𝒜 0`, its induced bilinear form `traceBilinearForm T`
pairs only opposite parities `(0, 1)` and `(1, 0)` (where `koszulSign = 1`) and is therefore
symmetric `b(X, Y) = b(Y, X)` for all `X, Y : A`. -/
theorem traceBilinearForm_symm_of_odd {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T) (X Y : A) :
    traceBilinearForm T X Y = traceBilinearForm T Y X := by
  have hhom : ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j →
      traceBilinearForm T a b = traceBilinearForm T b a := by
    intro i j a b ha hb
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [traceBilinearForm_eq_zero_of_odd_of_add_eq_zero 𝒜 hT ha hb rfl,
        traceBilinearForm_eq_zero_of_odd_of_add_eq_zero 𝒜 hT hb ha rfl]
    · rw [traceBilinearForm_superSymm_of_odd 𝒜 hT ha hb, koszulSign_zero_left, one_smul]
    · rw [traceBilinearForm_superSymm_of_odd 𝒜 hT ha hb, koszulSign_zero_right, one_smul]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [traceBilinearForm_eq_zero_of_odd_of_add_eq_zero 𝒜 hT ha hb h11,
        traceBilinearForm_eq_zero_of_odd_of_add_eq_zero 𝒜 hT hb ha h11]
  rw [← proj_zero_add_proj_one 𝒜 X, ← proj_zero_add_proj_one 𝒜 Y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom 0 0 _ _ (proj_mem 𝒜 0 X) (proj_mem 𝒜 0 Y),
    hhom 0 1 _ _ (proj_mem 𝒜 0 X) (proj_mem 𝒜 1 Y),
    hhom 1 0 _ _ (proj_mem 𝒜 1 X) (proj_mem 𝒜 0 Y),
    hhom 1 1 _ _ (proj_mem 𝒜 1 X) (proj_mem 𝒜 1 Y)]
  abel

/-- For an odd supertrace `T` on `(A, 𝒜)`, `traceBilinearForm T` is super-invariant under the Lie
superbracket: `b([X, Y]_s, Z) = b(X, [Y, Z]_s)` for all `X, Y, Z : A`. -/
theorem traceBilinearForm_bracket_left_of_odd {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T) (X Y Z : A) :
    traceBilinearForm T ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) Z =
      traceBilinearForm T X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket Y Z) :=
  traceBilinearForm_bracket_left_of_supertrace 𝒜 hT.1 X Y Z

end SupertraceBilinearForm

/-! ### Non-degenerate invariant forms (NIS) and coadjoint intertwining -/

section NondegenerateBasic

variable {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Bijectivity of `X ↦ traceBilinearForm T X` together with symmetry implies non-degeneracy of
`traceBilinearForm T` (both left- and right-separating). -/
theorem nondegenerate_traceBilinearForm_of_bijective {T : A →ₗ[R] R}
    (hbij : Function.Bijective (traceBilinearForm T))
    (hsymm : ∀ X Y : A, traceBilinearForm T X Y = traceBilinearForm T Y X) :
    (traceBilinearForm T).Nondegenerate := by
  have hleft : ∀ X : A, (∀ Y : A, traceBilinearForm T X Y = 0) → X = 0 := by
    intro X hX
    have hzero : traceBilinearForm T X = traceBilinearForm T 0 := by
      ext Y
      simp [hX Y]
    exact hbij.injective hzero
  exact ⟨hleft, fun Y hY ↦ hleft Y fun X ↦ (hsymm Y X).trans (hY X)⟩

/-- The canonical `R`-linear isomorphism `A ≃ₗ[R] (A →ₗ[R] R)` induced by a non-degenerate
`traceBilinearForm T`. -/
noncomputable def traceBilinearEquiv (T : A →ₗ[R] R)
    (hbij : Function.Bijective (traceBilinearForm T)) :
    A ≃ₗ[R] (A →ₗ[R] R) :=
  LinearEquiv.ofBijective (traceBilinearForm T) hbij

/-- Pointwise evaluation of `traceBilinearEquiv T hbij X` on `Y`. -/
@[simp, grind =]
theorem traceBilinearEquiv_apply (T : A →ₗ[R] R) (hbij : Function.Bijective (traceBilinearForm T))
    (X Y : A) :
    traceBilinearEquiv T hbij X Y = T (X * Y) := rfl

/-- The classical coadjoint action `(ad^*_X ξ)(Z) := -ξ(X * Z - Z * X)` of `X : A` on
`ξ : A →ₗ[R] R`. -/
def coadjointAction (X : A) (ξ : A →ₗ[R] R) : A →ₗ[R] R where
  toFun Z := -ξ (X * Z - Z * X)
  map_add' Z₁ Z₂ := by
    have h : X * (Z₁ + Z₂) - (Z₁ + Z₂) * X = (X * Z₁ - Z₁ * X) + (X * Z₂ - Z₂ * X) := by
      rw [mul_add, add_mul]; abel
    rw [h, map_add, neg_add]
  map_smul' r Z := by
    have h : X * (r • Z) - (r • Z) * X = r • (X * Z - Z * X) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h, map_smul, RingHom.id_apply, smul_neg]

/-- Definitional unfolding of `coadjointAction X ξ Z`. -/
@[simp, grind =]
theorem coadjointAction_apply (X : A) (ξ : A →ₗ[R] R) (Z : A) :
    coadjointAction X ξ Z = -ξ (X * Z - Z * X) := rfl

end NondegenerateBasic

section NondegenerateAndCoadjoint

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- Graded super-coadjoint action `(ad^*_X ξ)(Z) := -((-1)^(i * p) • ξ([X, Z]_s))` of a homogeneous
element `X ∈ 𝒜 i` on a dual functional `ξ : A →ₗ[R] R` of parity `p : ZMod 2`. -/
def superCoadjointAction (i p : ZMod 2) (X : A) (ξ : A →ₗ[R] R) : A →ₗ[R] R where
  toFun Z := -(koszulSign i p • ξ ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Z))
  map_add' Z₁ Z₂ := by
    rw [map_add, map_add, smul_add, neg_add]
  map_smul' r Z := by
    rw [map_smul, map_smul, RingHom.id_apply, smul_comm, smul_neg]

/-- Pointwise evaluation of `superCoadjointAction 𝒜 i p X ξ Z`. -/
@[simp, grind =]
theorem superCoadjointAction_apply (i p : ZMod 2) (X : A) (ξ : A →ₗ[R] R) (Z : A) :
    superCoadjointAction 𝒜 i p X ξ Z =
      -(koszulSign i p • ξ ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Z)) := rfl

/-- The parity-`p` homogeneous piece of the parity-shifted dual `\Pi\mathfrak{g}^*` of `(A, 𝒜)`:
a functional `ξ : A →ₗ[R] R` lies in `parityShiftDualGrading 𝒜 p` when it vanishes on
`𝒜 p` (so it pairs only with `𝒜 (p + 1)` and carries dual parity `p + 1`). -/
def parityShiftDualGrading (p : ZMod 2) : Submodule R (A →ₗ[R] R) where
  carrier := {ξ | ∀ z ∈ 𝒜 p, ξ z = 0}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ z hz := by simp [h₁ z hz, h₂ z hz]
  smul_mem' r _ h z hz := by simp [h z hz]

omit [GradedAlgebra 𝒜] in
/-- Membership in `parityShiftDualGrading 𝒜 p` means vanishing on `𝒜 p`. -/
@[simp, grind =]
theorem mem_parityShiftDualGrading_iff {p : ZMod 2} {ξ : A →ₗ[R] R} :
    ξ ∈ parityShiftDualGrading 𝒜 p ↔ ∀ z ∈ 𝒜 p, ξ z = 0 := Iff.rfl

/-- For an even non-degenerate supertrace `T`, `traceBilinearEquiv T hbij` intertwines the
graded adjoint action `[X, ·]_s` and `superCoadjointAction` (parity-preserving isomorphism
`\mathfrak{g} \simeq \mathfrak{g}^*`). -/
theorem coadjoint_intertwine_of_even {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsEvenSupertrace 𝒜 T)
    (hbij : Function.Bijective (traceBilinearForm T))
    {i j : ZMod 2} {X Y : A} (hX : X ∈ 𝒜 i) (hY : Y ∈ 𝒜 j) :
    traceBilinearEquiv T hbij ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) =
      superCoadjointAction 𝒜 i j X (traceBilinearEquiv T hbij Y) := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  ext Z
  rw [traceBilinearEquiv_apply, ← traceBilinearForm_apply,
    LieSuperalgebra.bracket_skew (ℒ := 𝒜) hX hY, map_neg, Units.smul_def, map_zsmul,
    LinearMap.neg_apply, LinearMap.smul_apply, ← Units.smul_def,
    traceBilinearForm_bracket_left_of_even 𝒜 hT Y X Z,
    superCoadjointAction_apply, traceBilinearEquiv_apply, ← traceBilinearForm_apply]

/-- When `𝒜 1 = ⊥` (purely even case), an even non-degenerate supertrace `T` intertwines the
ordinary commutator adjoint action `Y ↦ X * Y - Y * X` with `coadjointAction X`. -/
theorem coadjoint_intertwine_of_even_purelyEven {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsEvenSupertrace 𝒜 T)
    (hbij : Function.Bijective (traceBilinearForm T))
    (h𝒜1 : 𝒜 1 = ⊥) (X Y : A) :
    traceBilinearEquiv T hbij (X * Y - Y * X) =
      coadjointAction X (traceBilinearEquiv T hbij Y) := by
  have hmem0 : ∀ U : A, U ∈ 𝒜 0 := by
    intro U
    have h1 : proj 𝒜 1 U = 0 := by rw [← Submodule.mem_bot (R := R), ← h𝒜1]; exact proj_mem 𝒜 1 U
    rw [← proj_zero_add_proj_one 𝒜 U, h1, add_zero]
    exact proj_mem 𝒜 0 U
  have hbr : ∀ U V : A, (LieSuperalgebra.ofGradedAlgebra 𝒜).bracket U V = U * V - V * U := by
    intro U V
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (hmem0 U) (hmem0 V),
      supercommutator_zero_left]
  ext Z
  have h := LinearMap.congr_fun (coadjoint_intertwine_of_even 𝒜 hT hbij (hmem0 X) (hmem0 Y)) Z
  simpa [hbr, koszulSign_zero_left] using h

/-- For an odd non-degenerate supertrace `T`, `traceBilinearEquiv T hbij` reverses parity
(`mathfrak{g} \simeq \Pi\mathfrak{g}^*`), mapping `𝒜 j` into `parityShiftDualGrading 𝒜 j`,
and intertwines the superbracket `[X, Y]_s` with the parity-shifted coadjoint action. -/
theorem coadjoint_intertwine_of_odd {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T)
    (hbij : Function.Bijective (traceBilinearForm T))
    {i j : ZMod 2} {X Y : A} (hX : X ∈ 𝒜 i) (hY : Y ∈ 𝒜 j) :
    traceBilinearEquiv T hbij Y ∈ parityShiftDualGrading 𝒜 j ∧
      traceBilinearEquiv T hbij ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X Y) =
        koszulSign i 1 •
          superCoadjointAction 𝒜 i (j + 1) X (traceBilinearEquiv T hbij Y) := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  refine ⟨fun Z hZ ↦ ?_, ?_⟩
  · have hjj : j + j = 0 := by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide
    exact traceBilinearForm_eq_zero_of_odd_of_add_eq_zero 𝒜 hT hY hZ hjj
  · ext Z
    rw [traceBilinearEquiv_apply, ← traceBilinearForm_apply,
      LieSuperalgebra.bracket_skew (ℒ := 𝒜) hX hY, map_neg, Units.smul_def, map_zsmul,
      LinearMap.neg_apply, LinearMap.smul_apply, ← Units.smul_def,
      traceBilinearForm_bracket_left_of_odd 𝒜 hT Y X Z,
      LinearMap.smul_apply, superCoadjointAction_apply, traceBilinearEquiv_apply,
      ← traceBilinearForm_apply, smul_neg, smul_smul, koszulSign_add_right, ← mul_assoc,
      mul_right_comm (koszulSign i 1), koszulSign_mul_self, one_mul]

end NondegenerateAndCoadjoint

/-! ### Instantiations on `Mat(n)` and `Q(n)` -/

section MatrixAndQueerInstances

variable (n R : Type*) [Fintype n] [CommRing R]

private lemma trace_mul_single [DecidableEq n] (X : Matrix n n R) (i j : n) :
    Matrix.trace (X * Matrix.single j i (1 : R)) = X i j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]

private lemma matrix_eq_sum_single [DecidableEq n] (Y : Matrix n n R) :
    Y = ∑ i : n, ∑ j : n, Y j i • Matrix.single j i (1 : R) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq']

/-- The matrix trace `Matrix.traceLinearMap n R R` is an even supertrace on `Matrix n n R`
equipped with `purelyEvenGrading R (Matrix n n R)`. -/
theorem matrixTrace_isEvenSupertrace [DecidableEq n] :
    let _ := LieSuperalgebra.ofGradedAlgebra (purelyEvenGrading R (Matrix n n R))
    IsEvenSupertrace (purelyEvenGrading R (Matrix n n R)) (Matrix.traceLinearMap n R R) := by
  let _ := LieSuperalgebra.ofGradedAlgebra (purelyEvenGrading R (Matrix n n R))
  refine ⟨fun X Y ↦ ?_, fun X hX ↦ ?_⟩
  · rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _
        (mem_purelyEvenGrading_zero R _ X) (mem_purelyEvenGrading_zero R _ Y),
      supercommutator_zero_left]
    simp only [Matrix.traceLinearMap_apply, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  · rw [mem_purelyEvenGrading_one_iff] at hX
    simp [hX]

/-- On `Matrix n n R`, `X ↦ traceBilinearForm (Matrix.traceLinearMap n R R) X` is bijective,
with explicit inverse `φ ↦ Matrix.of fun i j ↦ φ (Matrix.single j i 1)`. -/
theorem traceBilinearForm_matrixTrace_bijective :
    Function.Bijective (traceBilinearForm (Matrix.traceLinearMap n R R)) := by
  classical
  refine ⟨fun X Y hXY ↦ ?_, fun φ ↦ ?_⟩
  · ext i j
    have h := LinearMap.congr_fun hXY (Matrix.single j i 1)
    simpa [traceBilinearForm_apply, trace_mul_single] using h
  · refine ⟨Matrix.of fun i j ↦ φ (Matrix.single j i 1), LinearMap.ext fun Y ↦ ?_⟩
    conv_rhs => rw [matrix_eq_sum_single n R Y]
    simp only [map_sum, map_smul, smul_eq_mul, traceBilinearForm_apply,
      Matrix.traceLinearMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Matrix.of_apply]
    exact mul_comm _ _

/-- The trace bilinear form `b(X, Y) = tr(X * Y)` on `Matrix n n R` is non-degenerate. -/
theorem traceBilinearForm_matrixTrace_nondegenerate :
    (traceBilinearForm (Matrix.traceLinearMap n R R)).Nondegenerate :=
  nondegenerate_traceBilinearForm_of_bijective (traceBilinearForm_matrixTrace_bijective n R)
    fun X Y ↦ by
      rw [traceBilinearForm_apply, traceBilinearForm_apply, Matrix.traceLinearMap_apply,
        Matrix.traceLinearMap_apply, Matrix.trace_mul_comm]

/-- Canonical `R`-linear isomorphism `Matrix n n R ≃ₗ[R] (Matrix n n R →ₗ[R] R)` induced by
`Matrix.trace`. -/
noncomputable def matrixTraceBilinearEquiv : Matrix n n R ≃ₗ[R] (Matrix n n R →ₗ[R] R) :=
  traceBilinearEquiv (Matrix.traceLinearMap n R R) (traceBilinearForm_matrixTrace_bijective n R)

/-- `matrixTraceBilinearEquiv` intertwines the matrix commutator action and `coadjointAction`. -/
theorem matrixTraceBilinearEquiv_coadjoint (X Y : Matrix n n R) :
    matrixTraceBilinearEquiv n R (X * Y - Y * X) =
      coadjointAction X (matrixTraceBilinearEquiv n R Y) := by
  classical
  exact coadjoint_intertwine_of_even_purelyEven (purelyEvenGrading R (Matrix n n R))
    (matrixTrace_isEvenSupertrace n R) (traceBilinearForm_matrixTrace_bijective n R)
    (purelyEvenGrading_one R _) X Y

/-- The odd queer trace `qtr ⟨X, Y⟩ := tr(Y)` on `Q(n) = QueerAssoc (Matrix n n R)`. -/
def queerTraceLinearMap : QueerAssoc (Matrix n n R) →ₗ[R] R where
  toFun z := Matrix.trace z.snd
  map_add' _ _ := by simp [Matrix.trace_add]
  map_smul' _ _ := by simp [Matrix.trace_smul]

/-- Pointwise evaluation `queerTraceLinearMap n R z = Matrix.trace z.snd`. -/
@[simp, grind =]
theorem queerTraceLinearMap_apply (z : QueerAssoc (Matrix n n R)) :
    queerTraceLinearMap n R z = Matrix.trace z.snd := rfl

/-- `queerTraceLinearMap n R` is an odd supertrace on
`q(n) = queerLieSuperalgebra R (Matrix n n R)`. -/
theorem queerTrace_isOddSupertrace :
    let _ := queerLieSuperalgebra R (Matrix n n R)
    IsOddSupertrace (queerGrading R (Matrix n n R)) (queerTraceLinearMap n R) := by
  let _ := queerLieSuperalgebra R (Matrix n n R)
  refine ⟨fun z₁ z₂ ↦ ?_, fun z hz ↦ ?_⟩
  · change Matrix.trace ((queerLieSuperalgebra R (Matrix n n R)).bracket z₁ z₂).snd = 0
    rw [bracket_queerAssoc]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm z₁.fst z₂.snd,
      Matrix.trace_mul_comm z₁.snd z₂.fst, sub_self, add_zero]
  · rw [mem_queerGrading_zero_iff] at hz
    simp [hz]

/-- Pointwise evaluation of the odd invariant bilinear form `b(z₁, z₂) = qtr(z₁ * z₂)` on `Q(n)`. -/
@[grind =]
theorem traceBilinearForm_queerTrace_apply (z₁ z₂ : QueerAssoc (Matrix n n R)) :
    traceBilinearForm (queerTraceLinearMap n R) z₁ z₂ =
      Matrix.trace (z₁.fst * z₂.snd) + Matrix.trace (z₁.snd * z₂.fst) := by
  simp [traceBilinearForm_apply, Matrix.trace_add]

/-- On `Q(n) = QueerAssoc (Matrix n n R)`, `z ↦ traceBilinearForm (queerTraceLinearMap n R) z`
is bijective, with explicit parity-reversing inverse
`φ ↦ ⟨Matrix.of fun i j ↦ φ (queerPi (Matrix.single j i 1)),
      Matrix.of fun i j ↦ φ (queerInl (Matrix.single j i 1))⟩`. -/
theorem traceBilinearForm_queerTrace_bijective :
    Function.Bijective (traceBilinearForm (queerTraceLinearMap n R)) := by
  classical
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun φ ↦ ?_⟩
  · ext i j
    · have h := LinearMap.congr_fun hz (queerPi (Matrix.single j i 1))
      simpa [traceBilinearForm_queerTrace_apply, trace_mul_single] using h
    · have h := LinearMap.congr_fun hz (queerInl (Matrix.single j i 1))
      simpa [traceBilinearForm_queerTrace_apply, trace_mul_single] using h
  · refine ⟨⟨Matrix.of fun i j ↦ φ (queerPi (Matrix.single j i 1)),
        Matrix.of fun i j ↦ φ (queerInl (Matrix.single j i 1))⟩, LinearMap.ext fun w ↦ ?_⟩
    have hw : w = queerInlLinearMap R _ w.fst + queerPiLinearMap R _ w.snd :=
      eq_queerInl_add_queerPi w
    rw [traceBilinearForm_queerTrace_apply]
    conv_rhs => rw [hw, map_add, matrix_eq_sum_single n R w.fst, matrix_eq_sum_single n R w.snd]
    simp only [map_sum, map_smul, smul_eq_mul, queerInlLinearMap_apply, queerPiLinearMap_apply]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Matrix.of_apply]
      exact mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Matrix.of_apply]
      exact mul_comm _ _

/-- The odd queer-trace bilinear form `b(z₁, z₂) = qtr(z₁ * z₂)` on `Q(n)` is non-degenerate. -/
theorem traceBilinearForm_queerTrace_nondegenerate :
    (traceBilinearForm (queerTraceLinearMap n R)).Nondegenerate := by
  classical
  exact nondegenerate_traceBilinearForm_of_bijective (traceBilinearForm_queerTrace_bijective n R)
    (traceBilinearForm_symm_of_odd (queerGrading R (Matrix n n R))
      (queerTrace_isOddSupertrace n R))

/-- Canonical `R`-linear isomorphism `Q(n) ≃ₗ[R] (Q(n) →ₗ[R] R)` induced by
`queerTraceLinearMap`. -/
noncomputable def queerTraceBilinearEquiv :
    QueerAssoc (Matrix n n R) ≃ₗ[R] (QueerAssoc (Matrix n n R) →ₗ[R] R) :=
  traceBilinearEquiv (queerTraceLinearMap n R) (traceBilinearForm_queerTrace_bijective n R)

/-- `queerTraceBilinearEquiv` realizes the parity-shifted identification `\mathfrak{q}(n) \simeq
\Pi\mathfrak{q}(n)^*` and intertwines the superbracket with the parity-shifted coadjoint action. -/
theorem queerTraceBilinearEquiv_coadjoint [DecidableEq n] {i j : ZMod 2}
    {X Y : QueerAssoc (Matrix n n R)}
    (hX : X ∈ queerGrading R (Matrix n n R) i) (hY : Y ∈ queerGrading R (Matrix n n R) j) :
    queerTraceBilinearEquiv n R Y ∈ parityShiftDualGrading (queerGrading R (Matrix n n R)) j ∧
      queerTraceBilinearEquiv n R
          ((LieSuperalgebra.ofGradedAlgebra (queerGrading R (Matrix n n R))).bracket X Y) =
        koszulSign i 1 •
          superCoadjointAction (queerGrading R (Matrix n n R)) i (j + 1) X
            (queerTraceBilinearEquiv n R Y) :=
  coadjoint_intertwine_of_odd (queerGrading R (Matrix n n R))
    (queerTrace_isOddSupertrace n R) (traceBilinearForm_queerTrace_bijective n R) hX hY

end MatrixAndQueerInstances

/-! ### Section 4.2: Lax equation and conservation of `T(L^k)` -/

section LaxEquation

attribute [local instance] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If an `R`-derivation `δ` of an associative `R`-algebra `A` satisfies the Lax equation
`δ L = ⁅L, P⁆` (`L * P - P * L`), then by induction on `k : ℕ`, `δ (L ^ k) = ⁅L ^ k, P⁆`. -/
theorem derivation_pow_eq_lie_of_lax (δ : TauCeti.derivationLieAlgebra R A) (L P : A)
    (hlax : (δ : Module.End R A) L = ⁅L, P⁆) (k : ℕ) :
    (δ : Module.End R A) (L ^ k) = ⁅L ^ k, P⁆ := by
  induction k with
  | zero =>
    simp [Ring.lie_def]
  | succ k ih =>
    rw [pow_succ, TauCeti.derivationLieAlgebra.leibniz, ih, hlax]
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel

/-- Conservation of `T (L ^ k)` along a Lax flow `δ L = ⁅L, P⁆` with an even Lax partner
`P ∈ 𝒜 0`: for every supertrace `T` on `(A, 𝒜)` (both even and odd) and every `k : ℕ`,
`T (δ (L ^ k)) = 0`. -/
theorem lax_supertrace_pow_eq_zero (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    {T : A →ₗ[R] R} (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsSupertrace 𝒜 T)
    (δ : TauCeti.derivationLieAlgebra R A) {L P : A} (hP : P ∈ 𝒜 0)
    (hlax : (δ : Module.End R A) L = ⁅L, P⁆) (k : ℕ) :
    T ((δ : Module.End R A) (L ^ k)) = 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  rw [derivation_pow_eq_lie_of_lax δ L P hlax k, Ring.lie_def]
  have hbr : ∀ X : A, (LieSuperalgebra.ofGradedAlgebra 𝒜).bracket X P = X * P - P * X := by
    intro X
    have hX := (proj_zero_add_proj_one 𝒜 X).symm
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    rw [map_add, LinearMap.add_apply,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (proj_mem 𝒜 0 X) hP,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (proj_mem 𝒜 1 X) hP,
      supercommutator_zero_right, supercommutator_zero_right]
    simp only [add_mul, mul_add]
    abel
  rw [← hbr (L ^ k)]
  exact hT (L ^ k) P

/-- For an odd supertrace `T` on `(A, 𝒜)` (such as `queerTrace`), conservation `T (δ (L ^ k)) = 0`
along `δ L = ⁅L, P⁆` holds for all `L, P : A` without restricting the parity of `P`. -/
theorem lax_oddSupertrace_pow_eq_zero (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]
    {T : A →ₗ[R] R} (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsOddSupertrace 𝒜 T)
    (δ : TauCeti.derivationLieAlgebra R A) (L P : A)
    (hlax : (δ : Module.End R A) L = ⁅L, P⁆) (k : ℕ) :
    T ((δ : Module.End R A) (L ^ k)) = 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  rw [derivation_pow_eq_lie_of_lax δ L P hlax k, Ring.lie_def]
  have hcomm : ∀ X Y : A, T (X * Y - Y * X) = 0 := by
    intro X Y
    have hhom : ∀ (i j : ZMod 2) (a b : A), a ∈ 𝒜 i → b ∈ 𝒜 j → T (a * b - b * a) = 0 := by
      intro i j a b ha hb
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · have h0 := hT.1 a b
        rwa [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
          supercommutator_zero_left] at h0
      · have h0 := hT.1 a b
        rwa [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
          supercommutator_zero_left] at h0
      · have h0 := hT.1 a b
        rwa [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 ha hb,
          supercommutator_zero_right] at h0
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        exact hT.2 (a * b - b * a)
          (sub_mem (h11 ▸ SetLike.mul_mem_graded ha hb) (h11 ▸ SetLike.mul_mem_graded hb ha))
    have hsplit : X * Y - Y * X =
        (proj 𝒜 0 X * proj 𝒜 0 Y - proj 𝒜 0 Y * proj 𝒜 0 X) +
        (proj 𝒜 0 X * proj 𝒜 1 Y - proj 𝒜 1 Y * proj 𝒜 0 X) +
        (proj 𝒜 1 X * proj 𝒜 0 Y - proj 𝒜 0 Y * proj 𝒜 1 X) +
        (proj 𝒜 1 X * proj 𝒜 1 Y - proj 𝒜 1 Y * proj 𝒜 1 X) := by
      conv_lhs => rw [← proj_zero_add_proj_one 𝒜 X, ← proj_zero_add_proj_one 𝒜 Y]
      simp only [add_mul, mul_add]
      abel
    rw [hsplit, map_add, map_add, map_add,
      hhom 0 0 _ _ (proj_mem 𝒜 0 X) (proj_mem 𝒜 0 Y),
      hhom 0 1 _ _ (proj_mem 𝒜 0 X) (proj_mem 𝒜 1 Y),
      hhom 1 0 _ _ (proj_mem 𝒜 1 X) (proj_mem 𝒜 0 Y),
      hhom 1 1 _ _ (proj_mem 𝒜 1 X) (proj_mem 𝒜 1 Y)]
    simp
  exact hcomm (L ^ k) P

end LaxEquation

/-! ### Section 4.3: `(1|1)`-dimensional super-time Lax equation -/

section SuperTimeLax

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The `(1|1)`-dimensional super-time algebra `A[\tau]/(\tau^2)` over an associative
`R`-superalgebra `(A, 𝒜)`, whose elements `⟨L₀, L₁⟩` represent `L₀ + \tau L₁` with odd `\tau`
(`\tau^2 = 0`, `a \tau = \tau \sigma(a)`). -/
@[ext]
structure SuperTimeAlgebra (𝒜 : ZMod 2 → Submodule R A) where
  /-- The body component `L₀ ∈ A` of `L₀ + \tau L₁`. -/
  fst : A
  /-- The odd `\tau`-coefficient `L₁ ∈ A` of `L₀ + \tau L₁`. -/
  snd : A

section SuperTimeInstances

variable {𝒜 : ZMod 2 → Submodule R A}

/-- Canonical body embedding `a ↦ ⟨a, 0⟩` into `SuperTimeAlgebra 𝒜`. -/
def superTimeInl (a : A) : SuperTimeAlgebra 𝒜 := ⟨a, 0⟩

/-- Canonical odd `\tau`-embedding `a ↦ ⟨0, a⟩` (`\tau a`) into `SuperTimeAlgebra 𝒜`. -/
def superTimeTau (a : A) : SuperTimeAlgebra 𝒜 := ⟨0, a⟩

@[simp, grind =] theorem superTimeInl_fst (a : A) : (superTimeInl (𝒜 := 𝒜) a).fst = a := rfl
@[simp, grind =] theorem superTimeInl_snd (a : A) : (superTimeInl (𝒜 := 𝒜) a).snd = 0 := rfl
@[simp, grind =] theorem superTimeTau_fst (a : A) : (superTimeTau (𝒜 := 𝒜) a).fst = 0 := rfl
@[simp, grind =] theorem superTimeTau_snd (a : A) : (superTimeTau (𝒜 := 𝒜) a).snd = a := rfl

instance : Zero (SuperTimeAlgebra 𝒜) where zero := ⟨0, 0⟩
instance : One (SuperTimeAlgebra 𝒜) where one := ⟨1, 0⟩
instance : Add (SuperTimeAlgebra 𝒜) where add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
instance : Neg (SuperTimeAlgebra 𝒜) where neg x := ⟨-x.fst, -x.snd⟩
instance : Sub (SuperTimeAlgebra 𝒜) where sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
instance : SMul R (SuperTimeAlgebra 𝒜) where smul r x := ⟨r • x.fst, r • x.snd⟩

@[simp] theorem superTime_zero_fst : (0 : SuperTimeAlgebra 𝒜).fst = 0 := rfl
@[simp] theorem superTime_zero_snd : (0 : SuperTimeAlgebra 𝒜).snd = 0 := rfl
@[simp] theorem superTime_one_fst : (1 : SuperTimeAlgebra 𝒜).fst = 1 := rfl
@[simp] theorem superTime_one_snd : (1 : SuperTimeAlgebra 𝒜).snd = 0 := rfl
@[simp] theorem superTime_add_fst (x y : SuperTimeAlgebra 𝒜) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem superTime_add_snd (x y : SuperTimeAlgebra 𝒜) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem superTime_neg_fst (x : SuperTimeAlgebra 𝒜) : (-x).fst = -x.fst := rfl
@[simp] theorem superTime_neg_snd (x : SuperTimeAlgebra 𝒜) : (-x).snd = -x.snd := rfl
@[simp] theorem superTime_sub_fst (x y : SuperTimeAlgebra 𝒜) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem superTime_sub_snd (x y : SuperTimeAlgebra 𝒜) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem superTime_smul_fst (r : R) (x : SuperTimeAlgebra 𝒜) :
    (r • x).fst = r • x.fst := rfl
@[simp] theorem superTime_smul_snd (r : R) (x : SuperTimeAlgebra 𝒜) :
    (r • x).snd = r • x.snd := rfl

instance : AddCommGroup (SuperTimeAlgebra 𝒜) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

instance : Module R (SuperTimeAlgebra 𝒜) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- Canonical `ZMod 2`-supergrading on `SuperTimeAlgebra 𝒜`: `L₀ + \tau L₁` is even when
`L₀ ∈ 𝒜 0` and `L₁ ∈ 𝒜 1`, and odd when `L₀ ∈ 𝒜 1` and `L₁ ∈ 𝒜 0`. -/
def superTimeGrading (𝒜 : ZMod 2 → Submodule R A) (i : ZMod 2) :
    Submodule R (SuperTimeAlgebra 𝒜) where
  carrier := {z | z.fst ∈ 𝒜 i ∧ z.snd ∈ 𝒜 (i + 1)}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' h₁ h₂ := ⟨add_mem h₁.1 h₂.1, add_mem h₁.2 h₂.2⟩
  smul_mem' r _ h := ⟨Submodule.smul_mem _ r h.1, Submodule.smul_mem _ r h.2⟩

/-- Membership characterization for `superTimeGrading 𝒜 i`. -/
@[simp, grind =]
theorem mem_superTimeGrading_iff {i : ZMod 2} {z : SuperTimeAlgebra 𝒜} :
    z ∈ superTimeGrading 𝒜 i ↔ z.fst ∈ 𝒜 i ∧ z.snd ∈ 𝒜 (i + 1) := Iff.rfl

variable [GradedAlgebra 𝒜]

instance : Mul (SuperTimeAlgebra 𝒜) where
  mul x y := ⟨x.fst * y.fst, parityInvolution 𝒜 x.fst * y.snd + x.snd * y.fst⟩

@[simp] theorem superTime_mul_fst (x y : SuperTimeAlgebra 𝒜) :
    (x * y).fst = x.fst * y.fst := rfl

@[simp] theorem superTime_mul_snd (x y : SuperTimeAlgebra 𝒜) :
    (x * y).snd = parityInvolution 𝒜 x.fst * y.snd + x.snd * y.fst := rfl

instance : Ring (SuperTimeAlgebra 𝒜) where
  mul_assoc a b c := by
    ext <;> dsimp only [superTime_mul_fst, superTime_mul_snd]
    · exact mul_assoc _ _ _
    · rw [parityInvolution_mul 𝒜, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]
      abel
  one_mul a := by
    ext <;> dsimp only [superTime_mul_fst, superTime_mul_snd, superTime_one_fst, superTime_one_snd]
    · exact one_mul _
    · rw [parityInvolution_of_mem_zero 𝒜 SetLike.GradedOne.one_mem, one_mul, zero_mul, add_zero]
  mul_one a := by
    ext <;> dsimp only [superTime_mul_fst, superTime_mul_snd, superTime_one_fst, superTime_one_snd]
    · exact mul_one _
    · rw [mul_zero, zero_add, mul_one]
  left_distrib a b c := by
    ext <;> dsimp only [superTime_mul_fst, superTime_mul_snd, superTime_add_fst, superTime_add_snd]
    · exact mul_add _ _ _
    · simp only [mul_add]; abel
  right_distrib a b c := by
    ext <;> dsimp only [superTime_mul_fst, superTime_mul_snd, superTime_add_fst, superTime_add_snd]
    · exact add_mul _ _ _
    · simp only [map_add, add_mul]; abel
  zero_mul a := by
    ext <;> simp
  mul_zero a := by
    ext <;> simp

instance : Algebra R (SuperTimeAlgebra 𝒜) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp }
  commutes' r x := by
    have hr0 : algebraMap R A r ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    ext <;> simp [Algebra.commutes, parityInvolution_of_mem_zero 𝒜 hr0]
  smul_def' r x := by
    have hr0 : algebraMap R A r ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    ext <;> simp [Algebra.smul_def, parityInvolution_of_mem_zero 𝒜 hr0]

instance instDecompositionSuperTimeGrading :
    DirectSum.Decomposition (superTimeGrading 𝒜) :=
  let decomposeHom :
      SuperTimeAlgebra 𝒜 →+ DirectSum (ZMod 2) fun i ↦ ↥(superTimeGrading 𝒜 i) :=
    { toFun := fun z ↦
        DirectSum.of (fun i ↦ ↥(superTimeGrading 𝒜 i)) 0
          ⟨⟨proj 𝒜 0 z.fst, proj 𝒜 1 z.snd⟩,
            ⟨proj_mem 𝒜 0 z.fst, by rw [zero_add]; exact proj_mem 𝒜 1 z.snd⟩⟩ +
        DirectSum.of (fun i ↦ ↥(superTimeGrading 𝒜 i)) 1
          ⟨⟨proj 𝒜 1 z.fst, proj 𝒜 0 z.snd⟩,
            ⟨proj_mem 𝒜 1 z.fst, by
              rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 z.snd⟩⟩
      map_zero' := by
        have h0 : (⟨⟨proj 𝒜 0 (0 : SuperTimeAlgebra 𝒜).fst,
            proj 𝒜 1 (0 : SuperTimeAlgebra 𝒜).snd⟩,
            ⟨proj_mem 𝒜 0 _, by rw [zero_add]; exact proj_mem 𝒜 1 _⟩⟩ :
            ↥(superTimeGrading 𝒜 0)) = 0 := Subtype.ext (by ext <;> simp)
        have h1 : (⟨⟨proj 𝒜 1 (0 : SuperTimeAlgebra 𝒜).fst,
            proj 𝒜 0 (0 : SuperTimeAlgebra 𝒜).snd⟩,
            ⟨proj_mem 𝒜 1 _, by
              rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 _⟩⟩ :
            ↥(superTimeGrading 𝒜 1)) = 0 := Subtype.ext (by ext <;> simp)
        rw [h0, h1, map_zero, map_zero, add_zero]
      map_add' := fun z₁ z₂ ↦ by
        have h0 : (⟨⟨proj 𝒜 0 (z₁ + z₂).fst, proj 𝒜 1 (z₁ + z₂).snd⟩,
            ⟨proj_mem 𝒜 0 _, by rw [zero_add]; exact proj_mem 𝒜 1 _⟩⟩ :
            ↥(superTimeGrading 𝒜 0)) =
            ⟨⟨proj 𝒜 0 z₁.fst, proj 𝒜 1 z₁.snd⟩,
              ⟨proj_mem 𝒜 0 z₁.fst, by rw [zero_add]; exact proj_mem 𝒜 1 z₁.snd⟩⟩ +
            ⟨⟨proj 𝒜 0 z₂.fst, proj 𝒜 1 z₂.snd⟩,
              ⟨proj_mem 𝒜 0 z₂.fst, by rw [zero_add]; exact proj_mem 𝒜 1 z₂.snd⟩⟩ :=
          Subtype.ext (by ext <;> simp)
        have h1 : (⟨⟨proj 𝒜 1 (z₁ + z₂).fst, proj 𝒜 0 (z₁ + z₂).snd⟩,
            ⟨proj_mem 𝒜 1 _, by
              rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 _⟩⟩ :
            ↥(superTimeGrading 𝒜 1)) =
            ⟨⟨proj 𝒜 1 z₁.fst, proj 𝒜 0 z₁.snd⟩,
              ⟨proj_mem 𝒜 1 z₁.fst,
                by rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 z₁.snd⟩⟩ +
            ⟨⟨proj 𝒜 1 z₂.fst, proj 𝒜 0 z₂.snd⟩,
              ⟨proj_mem 𝒜 1 z₂.fst,
                by rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 z₂.snd⟩⟩ :=
          Subtype.ext (by ext <;> simp)
        rw [h0, h1, map_add, map_add]
        abel }
  { decompose' := decomposeHom
    left_inv := fun z ↦ by
      change DirectSum.coeAddMonoidHom (superTimeGrading 𝒜) (decomposeHom z) = z
      dsimp only [decomposeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      simp only [map_add, DirectSum.coeAddMonoidHom_of]
      ext
      · exact proj_zero_add_proj_one 𝒜 z.fst
      · rw [add_comm]
        exact proj_zero_add_proj_one 𝒜 z.snd
    right_inv := fun d ↦ by
      change decomposeHom (DirectSum.coeAddMonoidHom (superTimeGrading 𝒜) d) = d
      induction d using DirectSum.induction_on with
      | zero => simp
      | @of i y =>
        simp only [DirectSum.coeAddMonoidHom_of]
        dsimp only [decomposeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rcases y.2 with ⟨hfst, hsnd⟩
          rw [zero_add] at hsnd
          have h0 : (⟨⟨proj 𝒜 0 (y : SuperTimeAlgebra 𝒜).fst,
              proj 𝒜 1 (y : SuperTimeAlgebra 𝒜).snd⟩,
              ⟨proj_mem 𝒜 0 _, by rw [zero_add]; exact proj_mem 𝒜 1 _⟩⟩ :
              ↥(superTimeGrading 𝒜 0)) = y := Subtype.ext <|
            SuperTimeAlgebra.ext (proj_of_mem_same 𝒜 hfst) (proj_of_mem_same 𝒜 hsnd)
          have h1 : (⟨⟨proj 𝒜 1 (y : SuperTimeAlgebra 𝒜).fst,
              proj 𝒜 0 (y : SuperTimeAlgebra 𝒜).snd⟩,
              ⟨proj_mem 𝒜 1 _, by
                rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 _⟩⟩ :
              ↥(superTimeGrading 𝒜 1)) = 0 := Subtype.ext <|
            SuperTimeAlgebra.ext
              (proj_of_mem_ne (j := 1) 𝒜 hfst (by decide))
              (proj_of_mem_ne (j := 0) 𝒜 hsnd (by decide))
          rw [h0, h1, map_zero, add_zero]
        · rcases y.2 with ⟨hfst, hsnd⟩
          rw [show (1 : ZMod 2) + 1 = 0 by decide] at hsnd
          have h0 : (⟨⟨proj 𝒜 0 (y : SuperTimeAlgebra 𝒜).fst,
              proj 𝒜 1 (y : SuperTimeAlgebra 𝒜).snd⟩,
              ⟨proj_mem 𝒜 0 _, by rw [zero_add]; exact proj_mem 𝒜 1 _⟩⟩ :
              ↥(superTimeGrading 𝒜 0)) = 0 := Subtype.ext <|
            SuperTimeAlgebra.ext
              (proj_of_mem_ne (j := 0) 𝒜 hfst (by decide))
              (proj_of_mem_ne (j := 1) 𝒜 hsnd (by decide))
          have h1 : (⟨⟨proj 𝒜 1 (y : SuperTimeAlgebra 𝒜).fst,
              proj 𝒜 0 (y : SuperTimeAlgebra 𝒜).snd⟩,
              ⟨proj_mem 𝒜 1 _, by
                rw [show (1 : ZMod 2) + 1 = 0 by decide]; exact proj_mem 𝒜 0 _⟩⟩ :
              ↥(superTimeGrading 𝒜 1)) = y := Subtype.ext <|
            SuperTimeAlgebra.ext (proj_of_mem_same 𝒜 hfst) (proj_of_mem_same 𝒜 hsnd)
          rw [h0, h1, map_zero, zero_add]
      | add d₁ d₂ ih₁ ih₂ =>
        simp only [map_add, ih₁, ih₂] }

instance instGradedAlgebraSuperTimeGrading : GradedAlgebra (superTimeGrading 𝒜) where
  one_mem := ⟨SetLike.GradedOne.one_mem, Submodule.zero_mem _⟩
  mul_mem {i j x y} hx hy := by
    refine ⟨SetLike.mul_mem_graded hx.1 hy.1, add_mem ?_ ?_⟩
    · have hp : parityInvolution 𝒜 x.fst ∈ 𝒜 i := parityTwist_mem 𝒜 1 hx.1
      simpa [add_assoc] using SetLike.mul_mem_graded hp hy.2
    · simpa [add_assoc, add_comm j 1, add_left_comm] using SetLike.mul_mem_graded hx.2 hy.1

end SuperTimeInstances

section SuperTimeDerivationAndLax

variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The `(1|1)`-dimensional odd superderivation `D_{1|1}(L₀, L₁) := (L₁, \delta_t L₀)` representing
`\partial_\tau + \tau \partial_t` on `SuperTimeAlgebra 𝒜`. -/
def superTimeDiff (δ_t : TauCeti.derivationLieAlgebra R A) :
    SuperTimeAlgebra 𝒜 →ₗ[R] SuperTimeAlgebra 𝒜 where
  toFun z := ⟨z.snd, (δ_t : Module.End R A) z.fst⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Pointwise evaluation `superTimeDiff 𝒜 δ_t z = ⟨z.snd, δ_t z.fst⟩`. -/
@[simp, grind =]
theorem superTimeDiff_apply (δ_t : TauCeti.derivationLieAlgebra R A) (z : SuperTimeAlgebra 𝒜) :
    superTimeDiff 𝒜 δ_t z = ⟨z.snd, (δ_t : Module.End R A) z.fst⟩ := rfl

/-- Squaring `D_{1|1} = \partial_\tau + \tau \partial_t` recovers `\partial_t` componentwise:
`D_{1|1}(D_{1|1}(L₀, L₁)) = (\delta_t L₀, \delta_t L₁)`. -/
theorem superTimeDiff_sq (δ_t : TauCeti.derivationLieAlgebra R A) (z : SuperTimeAlgebra 𝒜) :
    superTimeDiff 𝒜 δ_t (superTimeDiff 𝒜 δ_t z) =
      ⟨(δ_t : Module.End R A) z.fst, (δ_t : Module.End R A) z.snd⟩ := rfl

/-- When `\delta_t` is an even derivation of `(A, 𝒜)`, `superTimeDiff 𝒜 δ_t` is an odd
superderivation (`IsSuperderivation (superTimeGrading 𝒜) 1`) on `SuperTimeAlgebra 𝒜`. -/
theorem isSuperderivation_superTimeDiff (δ_t : TauCeti.derivationLieAlgebra R A)
    (hδ : ∀ (i : ZMod 2), ∀ a ∈ 𝒜 i, (δ_t : Module.End R A) a ∈ 𝒜 i) :
    IsSuperderivation (superTimeGrading 𝒜) 1 (superTimeDiff 𝒜 δ_t) := by
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i z hz ↦ ?_, fun i x hx y ↦ ?_⟩
  · refine ⟨hz.2, ?_⟩
    rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    exact hδ i z.fst hz.1
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · have hx0 : x.fst ∈ 𝒜 0 := hx.1
      have hx1 : x.snd ∈ 𝒜 1 := by simpa using hx.2
      ext
      · simp [koszulSign_zero_right, parityInvolution_of_mem_zero 𝒜 hx0, add_comm]
      · simp only [superTimeDiff_apply, superTime_mul_snd, superTime_mul_fst, superTime_add_snd,
          koszulSign_zero_right, one_smul, parityInvolution_of_mem_zero 𝒜 hx0,
          parityInvolution_of_mem_one 𝒜 hx1, TauCeti.derivationLieAlgebra.leibniz, neg_mul]
        abel
    · have hx1 : x.fst ∈ 𝒜 1 := hx.1
      have hx0 : x.snd ∈ 𝒜 0 := by
        have h := hx.2
        rwa [show (1 : ZMod 2) + 1 = 0 by decide] at h
      ext
      · simp [koszulSign_one_one, parityInvolution_of_mem_one 𝒜 hx1, add_comm]
      · simp only [superTimeDiff_apply, superTime_mul_snd, superTime_mul_fst, superTime_add_snd,
          koszulSign_one_one, Units.neg_smul, one_smul, superTime_neg_snd,
          parityInvolution_of_mem_one 𝒜 hx1, parityInvolution_of_mem_zero 𝒜 hx0,
          TauCeti.derivationLieAlgebra.leibniz, neg_mul, neg_add_rev, neg_neg]
        abel

/-- Power propagation for Shander's `(1|1)`-dimensional super-Lax equation:
if `L ∈ superTimeGrading 𝒜 0` and `H : SuperTimeAlgebra 𝒜` satisfy `D_{1|1} L = [L, H]_s`,
then `D_{1|1} (L ^ k) = [L ^ k, H]_s` for every `k : ℕ`. -/
theorem superTimeDiff_pow_eq_bracket_of_superLax (δ_t : TauCeti.derivationLieAlgebra R A)
    (hδ : ∀ (i : ZMod 2), ∀ a ∈ 𝒜 i, (δ_t : Module.End R A) a ∈ 𝒜 i)
    {L : SuperTimeAlgebra 𝒜} (hL : L ∈ superTimeGrading 𝒜 0) (H : SuperTimeAlgebra 𝒜)
    (hlax : superTimeDiff 𝒜 δ_t L =
      (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket L H) (k : ℕ) :
    superTimeDiff 𝒜 δ_t (L ^ k) =
      (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket (L ^ k) H := by
  let _ := LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)
  have hD := isSuperderivation_superTimeDiff 𝒜 δ_t hδ
  have hLk_even : ∀ m : ℕ, L ^ m ∈ superTimeGrading 𝒜 0 := by
    intro m
    induction m with
    | zero => exact SetLike.GradedOne.one_mem
    | succ m ihm =>
      rw [pow_succ, ← add_zero (0 : ZMod 2)]
      exact SetLike.mul_mem_graded ihm hL
  induction k with
  | zero =>
    rw [pow_zero, hD.map_one]
    rw [← proj_zero_add_proj_one (superTimeGrading 𝒜) H, map_add,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _
        SetLike.GradedOne.one_mem (proj_mem (superTimeGrading 𝒜) 0 H),
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _
        SetLike.GradedOne.one_mem (proj_mem (superTimeGrading 𝒜) 1 H)]
    simp [supercommutator_zero_left]
  | succ k ih =>
    rw [pow_succ, hD.leibniz (hLk_even k) L, ih, hlax, koszulSign_zero_right, one_smul]
    have hmul : ∀ (j : ZMod 2) (h : SuperTimeAlgebra 𝒜), h ∈ superTimeGrading 𝒜 j →
        (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket (L ^ k * L) h =
          (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket (L ^ k) h * L +
            L ^ k * (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket L h := by
      intro j h hh
      have hLkL : L ^ k * L ∈ superTimeGrading 𝒜 0 := by
        rw [← add_zero (0 : ZMod 2)]
        exact SetLike.mul_mem_graded (hLk_even k) hL
      have h00 : (0 : ZMod 2) = 0 + 0 := by simp
      rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ hLkL hh,
        LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ (hLk_even k) hh,
        LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ hL hh]
      conv_lhs => rw [h00]
      rw [supercommutator_mul_left 0 0 j (L ^ k) L h, koszulSign_zero_left, one_smul, add_comm]
    rw [← proj_zero_add_proj_one (superTimeGrading 𝒜) H, map_add, map_add, map_add,
      add_mul, mul_add, hmul 0 _ (proj_mem _ 0 H), hmul 1 _ (proj_mem _ 1 H)]
    abel

/-- Extension of an `R`-linear functional `T : A →ₗ[R] R` to `SuperTimeAlgebra 𝒜 →ₗ[R] R × R`,
evaluating `(L₀ + \tau L₁) ↦ (T L₀, T L₁)`. -/
def superTimeTrace (T : A →ₗ[R] R) : SuperTimeAlgebra 𝒜 →ₗ[R] R × R where
  toFun z := (T z.fst, T z.snd)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Pointwise evaluation `superTimeTrace 𝒜 T z = (T z.fst, T z.snd)`. -/
@[simp, grind =]
theorem superTimeTrace_apply (T : A →ₗ[R] R) (z : SuperTimeAlgebra 𝒜) :
    superTimeTrace 𝒜 T z = (T z.fst, T z.snd) := rfl

/-- Every supertrace `T` on `(A, 𝒜)` extends via `superTimeTrace 𝒜 T` to a functional vanishing
on all superbrackets of `(SuperTimeAlgebra 𝒜, superTimeGrading 𝒜)`. -/
theorem superTimeTrace_bracket_eq_zero {T : A →ₗ[R] R}
    (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsSupertrace 𝒜 T)
    (X Y : SuperTimeAlgebra 𝒜) :
    superTimeTrace 𝒜 T
      ((LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket X Y) = 0 := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  let _ := LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)
  have hhom : ∀ (i j : ZMod 2) (x y : SuperTimeAlgebra 𝒜),
      x ∈ superTimeGrading 𝒜 i → y ∈ superTimeGrading 𝒜 j →
        superTimeTrace 𝒜 T
          ((LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket x y) = 0 := by
    intro i j x y hx hy
    rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem (superTimeGrading 𝒜) hx hy,
      supercommutator_def]
    ext
    · dsimp only [superTimeTrace_apply, superTime_sub_fst, superTime_mul_fst, Prod.fst_zero]
      have hsym := traceBilinearForm_superSymm_of_supertrace 𝒜 hT hx.1 hy.1
      simp only [traceBilinearForm_apply] at hsym
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;> simp [hsym, hs]
    · dsimp only [superTimeTrace_apply, superTime_sub_snd, Prod.snd_zero]
      have h1 : T (parityInvolution 𝒜 x.fst * y.snd) =
          (koszulSign i 1 * koszulSign i (j + 1)) • T (y.snd * x.fst) := by
        rw [parityInvolution_def, parityTwist_apply_of_mem 𝒜 1 hx.1]
        have hsym := traceBilinearForm_superSymm_of_supertrace 𝒜 hT hx.1 hy.2
        simp only [traceBilinearForm_apply] at hsym
        rcases Int.units_eq_one_or (koszulSign i 1) with hs | hs <;>
          rcases Int.units_eq_one_or (koszulSign i (j + 1)) with hs' | hs' <;>
          simp [hsym, hs, hs', neg_mul]
      have h2 : T (x.snd * y.fst) = koszulSign (i + 1) j • T (y.fst * x.snd) :=
        traceBilinearForm_superSymm_of_supertrace 𝒜 hT hx.2 hy.1
      have h3 : T (parityInvolution 𝒜 y.fst * x.snd) =
          koszulSign j 1 • T (y.fst * x.snd) := by
        rw [parityInvolution_def, parityTwist_apply_of_mem 𝒜 1 hy.1]
        rcases Int.units_eq_one_or (koszulSign j 1) with hs | hs <;> simp [hs, neg_mul]
      have hsign1 : koszulSign i 1 * koszulSign i (j + 1) = koszulSign i j := by
        rw [koszulSign_add_right, mul_left_comm, koszulSign_mul_self, mul_one]
      have hsign2 : koszulSign (i + 1) j = koszulSign i j * koszulSign j 1 := by
        rw [koszulSign_add_left, koszulSign_comm 1 j]
      rcases Int.units_eq_one_or (koszulSign i j) with hs | hs <;>
        rcases Int.units_eq_one_or (koszulSign j 1) with hsj | hsj
      · simp only [hs, one_smul, superTime_mul_snd, map_sub, map_add, h1, h2, h3, hsign1, hsign2,
          hsj, one_mul]
        abel
      · simp only [hs, one_smul, superTime_mul_snd, map_sub, map_add, h1, h2, h3, hsign1, hsign2,
          hsj, mul_neg, mul_one, Units.neg_smul]
        abel
      · simp only [hs, Units.neg_smul, one_smul, superTime_neg_snd, superTime_mul_snd,
          sub_neg_eq_add, map_add, h1, h2, h3, hsign1, hsign2, hsj, mul_one]
        abel
      · simp only [hs, Units.neg_smul, one_smul, superTime_neg_snd, superTime_mul_snd,
          sub_neg_eq_add, map_add, h1, h2, h3, hsign1, hsign2, hsj, neg_mul, one_mul]
        abel
  induction X using DirectSum.Decomposition.inductionOn (superTimeGrading 𝒜) with
  | zero => simp
  | @homogeneous i x =>
    induction Y using DirectSum.Decomposition.inductionOn (superTimeGrading 𝒜) with
    | zero => simp
    | @homogeneous j y => exact hhom i j x y x.2 y.2
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]

/-- Conservation of all supertrace integrals `T (L ^ k)` under Shander's `(1|1)`-dimensional
super-Lax equation `D_{1|1} L = [L, H]_s`: both `\partial_\tau (T(L^k)) = 0` and
`\partial_t (T(L^k)) = 0` hold for every supertrace `T` (even or odd) and every `k : ℕ`. -/
theorem superLax_supertrace_pow_eq_zero (δ_t : TauCeti.derivationLieAlgebra R A)
    (hδ : ∀ (i : ZMod 2), ∀ a ∈ 𝒜 i, (δ_t : Module.End R A) a ∈ 𝒜 i)
    {T : A →ₗ[R] R} (hT : let _ := LieSuperalgebra.ofGradedAlgebra 𝒜; IsSupertrace 𝒜 T)
    {L : SuperTimeAlgebra 𝒜} (hL : L ∈ superTimeGrading 𝒜 0) (H : SuperTimeAlgebra 𝒜)
    (hlax : superTimeDiff 𝒜 δ_t L =
      (LieSuperalgebra.ofGradedAlgebra (superTimeGrading 𝒜)).bracket L H) (k : ℕ) :
    superTimeTrace 𝒜 T (superTimeDiff 𝒜 δ_t (L ^ k)) = 0 := by
  rw [superTimeDiff_pow_eq_bracket_of_superLax 𝒜 δ_t hδ hL H hlax k]
  exact superTimeTrace_bracket_eq_zero 𝒜 hT (L ^ k) H

end SuperTimeDerivationAndLax

end SuperTimeLax

/-! ### Section 4.4: KKS Poisson bracket and odd antibracket involution -/

section PoissonAndAntibracket

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The trace Casimir functional `L ↦ T (L ^ k)` on `A`. -/
def tracePowFunctional (T : A →ₗ[R] R) (k : ℕ) (L : A) : R :=
  T (L ^ k)

/-- Definitional unfolding of `tracePowFunctional T k`. -/
theorem tracePowFunctional_def (T : A →ₗ[R] R) (k : ℕ) :
    tracePowFunctional T k = fun L ↦ T (L ^ k) := rfl

/-- Pointwise evaluation `tracePowFunctional T k L = T (L ^ k)`. -/
@[simp, grind =]
theorem tracePowFunctional_apply (T : A →ₗ[R] R) (k : ℕ) (L : A) :
    tracePowFunctional T k L = T (L ^ k) := rfl

/-- The Kirillov–Kostant–Souriau (KKS) Poisson bracket `{f, g}(X) := X([df(X), dg(X)])` on
`\mathfrak{g}^* = (A →ₗ[R] R)`. -/
def kksPoissonBracket (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) : R :=
  X (df X * dg X - dg X * df X)

/-- Definitional unfolding of `kksPoissonBracket df dg`. -/
theorem kksPoissonBracket_def (df dg : (A →ₗ[R] R) → A) :
    kksPoissonBracket df dg = fun X ↦ X (df X * dg X - dg X * df X) := rfl

/-- Pointwise evaluation `kksPoissonBracket df dg X = X (df X * dg X - dg X * df X)`. -/
@[simp, grind =]
theorem kksPoissonBracket_apply (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) :
    kksPoissonBracket df dg X = X (df X * dg X - dg X * df X) := rfl

/-- Skew-symmetry of the KKS Poisson bracket: `{f, g}(X) = -{g, f}(X)`. -/
theorem kksPoissonBracket_skew (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) :
    kksPoissonBracket df dg X = -kksPoissonBracket dg df X := by
  simp only [kksPoissonBracket_apply, ← map_neg, neg_sub]

/-- Self-vanishing of the KKS Poisson bracket: `{f, f}(X) = 0`. -/
theorem kksPoissonBracket_self (df : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) :
    kksPoissonBracket df df X = 0 := by
  simp [kksPoissonBracket_apply]

private lemma nsmul_pow_comm (j k : ℕ) (L : A) :
    (j • L ^ (j - 1)) * (k • L ^ (k - 1)) = (k • L ^ (k - 1)) * (j • L ^ (j - 1)) := by
  have hcast : ∀ (m : ℕ) (x : A), x * (m : A) = (m : A) * x :=
    fun m x ↦ (Nat.cast_commute m x).symm
  calc
    (j • L ^ (j - 1)) * (k • L ^ (k - 1))
        = (j : A) * (L ^ (j - 1) * (k : A) * L ^ (k - 1)) := by
            simp only [nsmul_eq_mul, mul_assoc]
    _ = ((j : A) * (k : A)) * (L ^ (j - 1) * L ^ (k - 1)) := by
            rw [hcast k (L ^ (j - 1)), ← mul_assoc, ← mul_assoc, mul_assoc]
    _ = ((k : A) * (j : A)) * (L ^ (k - 1) * L ^ (j - 1)) := by
            rw [← Nat.cast_mul, mul_comm j k, Nat.cast_mul, ← pow_add, ← pow_add,
              add_comm (j - 1) (k - 1)]
    _ = (k • L ^ (k - 1)) * (j • L ^ (j - 1)) := by
            rw [mul_assoc, ← mul_assoc (j : A), ← hcast j (L ^ (k - 1))]
            simp only [nsmul_eq_mul, mul_assoc]

/-- Involution of the trace Casimir functionals `f_k(L) = T (L ^ k)` under the KKS Poisson bracket
`{f_j, f_k}(b(L, ·)) = 0` for all `j, k ≥ 1` (and in fact all `j, k : ℕ`). -/
theorem kksPoissonBracket_tracePow_eq_zero (T : A →ₗ[R] R) (j k : ℕ) (L : A) :
    kksPoissonBracket (fun _ : A →ₗ[R] R ↦ j • L ^ (j - 1))
      (fun _ : A →ₗ[R] R ↦ k • L ^ (k - 1)) (traceBilinearForm T L) = 0 := by
  rw [kksPoissonBracket_apply, nsmul_pow_comm j k L, sub_self, map_zero]

variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The graded KKS super-Poisson bracket `{f, g}_s(X) := X([df(X), dg(X)]_s)` on `(A →ₗ[R] R)`. -/
def kksSuperBracket (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) : R :=
  X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket (df X) (dg X))

/-- Pointwise evaluation of `kksSuperBracket 𝒜 df dg X`. -/
@[simp, grind =]
theorem kksSuperBracket_apply (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) :
    kksSuperBracket 𝒜 df dg X =
      X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket (df X) (dg X)) := rfl

/-- Graded skew-symmetry of `kksSuperBracket`: `{f, g}_s(X) = -((-1)^(i * j) • {g, f}_s(X))` when
`df X ∈ 𝒜 i` and `dg X ∈ 𝒜 j`. -/
theorem kksSuperBracket_skew {i j : ZMod 2} {df dg : (A →ₗ[R] R) → A} {X : A →ₗ[R] R}
    (hdf : df X ∈ 𝒜 i) (hdg : dg X ∈ 𝒜 j) :
    kksSuperBracket 𝒜 df dg X = -(koszulSign i j • kksSuperBracket 𝒜 dg df X) := by
  let _ := LieSuperalgebra.ofGradedAlgebra 𝒜
  rw [kksSuperBracket_apply, LieSuperalgebra.bracket_skew (ℒ := 𝒜) hdf hdg, map_neg]
  simp only [Units.smul_def, map_zsmul, kksSuperBracket_apply]

/-- The odd KKS antibracket `{f, g}_{odd}(X) := X([df(X), dg(X)]_s)` on `\Pi\mathfrak{g}^*`
induced by an odd non-degenerate invariant form `b(L, ·) = traceBilinearForm qtr L`. -/
def kksAntibracket (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) : R :=
  kksSuperBracket 𝒜 df dg X

/-- Pointwise evaluation of `kksAntibracket 𝒜 df dg X`. -/
@[simp, grind =]
theorem kksAntibracket_apply (df dg : (A →ₗ[R] R) → A) (X : A →ₗ[R] R) :
    kksAntibracket 𝒜 df dg X =
      X ((LieSuperalgebra.ofGradedAlgebra 𝒜).bracket (df X) (dg X)) := rfl

/-- On odd functionals on `\Pi\mathfrak{g}^*` (whose gradients under `\mathfrak{g} \simeq
\Pi\mathfrak{g}^*` are even, `df X ∈ 𝒜 0` and `dg X ∈ 𝒜 0`), `kksAntibracket` is
skew-symmetric and hence vanishes on `(f, f)` (`{f, f}_{odd}(X) = 0`). -/
theorem kksAntibracket_skew_of_even_grad {df dg : (A →ₗ[R] R) → A} {X : A →ₗ[R] R}
    (hdf : df X ∈ 𝒜 0) (hdg : dg X ∈ 𝒜 0) :
    kksAntibracket 𝒜 df dg X = -kksAntibracket 𝒜 dg df X := by
  simpa [kksAntibracket, koszulSign_zero_left] using kksSuperBracket_skew 𝒜 hdf hdg

/-- On even functionals on `\Pi\mathfrak{g}^*` (whose gradients under `\mathfrak{g} \simeq
\Pi\mathfrak{g}^*` are odd, `df X ∈ 𝒜 1` and `dg X ∈ 𝒜 1`), `kksAntibracket` is symmetric:
`{f, g}_{odd}(X) = {g, f}_{odd}(X)`. -/
theorem kksAntibracket_symm_of_odd_grad {df dg : (A →ₗ[R] R) → A} {X : A →ₗ[R] R}
    (hdf : df X ∈ 𝒜 1) (hdg : dg X ∈ 𝒜 1) :
    kksAntibracket 𝒜 df dg X = kksAntibracket 𝒜 dg df X := by
  simpa [kksAntibracket, koszulSign_one_one] using kksSuperBracket_skew 𝒜 hdf hdg

private lemma pow_mem_zero_of_mem_zero {L : A} (hL : L ∈ 𝒜 0) (m : ℕ) : L ^ m ∈ 𝒜 0 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact SetLike.GradedOne.one_mem
  | succ m ihm =>
    rw [pow_succ, ← add_zero (0 : ZMod 2)]
    exact SetLike.mul_mem_graded ihm hL

private lemma pow_even_mem_zero_of_mem_one {L : A} (hL : L ∈ 𝒜 1) (m : ℕ) :
    L ^ (2 * m) ∈ 𝒜 0 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact SetLike.GradedOne.one_mem
  | succ m ihm =>
    rw [Nat.mul_succ, pow_add, pow_two]
    have hL2 : L * L ∈ 𝒜 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      exact h11 ▸ SetLike.mul_mem_graded hL hL
    rw [← add_zero (0 : ZMod 2)]
    exact SetLike.mul_mem_graded ihm hL2

/-- Involution of odd-supertrace Casimir functionals `f_k(L) = qtr(L ^ k)` under the odd KKS
antibracket `{f_j, f_k}_{odd}(b(L, ·)) = 0` for all `j, k ≥ 1` on `L ∈ 𝒜 0`. -/
theorem kksAntibracket_oddSupertracePow_eq_zero_of_even (qtr : A →ₗ[R] R) (j k : ℕ)
    {L : A} (hL : L ∈ 𝒜 0) :
    kksAntibracket 𝒜 (fun _ : A →ₗ[R] R ↦ j • L ^ (j - 1))
      (fun _ : A →ₗ[R] R ↦ k • L ^ (k - 1)) (traceBilinearForm qtr L) = 0 := by
  have hj : j • L ^ (j - 1) ∈ 𝒜 0 := nsmul_mem (pow_mem_zero_of_mem_zero 𝒜 hL (j - 1)) j
  have hk : k • L ^ (k - 1) ∈ 𝒜 0 := nsmul_mem (pow_mem_zero_of_mem_zero 𝒜 hL (k - 1)) k
  rw [kksAntibracket_apply, LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hj hk,
    supercommutator_zero_left, nsmul_pow_comm j k L, sub_self, map_zero]

/-- On odd elements `L ∈ 𝒜 1`, the odd-supertrace Casimirs `f_k(L) = qtr(L ^ k)` have even
gradients `k • L ^ (k - 1) ∈ 𝒜 0` for every odd exponent `k`, so `{f_j, f_k}_{odd}(b(L, ·)) = 0`
whenever `Odd j ∨ Odd k` (including self-involution `{f_k, f_k}_{odd}(b(L, ·)) = 0` for all
odd `k`). -/
theorem kksAntibracket_oddSupertracePow_eq_zero_of_odd_pow (qtr : A →ₗ[R] R)
    {j k : ℕ} (hjk : Odd j ∨ Odd k) {L : A} (hL : L ∈ 𝒜 1) :
    kksAntibracket 𝒜 (fun _ : A →ₗ[R] R ↦ j • L ^ (j - 1))
      (fun _ : A →ₗ[R] R ↦ k • L ^ (k - 1)) (traceBilinearForm qtr L) = 0 := by
  rcases hjk with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hj : (2 * m + 1) • L ^ (2 * m + 1 - 1) ∈ 𝒜 0 := by
      rw [Nat.add_sub_cancel]
      exact nsmul_mem (pow_even_mem_zero_of_mem_one 𝒜 hL m) (2 * m + 1)
    rw [kksAntibracket_apply, ← proj_zero_add_proj_one 𝒜 (k • L ^ (k - 1)), map_add,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hj (proj_mem 𝒜 0 _),
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 hj (proj_mem 𝒜 1 _),
      supercommutator_zero_left, supercommutator_zero_left]
    have hrearr :
        (2 * m + 1) • L ^ (2 * m + 1 - 1) * proj 𝒜 0 (k • L ^ (k - 1)) -
          proj 𝒜 0 (k • L ^ (k - 1)) * ((2 * m + 1) • L ^ (2 * m + 1 - 1)) +
        ((2 * m + 1) • L ^ (2 * m + 1 - 1) * proj 𝒜 1 (k • L ^ (k - 1)) -
          proj 𝒜 1 (k • L ^ (k - 1)) * ((2 * m + 1) • L ^ (2 * m + 1 - 1))) =
        (2 * m + 1) • L ^ (2 * m + 1 - 1) *
            (proj 𝒜 0 (k • L ^ (k - 1)) + proj 𝒜 1 (k • L ^ (k - 1))) -
          (proj 𝒜 0 (k • L ^ (k - 1)) + proj 𝒜 1 (k • L ^ (k - 1))) *
            ((2 * m + 1) • L ^ (2 * m + 1 - 1)) := by
      simp only [mul_add, add_mul]; abel
    rw [hrearr, proj_zero_add_proj_one, nsmul_pow_comm (2 * m + 1) k L, sub_self, map_zero]
  · have hk : (2 * m + 1) • L ^ (2 * m + 1 - 1) ∈ 𝒜 0 := by
      rw [Nat.add_sub_cancel]
      exact nsmul_mem (pow_even_mem_zero_of_mem_one 𝒜 hL m) (2 * m + 1)
    rw [kksAntibracket_apply, ← proj_zero_add_proj_one 𝒜 (j • L ^ (j - 1)), map_add,
      LinearMap.add_apply,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (proj_mem 𝒜 0 _) hk,
      LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (proj_mem 𝒜 1 _) hk,
      supercommutator_zero_right, supercommutator_zero_right]
    have hrearr :
        proj 𝒜 0 (j • L ^ (j - 1)) * ((2 * m + 1) • L ^ (2 * m + 1 - 1)) -
          (2 * m + 1) • L ^ (2 * m + 1 - 1) * proj 𝒜 0 (j • L ^ (j - 1)) +
        (proj 𝒜 1 (j • L ^ (j - 1)) * ((2 * m + 1) • L ^ (2 * m + 1 - 1)) -
          (2 * m + 1) • L ^ (2 * m + 1 - 1) * proj 𝒜 1 (j • L ^ (j - 1))) =
        (proj 𝒜 0 (j • L ^ (j - 1)) + proj 𝒜 1 (j • L ^ (j - 1))) *
            ((2 * m + 1) • L ^ (2 * m + 1 - 1)) -
          (2 * m + 1) • L ^ (2 * m + 1 - 1) *
            (proj 𝒜 0 (j • L ^ (j - 1)) + proj 𝒜 1 (j • L ^ (j - 1))) := by
      simp only [add_mul, mul_add]; abel
    rw [hrearr, proj_zero_add_proj_one, nsmul_pow_comm j (2 * m + 1) L, sub_self, map_zero]

/-- Self-involution `{f_k, f_k}_{odd}(b(L, ·)) = 0` of every odd-supertrace Casimir functional
`f_k(L) = qtr(L ^ k)` (with even Hamiltonian gradient `L ↦ proj 𝒜 0 (k • L ^ (k - 1))` on
`\Pi\mathfrak{g}^*`) for all `k : ℕ` and all `L : A`. -/
theorem kksAntibracket_oddSupertracePow_self_eq_zero (qtr : A →ₗ[R] R) (k : ℕ) (L : A) :
    kksAntibracket 𝒜 (fun _ : A →ₗ[R] R ↦ proj 𝒜 0 (k • L ^ (k - 1)))
      (fun _ : A →ₗ[R] R ↦ proj 𝒜 0 (k • L ^ (k - 1))) (traceBilinearForm qtr L) = 0 := by
  rw [kksAntibracket_apply,
    LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem 𝒜 (proj_mem 𝒜 0 _) (proj_mem 𝒜 0 _),
    supercommutator_zero_left, sub_self, map_zero]

end PoissonAndAntibracket

/-! ### Concrete `Q(n)` odd-supertrace Casimir evaluation and involution -/

section QueerCasimirInvolution

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]

private lemma queerPi_pow_two_mul (Y : Matrix n n R) (m : ℕ) :
    (queerPi Y) ^ (2 * m) = queerInl (Y ^ (2 * m)) := by
  induction m with
  | zero => simp [queerInl_def]; rfl
  | succ m ihm =>
    rw [Nat.mul_succ, pow_add, ihm, pow_two, queerPi_mul_queerPi, queerInl_mul_queerInl,
      ← pow_two, ← pow_add]

private lemma queerPi_pow_two_mul_add_one (Y : Matrix n n R) (m : ℕ) :
    (queerPi Y) ^ (2 * m + 1) = queerPi (Y ^ (2 * m + 1)) := by
  rw [pow_succ, queerPi_pow_two_mul, queerInl_mul_queerPi, ← pow_succ]

/-- On odd elements `L = \Pi(Y) = queerPi Y ∈ Q(n)_1`, the odd queer-trace Casimir functional
`tracePowFunctional (queerTraceLinearMap n R) (2 * m + 1)` evaluates nontrivially to
`Matrix.trace (Y ^ (2 * m + 1))`. -/
theorem queerTracePow_odd_apply (Y : Matrix n n R) (m : ℕ) :
    tracePowFunctional (queerTraceLinearMap n R) (2 * m + 1) (queerPi Y) =
      Matrix.trace (Y ^ (2 * m + 1)) := by
  rw [tracePowFunctional_apply, queerPi_pow_two_mul_add_one, queerTraceLinearMap_apply, queerPi_snd]

/-- On odd elements `L = \Pi(Y) = queerPi Y ∈ Q(n)_1`, all nontrivial odd queer-trace Casimir
functionals `f_{2m+1}(L) = qtr(L^{2m+1})` are pairwise and self-in involution under the odd
KKS antibracket on `\Pi\mathfrak{q}(n)^*`. -/
theorem kksAntibracket_queerTracePow_odd_eq_zero (m₁ m₂ : ℕ) (Y : Matrix n n R) :
    kksAntibracket (queerGrading R (Matrix n n R))
      (fun _ : QueerAssoc (Matrix n n R) →ₗ[R] R ↦
        (2 * m₁ + 1) • (queerPi Y) ^ (2 * m₁ + 1 - 1))
      (fun _ : QueerAssoc (Matrix n n R) →ₗ[R] R ↦
        (2 * m₂ + 1) • (queerPi Y) ^ (2 * m₂ + 1 - 1))
      (traceBilinearForm (queerTraceLinearMap n R) (queerPi Y)) = 0 :=
  kksAntibracket_oddSupertracePow_eq_zero_of_odd_pow (queerGrading R (Matrix n n R))
    (queerTraceLinearMap n R) (Or.inl ⟨m₁, rfl⟩) (by simp)

end QueerCasimirInvolution

end

end Papers.arxiv_2302_11857
