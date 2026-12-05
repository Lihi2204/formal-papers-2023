module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Graded
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Papers.arxiv_2304_00662.QNumbers

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The $q$-Deformed Witt Hom-Lie Algebra $\mathcal{V}^q$

This module constructs the $q$-deformed Witt Hom-Lie algebra $\mathcal{V}^q$ on the canonical
finitely supported module carrier `WittSpace K` ($= \mathbb{Z} \to_0 K$), together with its
canonical basis $\{L_n \mid n \in \mathbb{Z}\}$, rank-one $\mathbb{Z}$-grading, internal
direct-sum decomposition, bilinear bracket $[L_m, L_n] = (\{m\}_q - \{n\}_q) L_{m + n}$, and
homogeneous degree-$k$ twisting endomorphisms $\alpha_k(L_n) = (1 + q^{n - k}) L_{n + k}$.

## Main declarations

- `Papers.«arxiv-2304.00662».QDeformedWitt.WittSpace`, `wittL`, `wittBasis`, `witt_ext_L`,
  `witt_ext_L₂`: carrier, canonical basis, and linear / bilinear extensionality principles.
- `Papers.«arxiv-2304.00662».QDeformedWitt.wittPiece`, `instDecompositionWittPiece`,
  `mem_wittPiece_iff`, `mem_wittPiece_iff_forall_ne`: rank-one $\mathbb{Z}$-grading
  $\mathcal{V}^q = \bigoplus_{n \in \mathbb{Z}} K L_n$.
- `Papers.«arxiv-2304.00662».QDeformedWitt.wittBracket`, `wittTwistDeg`, `wittTwist`,
  `isSkewSymmetric_wittBracket`, `wittBracket_self`, `isHomLie_witt_deg`, `isHomLie_witt`,
  `isGradedBracket_wittBracket`, `isHomogeneousOp_wittTwistDeg`, `isEvenOp_wittTwist`: Hom-Lie and
  $\mathbb{Z}$-graded structures on $\mathcal{V}^q$.

## Source correspondence

- Paper: Ismail Laraiedh and Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and
  $q$-deformed $W(2,2)$ algebras*, `arXiv:2304.00662v1`
  (`main.tex`).
- Example `\label{ex1}` (lines 399–428): `WittSpace`, `wittL`, `wittBasis`, `wittPiece`,
  `instDecompositionWittPiece`, `wittBracket`, `wittTwist`, `isSkewSymmetric_wittBracket`,
  `wittBracket_self`, `isHomLie_witt`, `isGradedBracket_wittBracket`, `isHomogeneousOp_wittTwist`,
  `isEvenOp_wittTwist`.
- Example `\label{ex1modified:degk}` (lines 430–434): `wittTwistDeg`, `wittTwistDeg_L`,
  `isHomLie_witt_deg`, `isHomogeneousOp_wittTwistDeg`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

/-! ### Basis-level criteria for alternating brackets and Hom-Jacobi identities -/

section BasisHelpers

/-- A skew-symmetric bilinear map on a `Finsupp` module is alternating if it vanishes on every
single-element generator `Finsupp.single i 1`. -/
theorem alternating_of_finsupp {ι K : Type*} [CommRing K]
    (B : (ι →₀ K) →ₗ[K] (ι →₀ K) →ₗ[K] (ι →₀ K)) [HomBracket.IsSkewSymmetric B]
    (hsingle : ∀ i : ι, B (Finsupp.single i 1) (Finsupp.single i 1) = 0)
    (x : ι →₀ K) : B x x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [LinearMap.map_add₂, map_add, map_add, hf, hg, zero_add, add_zero,
      HomBracket.IsSkewSymmetric.add_self_eq_zero]
  | single i c =>
    have hsmul : Finsupp.single i c = c • (Finsupp.single i 1 : ι →₀ K) := by
      simp
    rw [hsmul, LinearMap.map_smul₂, map_smul, hsingle i, smul_zero, smul_zero]

private def homJacobiTrilinear {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ B (α x) (B y z) + B (α y) (B z x) + B (α z) (B x y)
          map_add' := fun z₁ z₂ ↦ by
            simp only [map_add, LinearMap.add_apply]
            abel
          map_smul' := fun r z ↦ by
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_add] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
    abel
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_add]

/-- A skew-symmetric bilinear map and twisting endomorphism satisfy the Hom-Jacobi identity on a
module `A` if the cyclic Hom-Jacobi sum vanishes on every triple of basis elements. -/
theorem isHomLie_of_basis {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (b : Module.Basis ι R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    [HomBracket.IsSkewSymmetric B]
    (hJ : ∀ i j m : ι,
      B (α (b i)) (B (b j) (b m)) + B (α (b j)) (B (b m) (b i)) +
        B (α (b m)) (B (b i) (b j)) = 0) :
    HomBracket.IsHomLie B α where
  hom_jacobi := by
    have hzero : homJacobiTrilinear B α = 0 :=
      b.ext fun i ↦ b.ext fun j ↦ b.ext fun m ↦ hJ i j m
    intro x y z
    exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hzero x) y) z

end BasisHelpers

/-! ### The $q$-deformed Witt Hom-Lie algebra $\mathcal{V}^q$ -/

/-- Underlying `K`-module `ℤ →₀ K` of the $q$-deformed Witt algebra $\mathcal{V}^q$, realized as
the canonical finitely supported free `K`-module on $\mathbb{Z}$. -/
abbrev WittSpace (K : Type*) [Semiring K] := ℤ →₀ K

section WittSemiring

variable {K : Type*} [Semiring K]

/-- Canonical basis element $L_n \in \mathcal{V}^q$ supported at degree $n \in \mathbb{Z}$. -/
noncomputable def wittL (n : ℤ) : WittSpace K := Finsupp.single n 1

/-- Definitional unfolding of `wittL`. -/
theorem wittL_def (n : ℤ) : (wittL n : WittSpace K) = Finsupp.single n 1 := rfl

/-- Coordinate evaluation of `wittL n` at $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem wittL_apply (n m : ℤ) : (wittL n : WittSpace K) m = if n = m then 1 else 0 :=
  Finsupp.single_apply

/-- Diagonal coordinate evaluation `(wittL n) n = 1`. -/
theorem wittL_apply_self (n : ℤ) : (wittL n : WittSpace K) n = 1 := by simp

/-- Off-diagonal coordinate evaluation `(wittL n) m = 0` for $n \neq m$. -/
theorem wittL_apply_of_ne {n m : ℤ} (h : n ≠ m) : (wittL n : WittSpace K) m = 0 := by simp [h]

/-- Over a nontrivial semiring, every basis vector `wittL n` is nonzero. -/
@[simp]
theorem wittL_ne_zero [Nontrivial K] (n : ℤ) : (wittL n : WittSpace K) ≠ 0 :=
  fun h ↦ by simpa using DFunLike.congr_fun h n

variable (K) in
/-- Over a nontrivial semiring, `n ↦ wittL n` is injective. -/
theorem wittL_injective [Nontrivial K] : Function.Injective (wittL (K := K)) :=
  fun m _ h ↦ (by simpa using DFunLike.congr_fun h m : _ = m).symm

/-- Equality of basis vectors `wittL m = wittL n` over a nontrivial semiring. -/
@[simp, grind =]
theorem wittL_inj [Nontrivial K] {m n : ℤ} : (wittL m : WittSpace K) = wittL n ↔ m = n :=
  (wittL_injective K).eq_iff

/-- A scalar multiple `c • wittL n` vanishes if and only if `c = 0`. -/
theorem witt_smul_L_eq_zero_iff {c : K} {n : ℤ} :
    c • (wittL n : WittSpace K) = 0 ↔ c = 0 :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h n, fun h ↦ by rw [h, zero_smul]⟩

/-- Two scalar multiples of `wittL n` coincide if and only if their scalars coincide. -/
theorem witt_smul_L_eq_iff {c₁ c₂ : K} {n : ℤ} :
    c₁ • (wittL n : WittSpace K) = c₂ • wittL n ↔ c₁ = c₂ :=
  ⟨fun h ↦ by simpa using DFunLike.congr_fun h n, fun h ↦ by rw [h]⟩

variable (K) in
/-- Canonical $\mathbb{Z}$-indexed `K`-basis $\{L_n \mid n \in \mathbb{Z}\}$ of `WittSpace K`. -/
noncomputable def wittBasis : Module.Basis ℤ K (WittSpace K) := Finsupp.basisSingleOne

variable (K) in
/-- Definitional unfolding of `wittBasis`. -/
theorem wittBasis_def : wittBasis K = Finsupp.basisSingleOne := rfl

variable (K) in
/-- Evaluating `wittBasis K` at $n \in \mathbb{Z}$ yields `wittL n`. -/
@[simp, grind =]
theorem wittBasis_apply (n : ℤ) : wittBasis K n = wittL n := by simp [wittBasis, wittL]

variable (K) in
/-- Coordinate functional of `wittBasis K` at $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem wittBasis_repr_apply (x : WittSpace K) (n : ℤ) : (wittBasis K).repr x n = x n := rfl

/-- Two `K`-linear maps out of `WittSpace K` are equal if they agree on every basis element
`wittL n`. -/
theorem witt_ext_L {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : WittSpace K →ₗ[K] M} (h : ∀ n : ℤ, f (wittL n) = g (wittL n)) : f = g :=
  (wittBasis K).ext fun n ↦ by simpa only [wittBasis_apply] using h n

end WittSemiring

/-- Two `K`-bilinear maps on `WittSpace K` are equal if they agree on all pairs of basis elements
`wittL m` and `wittL n`. -/
theorem witt_ext_L₂ {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]
    {B₁ B₂ : WittSpace K →ₗ[K] WittSpace K →ₗ[K] M}
    (h : ∀ m n : ℤ, B₁ (wittL m) (wittL n) = B₂ (wittL m) (wittL n)) : B₁ = B₂ :=
  witt_ext_L fun m ↦ witt_ext_L fun n ↦ h m n

section WittGrading

variable {K : Type*} [CommRing K]

variable (K) in
/-- Homogeneous degree-$n$ submodule $\mathcal{V}^q_n = K \cdot L_n$ of `WittSpace K`. -/
noncomputable def wittPiece (n : ℤ) : Submodule K (WittSpace K) :=
  HomBracket.basisPiece (wittBasis K) n

variable (K) in
/-- Definitional equality linking `wittPiece K` to `HomBracket.basisPiece (wittBasis K)`. -/
theorem wittPiece_def (n : ℤ) : wittPiece K n = HomBracket.basisPiece (wittBasis K) n := rfl

variable (K) in
/-- Explicit span representation `wittPiece K n = Submodule.span K {wittL n}`. -/
theorem wittPiece_eq_span (n : ℤ) : wittPiece K n = Submodule.span K {wittL n} := by
  simp [wittPiece, HomBracket.basisPiece_def]

variable (K) in
/-- Internal direct-sum decomposition $\mathcal{V}^q = \bigoplus_{n \in \mathbb{Z}} \mathcal{V}^q_n$
of `WittSpace K` into its homogeneous rank-one pieces `wittPiece K n`. -/
noncomputable instance instDecompositionWittPiece : DirectSum.Decomposition (wittPiece K) :=
  HomBracket.instDecompositionBasisPiece (wittBasis K)

variable (K) in
/-- Every basis vector `wittL n` belongs to its homogeneous piece `wittPiece K n`. -/
theorem wittL_mem_wittPiece (n : ℤ) : wittL n ∈ wittPiece K n := by
  simpa only [wittPiece, wittBasis_apply] using HomBracket.self_mem_basisPiece (wittBasis K) n

/-- An element `x : WittSpace K` belongs to `wittPiece K n` if and only if `x = c • wittL n` for
some scalar `c : K`. -/
@[simp, grind =]
theorem mem_wittPiece_iff {n : ℤ} {x : WittSpace K} :
    x ∈ wittPiece K n ↔ ∃ c : K, x = c • wittL n := by
  rw [wittPiece_eq_span, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- Coordinate characterization of `wittPiece K n`: an element belongs to `wittPiece K n` if and
only if all coordinates outside degree `n` vanish. -/
theorem mem_wittPiece_iff_forall_ne {n : ℤ} {x : WittSpace K} :
    x ∈ wittPiece K n ↔ ∀ m ≠ n, x m = 0 := by
  rw [mem_wittPiece_iff]
  constructor
  · rintro ⟨c, rfl⟩ m hm
    simp [Ne.symm hm]
  · intro h
    refine ⟨x n, Finsupp.ext fun m ↦ ?_⟩
    by_cases hmn : m = n
    · subst hmn
      simp
    · simp [h m hmn, Ne.symm hmn]

/-- Canonical scalar expansion `x = x n • wittL n` for `x ∈ wittPiece K n`. -/
theorem eq_apply_smul_wittL_of_mem_wittPiece {n : ℤ} {x : WittSpace K} (hx : x ∈ wittPiece K n) :
    x = x n • wittL n := by
  rcases mem_wittPiece_iff.mp hx with ⟨c, rfl⟩
  simp

end WittGrading

section WittHomLie

variable {K : Type*} [Field K]

variable (K) in
/-- Bilinear bracket on `WittSpace K` defined on the canonical basis by
`[L_m, L_n] = ({m}_q - {n}_q) • L_{m + n}`. -/
noncomputable def wittBracket (q : K) : WittSpace K →ₗ[K] WittSpace K →ₗ[K] WittSpace K :=
  (wittBasis K).constr K fun m ↦
    (wittBasis K).constr K fun n ↦
      (qBrace q m - qBrace q n) • wittL (m + n)

variable (K) in
/-- Definitional unfolding of `wittBracket`. -/
theorem wittBracket_def (q : K) :
    wittBracket K q =
      (wittBasis K).constr K fun m ↦
        (wittBasis K).constr K fun n ↦
          (qBrace q m - qBrace q n) • wittL (m + n) := rfl

/-- Evaluation of `wittBracket K q` on basis elements `wittL m` and `wittL n`. -/
@[simp, grind =]
theorem wittBracket_L (q : K) (m n : ℤ) :
    wittBracket K q (wittL m) (wittL n) = (qBrace q m - qBrace q n) • wittL (m + n) := by
  rw [wittBracket, ← wittBasis_apply K m, ← wittBasis_apply K n, (wittBasis K).constr_basis,
    (wittBasis K).constr_basis]

variable (K) in
/-- Homogeneous degree-$k$ twisting endomorphism $\alpha_k$ on `WittSpace K`, mapping
$L_n \mapsto (1 + q^{n - k}) L_{n + k}$. -/
noncomputable def wittTwistDeg (q : K) (k : ℤ) : Module.End K (WittSpace K) :=
  (wittBasis K).constr K fun n ↦ (1 + q ^ (n - k)) • wittL (n + k)

variable (K) in
/-- Definitional unfolding of `wittTwistDeg`. -/
theorem wittTwistDeg_def (q : K) (k : ℤ) :
    wittTwistDeg K q k = (wittBasis K).constr K fun n ↦ (1 + q ^ (n - k)) • wittL (n + k) := rfl

/-- Evaluation of `wittTwistDeg K q k` on a basis element `wittL n`. -/
@[simp, grind =]
theorem wittTwistDeg_L (q : K) (k n : ℤ) :
    wittTwistDeg K q k (wittL n) = (1 + q ^ (n - k)) • wittL (n + k) := by
  rw [wittTwistDeg, ← wittBasis_apply K n, (wittBasis K).constr_basis]

variable (K) in
/-- Standard even (degree-$0$) twisting endomorphism $\alpha = \alpha_0$ on `WittSpace K`, mapping
$L_n \mapsto (1 + q^n) L_n$. -/
noncomputable def wittTwist (q : K) : Module.End K (WittSpace K) :=
  wittTwistDeg K q 0

variable (K) in
/-- Definitional unfolding of `wittTwist` as `wittTwistDeg K q 0`. -/
theorem wittTwist_def (q : K) : wittTwist K q = wittTwistDeg K q 0 := rfl

/-- Specialization of `wittTwistDeg` at degree $k = 0$ to `wittTwist`. -/
@[simp, grind =]
theorem wittTwistDeg_zero (q : K) : wittTwistDeg K q 0 = wittTwist K q := rfl

/-- Evaluation of `wittTwist K q` on a basis element `wittL n`. -/
@[simp, grind =]
theorem wittTwist_L (q : K) (n : ℤ) :
    wittTwist K q (wittL n) = (1 + q ^ n) • wittL n := by
  rw [wittTwist_def, wittTwistDeg_L, sub_zero, add_zero]

variable (K) in
/-- The $q$-deformed Witt bracket `wittBracket K q` is skew-symmetric for every $q \in K$. -/
theorem isSkewSymmetric_wittBracket (q : K) : HomBracket.IsSkewSymmetric (wittBracket K q) := by
  have hflip : wittBracket K q = -(wittBracket K q).flip :=
    witt_ext_L₂ fun m n ↦ by
      simp only [LinearMap.neg_apply, LinearMap.flip_apply, wittBracket_L, add_comm n m,
        ← neg_smul, neg_sub]
  exact ⟨fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun hflip x) y⟩

attribute [instance] isSkewSymmetric_wittBracket

/-- Every diagonal bracket `wittBracket K q x x` vanishes (in arbitrary characteristic). -/
@[simp, grind =]
theorem wittBracket_self (q : K) (x : WittSpace K) : wittBracket K q x x = 0 :=
  alternating_of_finsupp (wittBracket K q)
    (fun n ↦ by
      change wittBracket K q (wittL n) (wittL n) = 0
      simp)
    x

/-- For every nonzero $q \in K$ and every integer degree $k \in \mathbb{Z}$,
`(WittSpace K, wittBracket K q, wittTwistDeg K q k)` is a Hom-Lie algebra. -/
theorem isHomLie_witt_deg {q : K} {k : ℤ} (hq : q ≠ 0) :
    HomBracket.IsHomLie (wittBracket K q) (wittTwistDeg K q k) := by
  refine isHomLie_of_basis (wittBasis K) fun l m n ↦ ?_
  simp only [wittBasis_apply, wittTwistDeg_L, wittBracket_L, map_smul, LinearMap.smul_apply,
    smul_smul]
  have idx₁ : l + k + (m + n) = l + m + n + k := by omega
  have idx₂ : m + k + (n + l) = l + m + n + k := by omega
  have idx₃ : n + k + (l + m) = l + m + n + k := by omega
  rw [idx₁, idx₂, idx₃, ← add_smul, ← add_smul]
  have hsum :
      (qBrace q m - qBrace q n) * ((1 + q ^ (l - k)) * (qBrace q (l + k) - qBrace q (m + n))) +
        (qBrace q n - qBrace q l) * ((1 + q ^ (m - k)) * (qBrace q (m + k) - qBrace q (n + l))) +
        (qBrace q l - qBrace q m) * ((1 + q ^ (n - k)) * (qBrace q (n + k) - qBrace q (l + m))) =
      0 := by
    calc
      _ = (1 + q ^ (l - k)) * (qBrace q m - qBrace q n) * (qBrace q (l + k) - qBrace q (m + n)) +
            (1 + q ^ (m - k)) * (qBrace q n - qBrace q l) * (qBrace q (m + k) - qBrace q (n + l)) +
            (1 + q ^ (n - k)) * (qBrace q l - qBrace q m) *
              (qBrace q (n + k) - qBrace q (l + m)) := by ring
      _ = 0 := qBrace_homJacobi_sum hq k l m n
  rw [hsum, zero_smul]

/-- For every nonzero $q \in K$, `(WittSpace K, wittBracket K q, wittTwist K q)` is a Hom-Lie
algebra. -/
theorem isHomLie_witt {q : K} (hq : q ≠ 0) :
    HomBracket.IsHomLie (wittBracket K q) (wittTwist K q) :=
  isHomLie_witt_deg (k := 0) hq

variable (K) in
/-- The $q$-deformed Witt bracket `wittBracket K q` is $\mathbb{Z}$-graded with respect to
`wittPiece K`. -/
theorem isGradedBracket_wittBracket (q : K) :
    HomBracket.IsGradedBracket (wittPiece K) (wittBracket K q) :=
  HomBracket.isGradedBracket_basisPiece (wittBasis K) fun m n ↦ by
    simpa only [wittBasis_apply] using wittBracket_L (K := K) q m n

attribute [instance] isGradedBracket_wittBracket

variable (K) in
/-- The twisting endomorphism `wittTwistDeg K q k` is homogeneous of degree $k$ with respect to
`wittPiece K`. -/
theorem isHomogeneousOp_wittTwistDeg (q : K) (k : ℤ) :
    HomBracket.IsHomogeneousOp (wittPiece K) (wittTwistDeg K q k) k :=
  HomBracket.isHomogeneousOp_basisPiece (wittBasis K) fun n ↦ by
    simpa only [wittBasis_apply] using wittTwistDeg_L (K := K) q k n

attribute [instance] isHomogeneousOp_wittTwistDeg

variable (K) in
/-- The standard twisting map `wittTwist K q` is homogeneous of degree $0$ with respect to
`wittPiece K`. -/
theorem isHomogeneousOp_wittTwist (q : K) :
    HomBracket.IsHomogeneousOp (wittPiece K) (wittTwist K q) 0 :=
  isHomogeneousOp_wittTwistDeg K q 0

attribute [instance] isHomogeneousOp_wittTwist

variable (K) in
/-- The standard twisting map `wittTwist K q` is an even operator with respect to `wittPiece K`. -/
theorem isEvenOp_wittTwist (q : K) :
    HomBracket.IsEvenOp (wittPiece K) (wittTwist K q) :=
  isHomogeneousOp_wittTwist K q

variable (K) in
/-- Non-abelianness witness `[L_1, L_0] = L_1 ≠ 0` showing `wittBracket K q ≠ 0` for every
$q \in K$. -/
theorem wittBracket_ne_zero (q : K) : wittBracket K q ≠ 0 := by
  intro h
  have h10 : wittBracket K q (wittL 1) (wittL 0) = 0 := by simp [h]
  rw [wittBracket_L, qBrace_one_index, qBrace_zero, sub_zero, one_smul, add_zero] at h10
  exact wittL_ne_zero 1 h10

end WittHomLie

end QDeformedWitt

end Papers.arxiv_2304_00662
