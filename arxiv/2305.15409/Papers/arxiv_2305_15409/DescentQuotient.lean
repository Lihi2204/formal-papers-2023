module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitin Nitsure, "Smooth homomorphisms admit
   noetherian reductions", arXiv:2305.15409, https://arxiv.org/abs/2305.15409. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Smooth.Basic
public import Papers.arxiv_2305_15409.CoefficientSubalgebra

/-!
# Descended Quotient Algebra, Base-Change Isomorphisms, and Smoothness

Given `f`, `u`, and `h` over a commutative ring `A` satisfying `IsSmoothThickeningWitness f u h`,
this module constructs the descended presentation ideal `I₀ ≤ MvPolynomial (Fin n) A₀` and quotient
algebra `B₀ = SmoothDescentQuotient f u h`, proves the `A`-algebra base-change isomorphism
`A ⊗[A₀] B₀ ≃ₐ[A] A[X₀, …, X_{n-1}] ⧸ I` via `A ⊗[A₀] P₀ ≃ₐ[A] P` and
`P ⊗[P₀] (P₀ ⧸ I₀) ≃ₐ[P] P ⧸ I`, constructs the descended polynomial endomorphism `σ : P₀ →ₐ[A₀] P₀`
and section `s₀ : B₀ →ₐ[A₀] P₀ ⧸ I₀²`, and deduces that `B₀` is smooth over `A₀` and finitely
generated over `ℤ`.

## Main declarations

* `Papers.arxiv_2305_15409.smoothDescentIdeal`: descended ideal `I₀` spanned by
  `smoothDescentRel f u h`.
* `Papers.arxiv_2305_15409.SmoothDescentQuotient`: descended quotient algebra `B₀ = P₀ ⧸ I₀`.
* `Papers.arxiv_2305_15409.smoothDescentToQuotient`: induced `A₀`-algebra homomorphism
  `B₀ →ₐ[A₀] P ⧸ I`.
* `Papers.arxiv_2305_15409.smoothDescentPolyBaseChangeEquiv`,
  `Papers.arxiv_2305_15409.smoothDescentQuotBaseChangeEquiv`,
  `Papers.arxiv_2305_15409.smoothDescentBaseChangeEquiv`: intermediate and composite base-change
  isomorphisms.
* `Papers.arxiv_2305_15409.smoothDescentEndo`,
  `Papers.arxiv_2305_15409.smoothDescentSection`: descended endomorphism `σ : P₀ →ₐ[A₀] P₀`
  and section `s₀ : B₀ →ₐ[A₀] P₀ ⧸ I₀²`.
* `Papers.arxiv_2305_15409.formallySmooth_smoothDescentQuotient`,
  `Papers.arxiv_2305_15409.smooth_smoothDescentQuotient`: formal smoothness and smoothness of
  `B₀` over `A₀`.

## Source correspondence

* Nitin Nitsure, *Smooth homomorphisms admit noetherian reductions*, `arXiv:2305.15409`,
  proof of Proposition 1 (`main.tex`, lines 109–144):
  * Lines 109–120: `smoothDescentIdeal`, `map_smoothDescentIdeal`, `SmoothDescentQuotient`,
    `smoothDescentToQuotient`, `smoothDescentPolyBaseChangeEquiv`,
    `smoothDescentQuotBaseChangeEquiv`, `smoothDescentBaseChangeEquiv`.
  * Lines 122–144: `smoothDescentEndo`, `smoothDescentSection`,
    `kerSquareLift_comp_smoothDescentSection`, `formallySmooth_smoothDescentQuotient`,
    `smooth_smoothDescentQuotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15409

open MvPolynomial
open scoped TensorProduct

universe u

section QuotientAndBaseChange

variable {A : Type u} [CommRing A] {n m : ℕ}

/-- The descended presentation ideal spanned by `smoothDescentRel f u h` in
`MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)`. -/
noncomputable def smoothDescentIdeal (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    Ideal (MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :=
  Ideal.span (Set.range (smoothDescentRel f u h))

lemma smoothDescentIdeal_def (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    smoothDescentIdeal f u h = Ideal.span (Set.range (smoothDescentRel f u h)) :=
  (rfl)

/-- Every descended relation `smoothDescentRel f u h j` lies in `smoothDescentIdeal f u h`. -/
theorem smoothDescentRel_mem_smoothDescentIdeal (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) (j : Fin m) :
    smoothDescentRel f u h j ∈ smoothDescentIdeal f u h :=
  Ideal.subset_span ⟨j, rfl⟩

/-- Extending `smoothDescentIdeal f u h` along `MvPolynomial.map (algebraMap A₀ A)` recovers
`Ideal.span (Set.range f)`. -/
@[simp, grind =]
theorem map_smoothDescentIdeal (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    (smoothDescentIdeal f u h).map
        (MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A)) =
      Ideal.span (Set.range f) := by
  rw [smoothDescentIdeal_def, Ideal.map_span, ← Set.range_comp]
  exact congrArg Ideal.span (congrArg Set.range (funext (map_smoothDescentRel f u h)))

/-- The descended finitely presented quotient algebra
`B₀ = MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) ⧸ smoothDescentIdeal f u h`. -/
abbrev SmoothDescentQuotient (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) : Type u :=
  MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) ⧸ smoothDescentIdeal f u h

/-- The descended quotient algebra `SmoothDescentQuotient f u h` is finitely presented over
`smoothDescentSubalgebra f u h`. -/
theorem finitePresentation_smoothDescentQuotient (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    Algebra.FinitePresentation (smoothDescentSubalgebra f u h) (SmoothDescentQuotient f u h) :=
  Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_range (smoothDescentRel f u h)))

/-- The descended quotient algebra `SmoothDescentQuotient f u h` is a finite-type `ℤ`-algebra. -/
theorem finiteType_int_smoothDescentQuotient (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    Algebra.FiniteType ℤ (SmoothDescentQuotient f u h) :=
  have := finitePresentation_smoothDescentQuotient f u h
  Algebra.FiniteType.trans (finiteType_smoothDescentSubalgebra f u h) inferInstance

/-- The descended quotient algebra `SmoothDescentQuotient f u h` is a Noetherian ring. -/
theorem isNoetherianRing_smoothDescentQuotient (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    IsNoetherianRing (SmoothDescentQuotient f u h) :=
  have := finiteType_int_smoothDescentQuotient f u h
  Algebra.FiniteType.isNoetherianRing ℤ (SmoothDescentQuotient f u h)

/-- The `A₀`-algebra homomorphism from `SmoothDescentQuotient f u h` to
`MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)` induced by the coefficient inclusion
`A₀ → A`. -/
noncomputable def smoothDescentToQuotient (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    SmoothDescentQuotient f u h →ₐ[smoothDescentSubalgebra f u h]
      MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f) :=
  Ideal.Quotient.liftₐ (smoothDescentIdeal f u h)
    ((Ideal.Quotient.mkₐ (smoothDescentSubalgebra f u h) (Ideal.span (Set.range f))).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId (smoothDescentSubalgebra f u h) A)))
    fun p hp ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, mapAlgHom_apply,
        Ideal.Quotient.eq_zero_iff_mem, ← map_smoothDescentIdeal f u h]
      exact Ideal.mem_map_of_mem _ hp

@[simp, grind =]
lemma smoothDescentToQuotient_mk (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (p : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    smoothDescentToQuotient f u h (Ideal.Quotient.mk (smoothDescentIdeal f u h) p) =
      Ideal.Quotient.mk (Ideal.span (Set.range f))
        (MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) p) :=
  (rfl)

/-- The canonical `A`-algebra base-change isomorphism
`A ⊗[A₀] MvPolynomial (Fin n) A₀ ≃ₐ[A] MvPolynomial (Fin n) A`. -/
noncomputable def smoothDescentPolyBaseChangeEquiv (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    A ⊗[smoothDescentSubalgebra f u h]
      MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) ≃ₐ[A]
      MvPolynomial (Fin n) A :=
  MvPolynomial.algebraTensorAlgEquiv (smoothDescentSubalgebra f u h) A

lemma smoothDescentPolyBaseChangeEquiv_def (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    smoothDescentPolyBaseChangeEquiv f u h =
      MvPolynomial.algebraTensorAlgEquiv (smoothDescentSubalgebra f u h) A :=
  (rfl)

@[simp, grind =]
lemma smoothDescentPolyBaseChangeEquiv_tmul (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (a : A) (p : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    smoothDescentPolyBaseChangeEquiv f u h (a ⊗ₜ p) =
      a • MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) p :=
  MvPolynomial.algebraTensorAlgEquiv_tmul (smoothDescentSubalgebra f u h) A a p

@[simp, grind =]
lemma smoothDescentPolyBaseChangeEquiv_symm_X (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) (i : Fin n) :
    (smoothDescentPolyBaseChangeEquiv f u h).symm (MvPolynomial.X i) = 1 ⊗ₜ MvPolynomial.X i :=
  MvPolynomial.algebraTensorAlgEquiv_symm_X (smoothDescentSubalgebra f u h) A i

@[simp, grind =]
lemma smoothDescentPolyBaseChangeEquiv_symm_map (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (p : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    (smoothDescentPolyBaseChangeEquiv f u h).symm
        (MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) p) = 1 ⊗ₜ p :=
  MvPolynomial.algebraTensorAlgEquiv_symm_map (smoothDescentSubalgebra f u h) A p

/-- Extending `smoothDescentIdeal f u h` along `Algebra.TensorProduct.includeRight` and
`smoothDescentPolyBaseChangeEquiv f u h` yields `Ideal.span (Set.range f)`. -/
lemma span_eq_map_smoothDescentPolyBaseChangeEquiv (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    Ideal.span (Set.range f) =
      ((smoothDescentIdeal f u h).map
        (Algebra.TensorProduct.includeRight (R := smoothDescentSubalgebra f u h) (A := A)
          (B := MvPolynomial (Fin n) (smoothDescentSubalgebra f u h))).toRingHom).map
        (smoothDescentPolyBaseChangeEquiv f u h : _ →+* MvPolynomial (Fin n) A) := by
  rw [Ideal.map_map, ← map_smoothDescentIdeal f u h]
  congr 1
  refine RingHom.ext fun p ↦ ?_
  change _ = smoothDescentPolyBaseChangeEquiv f u h (1 ⊗ₜ p)
  rw [smoothDescentPolyBaseChangeEquiv_tmul, one_smul]

/-- The `A`-algebra base-change isomorphism
`A ⊗[smoothDescentSubalgebra f u h] SmoothDescentQuotient f u h ≃ₐ[A]
MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)`. -/
noncomputable def smoothDescentBaseChangeEquiv (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    A ⊗[smoothDescentSubalgebra f u h] SmoothDescentQuotient f u h ≃ₐ[A]
      MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f) :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := smoothDescentSubalgebra f u h) A
      (MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) A (smoothDescentIdeal f u h)).trans
    (Ideal.quotientEquivAlg _ (Ideal.span (Set.range f))
      (smoothDescentPolyBaseChangeEquiv f u h)
      (span_eq_map_smoothDescentPolyBaseChangeEquiv f u h))

@[simp, grind =]
lemma smoothDescentBaseChangeEquiv_tmul (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (a : A) (b₀ : SmoothDescentQuotient f u h) :
    smoothDescentBaseChangeEquiv f u h (a ⊗ₜ b₀) = a • smoothDescentToQuotient f u h b₀ := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b₀
  change Ideal.Quotient.mk (Ideal.span (Set.range f))
    (smoothDescentPolyBaseChangeEquiv f u h (a ⊗ₜ p)) = _
  rw [smoothDescentPolyBaseChangeEquiv_tmul, smoothDescentToQuotient_mk,
    ← Ideal.Quotient.mkₐ_eq_mk A, map_smul]

lemma smoothDescentBaseChangeEquiv_one_tmul (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (b₀ : SmoothDescentQuotient f u h) :
    smoothDescentBaseChangeEquiv f u h (1 ⊗ₜ b₀) = smoothDescentToQuotient f u h b₀ := by
  rw [smoothDescentBaseChangeEquiv_tmul, one_smul]

/-- Composing `smoothDescentBaseChangeEquiv f u h` with `Algebra.TensorProduct.includeRight`
recovers the canonical `A₀`-algebra homomorphism `smoothDescentToQuotient f u h`. -/
theorem smoothDescentBaseChangeEquiv_comp_includeRight (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    ((smoothDescentBaseChangeEquiv f u h).toAlgHom.restrictScalars
        (smoothDescentSubalgebra f u h)).comp Algebra.TensorProduct.includeRight =
      smoothDescentToQuotient f u h :=
  AlgHom.ext (smoothDescentBaseChangeEquiv_one_tmul f u h)

@[simp, grind =]
lemma smoothDescentBaseChangeEquiv_symm_mk_X (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) (i : Fin n) :
    (smoothDescentBaseChangeEquiv f u h).symm
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPolynomial.X i)) =
      1 ⊗ₜ Ideal.Quotient.mk (smoothDescentIdeal f u h) (MvPolynomial.X i) := by
  apply (smoothDescentBaseChangeEquiv f u h).injective
  rw [AlgEquiv.apply_symm_apply, smoothDescentBaseChangeEquiv_one_tmul,
    smoothDescentToQuotient_mk, map_X]

section PolyQuotientBaseChange

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The `MvPolynomial (Fin n) A`-algebra base-change isomorphism
`P ⊗[P₀] (P₀ ⧸ I₀) ≃ₐ[P] P ⧸ I` extending the descended ideal `I₀` to `I = P I₀`. -/
noncomputable def smoothDescentQuotBaseChangeEquiv (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A ⊗[MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)]
      SmoothDescentQuotient f u h ≃ₐ[MvPolynomial (Fin n) A]
      MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f) :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot
      (MvPolynomial (Fin n) A) (smoothDescentIdeal f u h)).symm.trans
    (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin n) A) (map_smoothDescentIdeal f u h))

@[simp, grind =]
lemma smoothDescentQuotBaseChangeEquiv_tmul_mk (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (p : MvPolynomial (Fin n) A)
    (q : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    smoothDescentQuotBaseChangeEquiv f u h
        (p ⊗ₜ Ideal.Quotient.mk (smoothDescentIdeal f u h) q) =
      Ideal.Quotient.mk (Ideal.span (Set.range f))
        (MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) q * p) :=
  (rfl)

@[simp, grind =]
lemma smoothDescentQuotBaseChangeEquiv_symm_mk (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (p : MvPolynomial (Fin n) A) :
    (smoothDescentQuotBaseChangeEquiv f u h).symm
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) p) = p ⊗ₜ 1 :=
  (rfl)

end PolyQuotientBaseChange

end QuotientAndBaseChange

section EndomorphismAndSmoothness

variable {A : Type u} [CommRing A] {n m : ℕ}

/-- The `A₀`-algebra endomorphism `σ` of `MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)`
sending each variable `X i` to `X i + smoothDescentOffset (smoothDescentLinearCoeff f u h)
(smoothDescentRel f u h) i`. -/
noncomputable def smoothDescentEndo (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) →ₐ[smoothDescentSubalgebra f u h]
      MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) :=
  MvPolynomial.aeval fun i ↦
    MvPolynomial.X i +
      smoothDescentOffset (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i

lemma smoothDescentEndo_def (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    smoothDescentEndo f u h =
      MvPolynomial.aeval fun i ↦
        MvPolynomial.X i +
          smoothDescentOffset (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i :=
  (rfl)

@[simp, grind =]
lemma smoothDescentEndo_X (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) (i : Fin n) :
    smoothDescentEndo f u h (MvPolynomial.X i) =
      MvPolynomial.X i +
        smoothDescentOffset (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i := by
  simp [smoothDescentEndo_def]

private lemma map_smoothDescentEndo (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A)
    (p : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) (smoothDescentEndo f u h p) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + smoothDescentOffset u f i)
        (MvPolynomial.map (algebraMap (smoothDescentSubalgebra f u h) A) p) := by
  have hcomp :
      (MvPolynomial.mapAlgHom (Algebra.ofId (smoothDescentSubalgebra f u h) A)).comp
        (smoothDescentEndo f u h) =
        ((MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + smoothDescentOffset u f i)).restrictScalars
          (smoothDescentSubalgebra f u h)).comp
          (MvPolynomial.mapAlgHom (Algebra.ofId (smoothDescentSubalgebra f u h) A)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun hcomp p

variable {f : Fin m → MvPolynomial (Fin n) A}
  {u : Fin n → Fin m → MvPolynomial (Fin n) A}
  {h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A}

/-- Under `IsSmoothThickeningWitness f u h`, the descended endomorphism `smoothDescentEndo f u h`
maps each descended relation `smoothDescentRel f u h j` into `smoothDescentIdeal f u h ^ 2`. -/
theorem smoothDescentEndo_rel_mem_sq (hw : IsSmoothThickeningWitness f u h) (j : Fin m) :
    smoothDescentEndo f u h (smoothDescentRel f u h j) ∈ smoothDescentIdeal f u h ^ 2 := by
  have heq :
      smoothDescentEndo f u h (smoothDescentRel f u h j) =
        ∑ k : Fin m, ∑ l : Fin m,
          smoothDescentQuadCoeff f u h j k l *
            smoothDescentRel f u h k * smoothDescentRel f u h l := by
    apply map_smoothDescentSubalgebra_injective f u h
    rw [map_smoothDescentEndo, map_smoothDescentRel, (isSmoothThickeningWitness_iff _ _ _).mp hw j]
    simp
  rw [heq, pow_two]
  refine Ideal.sum_mem _ fun k _ ↦ Ideal.sum_mem _ fun l _ ↦ ?_
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_left _ _ (smoothDescentRel_mem_smoothDescentIdeal f u h k))
    (smoothDescentRel_mem_smoothDescentIdeal f u h l)

/-- Under `IsSmoothThickeningWitness f u h`, the descended endomorphism `smoothDescentEndo f u h`
maps `smoothDescentIdeal f u h` into `smoothDescentIdeal f u h ^ 2`. -/
theorem smoothDescentIdeal_le_comap_sq (hw : IsSmoothThickeningWitness f u h) :
    smoothDescentIdeal f u h ≤
      (smoothDescentIdeal f u h ^ 2).comap (smoothDescentEndo f u h).toRingHom := by
  rw [smoothDescentIdeal_def, Ideal.span_le]
  rintro x ⟨j, rfl⟩
  exact smoothDescentEndo_rel_mem_sq hw j

/-- The `A₀`-algebra section `s₀ : B₀ →ₐ[A₀] P₀ ⧸ I₀²` induced by `smoothDescentEndo f u h` under
`IsSmoothThickeningWitness f u h`. -/
noncomputable def smoothDescentSection (hw : IsSmoothThickeningWitness f u h) :
    SmoothDescentQuotient f u h →ₐ[smoothDescentSubalgebra f u h]
      MvPolynomial (Fin n) (smoothDescentSubalgebra f u h) ⧸ smoothDescentIdeal f u h ^ 2 :=
  Ideal.quotientMapₐ (smoothDescentIdeal f u h ^ 2) (smoothDescentEndo f u h)
    (smoothDescentIdeal_le_comap_sq hw)

lemma smoothDescentSection_def (hw : IsSmoothThickeningWitness f u h) :
    smoothDescentSection hw =
      Ideal.quotientMapₐ (smoothDescentIdeal f u h ^ 2) (smoothDescentEndo f u h)
        (smoothDescentIdeal_le_comap_sq hw) :=
  (rfl)

@[simp, grind =]
lemma smoothDescentSection_mk (hw : IsSmoothThickeningWitness f u h)
    (p : MvPolynomial (Fin n) (smoothDescentSubalgebra f u h)) :
    smoothDescentSection hw (Ideal.Quotient.mk (smoothDescentIdeal f u h) p) =
      Ideal.Quotient.mk (smoothDescentIdeal f u h ^ 2) (smoothDescentEndo f u h p) :=
  (rfl)

/-- Composing the quotient factor map `P₀ ⧸ I₀² →ₐ[A₀] B₀` with `smoothDescentSection hw` yields
the identity on `SmoothDescentQuotient f u h`. -/
theorem factor_comp_smoothDescentSection (hw : IsSmoothThickeningWitness f u h) :
    (Ideal.Quotient.factorₐ (smoothDescentSubalgebra f u h)
        (Ideal.pow_le_self two_ne_zero)).comp (smoothDescentSection hw) =
      AlgHom.id (smoothDescentSubalgebra f u h) (SmoothDescentQuotient f u h) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply,
    smoothDescentSection_mk, smoothDescentEndo_X, Ideal.Quotient.factorₐ_apply,
    Ideal.Quotient.factor_mk, map_add, AlgHom.id_apply]
  have hmem :
      smoothDescentOffset (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i ∈
        smoothDescentIdeal f u h :=
    smoothDescentOffset_mem_span (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]

/-- Identification of `smoothDescentIdeal f u h ^ 2` with the squared kernel of
`Ideal.Quotient.mkₐ`. -/
lemma smoothDescentIdeal_sq_eq_ker_mkₐ_sq (f : Fin m → MvPolynomial (Fin n) A)
    (u : Fin n → Fin m → MvPolynomial (Fin n) A)
    (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A) :
    smoothDescentIdeal f u h ^ 2 =
      RingHom.ker
        (Ideal.Quotient.mkₐ (smoothDescentSubalgebra f u h)
          (smoothDescentIdeal f u h)).toRingHom ^ 2 :=
  congrArg (· ^ 2) (by ext x; simp)

/-- Transporting `smoothDescentSection hw` along `smoothDescentIdeal_sq_eq_ker_mkₐ_sq` splits
`(Ideal.Quotient.mkₐ (smoothDescentSubalgebra f u h) (smoothDescentIdeal f u h)).kerSquareLift`. -/
theorem kerSquareLift_comp_smoothDescentSection (hw : IsSmoothThickeningWitness f u h) :
    (Ideal.Quotient.mkₐ (smoothDescentSubalgebra f u h)
      (smoothDescentIdeal f u h)).kerSquareLift.comp
        ((Ideal.quotientEquivAlgOfEq (smoothDescentSubalgebra f u h)
          (smoothDescentIdeal_sq_eq_ker_mkₐ_sq f u h)).toAlgHom.comp
          (smoothDescentSection hw)) =
      AlgHom.id (smoothDescentSubalgebra f u h) (SmoothDescentQuotient f u h) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    Ideal.Quotient.mkₐ_eq_mk, smoothDescentSection_mk, smoothDescentEndo_X,
    AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk, AlgHom.kerSquareLift_mk,
    Ideal.Quotient.mkₐ_eq_mk, map_add]
  have hmem :
      smoothDescentOffset (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i ∈
        smoothDescentIdeal f u h :=
    smoothDescentOffset_mem_span (smoothDescentLinearCoeff f u h) (smoothDescentRel f u h) i
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]

/-- Under `IsSmoothThickeningWitness f u h`, the descended quotient algebra
`SmoothDescentQuotient f u h` is formally smooth over `smoothDescentSubalgebra f u h`. -/
theorem formallySmooth_smoothDescentQuotient (hw : IsSmoothThickeningWitness f u h) :
    Algebra.FormallySmooth (smoothDescentSubalgebra f u h) (SmoothDescentQuotient f u h) :=
  Algebra.FormallySmooth.of_split
    (Ideal.Quotient.mkₐ (smoothDescentSubalgebra f u h) (smoothDescentIdeal f u h))
    _ (kerSquareLift_comp_smoothDescentSection hw)

/-- Under `IsSmoothThickeningWitness f u h`, the descended quotient algebra
`SmoothDescentQuotient f u h` is smooth over `smoothDescentSubalgebra f u h`. -/
theorem smooth_smoothDescentQuotient (hw : IsSmoothThickeningWitness f u h) :
    Algebra.Smooth (smoothDescentSubalgebra f u h) (SmoothDescentQuotient f u h) where
  formallySmooth := formallySmooth_smoothDescentQuotient hw
  finitePresentation := finitePresentation_smoothDescentQuotient f u h

end EndomorphismAndSmoothness

end Papers.arxiv_2305_15409
