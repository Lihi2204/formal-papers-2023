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

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Papers.arxiv_2305_15409.DescentQuotient

import Mathlib.RingTheory.Smooth.Flat

/-!
# Noetherian Reduction of Smooth Homomorphisms and Flatness

This module completes Nitsure's proof of Proposition 1 and Corollary 2 in `arXiv:2305.15409`.
Starting from any smooth algebra `B` over `A` (i.e., finitely presented and formally smooth), we
extract a finite presentation `A[X₀, …, X_{n-1}] ⧸ (f₀, …, f_{m-1}) ≃ₐ[A] B` and a quadratic
thickening witness `IsSmoothThickeningWitness f u h`, descend to the finite-type Noetherian
`ℤ`-subalgebra `A₀ ≤ A` and smooth `A₀`-algebra `B₀`, and invoke the Noetherian smooth-implies-flat
theorem (`Algebra.Smooth.flat_of_isNoetherianRing`) to establish injectivity of `B₀ → B` and
flatness of `A → B` via base change.

## Main declarations

* `Papers.arxiv_2305_15409.exists_smoothThickeningWitness`: extracts an explicit finite
  presentation and quadratic thickening witness `(f, u, h)` from `Algebra.Smooth A B`.
* `Papers.arxiv_2305_15409.injective_induced_of_smooth_of_injective`: if `A₀` is a finite-type
  `ℤ`-algebra, `B₀` is smooth over `A₀`, `A₀ → A` is injective, and `A ⊗[A₀] B₀ ≃ₐ[A] B`, then
  the induced map `B₀ → B` is injective.
* `Papers.arxiv_2305_15409.smoothDescentToQuotient_injective`: injectivity of `B₀ → P ⧸ I`.
* `Papers.arxiv_2305_15409.exists_subalgebra_noetherian_reduction`: Proposition 1 with `A₀ ≤ A`.
* `Papers.arxiv_2305_15409.exists_noetherian_reduction`: Proposition 1 (algebra formulation).
* `Papers.arxiv_2305_15409.ringHom_exists_noetherian_reduction`: Proposition 1 (ring homomorphism
  formulation).
* `Papers.arxiv_2305_15409.flat_of_smooth`,
  `Papers.arxiv_2305_15409.ringHom_flat_of_smooth`: Corollary 2 (every smooth homomorphism is
  flat, deduced by base change from the Noetherian reduction).

## Source correspondence

* Nitin Nitsure, *Smooth homomorphisms admit noetherian reductions*, `arXiv:2305.15409`:
  * Proposition 1 (`main.tex`, lines 66–73) and its proof (`main.tex`, lines 77–149):
    `exists_smoothThickeningWitness`, `injective_induced_of_smooth_of_injective`,
    `exists_subalgebra_noetherian_reduction`, `exists_noetherian_reduction`,
    `ringHom_exists_noetherian_reduction`.
  * Corollary 2 (`main.tex`, lines 155–164): `flat_of_smooth`, `ringHom_flat_of_smooth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15409

open MvPolynomial
open scoped Pointwise TensorProduct

universe u₀ v₀ u v

private lemma flat_tensor_baseChange {A₀ : Type u₀} {B₀ : Type v₀} {A : Type u}
    [CommRing A₀] [CommRing B₀] [CommRing A] [Algebra A₀ A] [Algebra A₀ B₀]
    (hB₀ : Module.Flat A₀ B₀) :
    Module.Flat A (A ⊗[A₀] B₀) := by
  have : Module.Flat A₀ B₀ := hB₀
  infer_instance

private lemma mul_range_pair {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → R) :
    Set.range f * Set.range f = Set.range (fun kl : Fin m × Fin m ↦ f kl.1 * f kl.2) := by
  ext x
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    exact ⟨(k, l), rfl⟩
  · rintro ⟨⟨k, l⟩, rfl⟩
    exact ⟨f k, ⟨k, rfl⟩, f l, ⟨l, rfl⟩, rfl⟩

/-- Given a smooth `A`-algebra `B`, there exist `n, m : ℕ`, relation polynomials
`f : Fin m → MvPolynomial (Fin n) A`, linear lift coefficients `u`, quadratic relation
coefficients `h`, and an `A`-algebra isomorphism
`MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f) ≃ₐ[A] B` satisfying
`IsSmoothThickeningWitness f u h`. -/
theorem exists_smoothThickeningWitness (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    ∃ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) A)
      (u : Fin n → Fin m → MvPolynomial (Fin n) A)
      (h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A),
      Nonempty ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) ≃ₐ[A] B) ∧
      IsSmoothThickeningWitness f u h := by
  classical
  obtain ⟨n, I, e₀, s, hs⟩ :=
    Algebra.FinitePresentation.iff.mp (inferInstance : Algebra.FinitePresentation A B)
  let m : ℕ := s.card
  let f : Fin m → MvPolynomial (Fin n) A := fun j ↦ (s.equivFin.symm j : MvPolynomial (Fin n) A)
  have hrange : Set.range f = (s : Set (MvPolynomial (Fin n) A)) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (s.equivFin.symm j).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp [f]⟩
  have hI : Ideal.span (Set.range f) = I := by rw [hrange, hs]
  let J : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range f)
  let e : (MvPolynomial (Fin n) A ⧸ J) ≃ₐ[A] B := (Ideal.quotientEquivAlgOfEq A hI).trans e₀
  have : Algebra.FormallySmooth A (MvPolynomial (Fin n) A ⧸ J) :=
    Algebra.FormallySmooth.of_equiv e.symm
  let p : MvPolynomial (Fin n) A →ₐ[A] MvPolynomial (Fin n) A ⧸ J := Ideal.Quotient.mkₐ A J
  obtain ⟨s₀, hs₀⟩ :=
    (Algebra.FormallySmooth.iff_split_surjection p (Ideal.Quotient.mkₐ_surjective A J)).mp
      inferInstance
  have hker : RingHom.ker p.toRingHom = J := Ideal.Quotient.mkₐ_ker A J
  let sSec : (MvPolynomial (Fin n) A ⧸ J) →ₐ[A] MvPolynomial (Fin n) A ⧸ J ^ 2 :=
    (Ideal.quotientEquivAlgOfEq A (by rw [hker])).toAlgHom.comp s₀
  have hsSec :
      ∀ x : MvPolynomial (Fin n) A ⧸ J,
        Ideal.Quotient.factorₐ A (Ideal.pow_le_self two_ne_zero) (sSec x) = x := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (s₀ x)
    have hsplit : p.kerSquareLift (s₀ x) = x := DFunLike.congr_fun hs₀ x
    rw [← hy, AlgHom.kerSquareLift_mk] at hsplit
    have hy' : sSec x = Ideal.Quotient.mk (J ^ 2) y := by
      simp only [sSec, AlgHom.comp_apply, ← hy, AlgEquiv.coe_toAlgHom,
        Ideal.quotientEquivAlgOfEq_mk]
    rw [hy', Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]
    exact hsplit
  have hlift :
      ∀ i : Fin n,
        ∃ y : MvPolynomial (Fin n) A, Ideal.Quotient.mk (J ^ 2) y = sSec (p (MvPolynomial.X i)) :=
    fun i ↦ Ideal.Quotient.mk_surjective _
  choose y hy using hlift
  have hmemJ : ∀ i : Fin n, y i - MvPolynomial.X i ∈ J := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    change p (y i) - p (MvPolynomial.X i) = 0
    have hpy : p (y i) = p (MvPolynomial.X i) := by
      have hfac := hsSec (p (MvPolynomial.X i))
      rw [← hy i, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk] at hfac
      exact hfac
    rw [hpy, sub_self]
  have hu_ex :
      ∀ i : Fin n,
        ∃ u_i : Fin m → MvPolynomial (Fin n) A, ∑ j, u_i j * f j = y i - MvPolynomial.X i :=
    fun i ↦ Ideal.mem_span_range_iff_exists_fun.mp (hmemJ i)
  choose u hu using hu_ex
  have hy_eq : ∀ i : Fin n, y i = MvPolynomial.X i + smoothDescentOffset u f i := by
    intro i
    rw [smoothDescentOffset_def, hu i, add_sub_cancel]
  have hcomp :
      sSec.comp p =
        (Ideal.Quotient.mkₐ A (J ^ 2)).comp
          (MvPolynomial.aeval fun i ↦ MvPolynomial.X i + smoothDescentOffset u f i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X, ← hy_eq i, hy i]
  have hmemJ2 :
      ∀ j : Fin m,
        MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + smoothDescentOffset u f i) (f j) ∈
          J ^ 2 := by
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hpj : p (f j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    have hval := DFunLike.congr_fun hcomp (f j)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hpj, map_zero] at hval
    exact hval.symm
  have hJ2 : J ^ 2 = Ideal.span (Set.range fun kl : Fin m × Fin m ↦ f kl.1 * f kl.2) := by
    rw [pow_two]
    dsimp only [J]
    rw [Ideal.span_mul_span, mul_range_pair f]
  have hh_ex :
      ∀ j : Fin m,
        ∃ h_j : Fin m × Fin m → MvPolynomial (Fin n) A,
          ∑ kl : Fin m × Fin m, h_j kl * (f kl.1 * f kl.2) =
            MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + smoothDescentOffset u f i) (f j) := by
    intro j
    exact Ideal.mem_span_range_iff_exists_fun.mp (hJ2 ▸ hmemJ2 j)
  choose h₀ hh₀ using hh_ex
  refine ⟨n, m, f, u, fun j k l ↦ h₀ j (k, l), ⟨e⟩, ?_⟩
  rw [isSmoothThickeningWitness_iff]
  intro j
  rw [← hh₀ j, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc]

/-- If `A₀` is a finite-type `ℤ`-algebra, `B₀` is smooth over `A₀`, `A₀ → A` is injective, and
`e : A ⊗[A₀] B₀ ≃ₐ[A] B`, then the induced homomorphism `B₀ →+* B` (`b₀ ↦ e (1 ⊗ₜ b₀)`) is
injective. This captures the base-change injectivity step using Conde-Lago's theorem for
Noetherian rings (`Algebra.Smooth.flat_of_isNoetherianRing`). -/
theorem injective_induced_of_smooth_of_injective
    {A₀ : Type u₀} {B₀ : Type v₀} {A : Type u} {B : Type v}
    [CommRing A₀] [CommRing B₀] [CommRing A] [CommRing B]
    [Algebra A₀ A] [Algebra A₀ B₀] [Algebra A B]
    (hA₀ : Algebra.FiniteType ℤ A₀) (hsm₀ : Algebra.Smooth A₀ B₀)
    (hinj : Function.Injective (algebraMap A₀ A))
    (e : A ⊗[A₀] B₀ ≃ₐ[A] B) :
    Function.Injective
      (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)).toRingHom) := by
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  have hflat₀ : Module.Flat A₀ B₀ :=
    @Algebra.Smooth.flat_of_isNoetherianRing A₀ B₀ _ _ _ ‹_› hsm₀
  have hinjR : Function.Injective
      (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)) :=
    @Algebra.TensorProduct.includeRight_injective A₀ A B₀ _ _ _ _ _ hflat₀ hinj
  exact e.injective.comp hinjR

/-- Under `IsSmoothThickeningWitness f u h`, the descended map
`smoothDescentToQuotient f u h : B₀ →ₐ[A₀] P ⧸ I` is injective. -/
theorem smoothDescentToQuotient_injective {A : Type u} [CommRing A] {n m : ℕ}
    {f : Fin m → MvPolynomial (Fin n) A}
    {u : Fin n → Fin m → MvPolynomial (Fin n) A}
    {h : Fin m → Fin m → Fin m → MvPolynomial (Fin n) A}
    (hw : IsSmoothThickeningWitness f u h) :
    Function.Injective (smoothDescentToQuotient f u h) := by
  have hfn :
      ⇑(smoothDescentToQuotient f u h) =
        ⇑((smoothDescentBaseChangeEquiv f u h).toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := smoothDescentSubalgebra f u h)
            (A := A) (B := SmoothDescentQuotient f u h)).toRingHom) := by
    ext b₀
    change smoothDescentToQuotient f u h b₀ = smoothDescentBaseChangeEquiv f u h (1 ⊗ₜ b₀)
    rw [smoothDescentBaseChangeEquiv_one_tmul]
  rw [show Function.Injective (smoothDescentToQuotient f u h) ↔
    Function.Injective ((smoothDescentBaseChangeEquiv f u h).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := smoothDescentSubalgebra f u h)
        (A := A) (B := SmoothDescentQuotient f u h)).toRingHom) from
    by simp only [Function.Injective, hfn]]
  exact injective_induced_of_smooth_of_injective
    (finiteType_smoothDescentSubalgebra f u h)
    (smooth_smoothDescentQuotient hw)
    (algebraMap_smoothDescentSubalgebra_injective f u h)
    (smoothDescentBaseChangeEquiv f u h)

/-- Composing the induced map `B₀ →+* B` (`b₀ ↦ e (1 ⊗ₜ b₀)`) with `algebraMap A₀ B₀` agrees
with `(algebraMap A B).comp (algebraMap A₀ A)`. -/
theorem induced_comp_algebraMap {A₀ : Type u₀} {B₀ : Type v₀} {A : Type u} {B : Type v}
    [CommRing A₀] [CommRing B₀] [CommRing A] [CommRing B]
    [Algebra A₀ A] [Algebra A₀ B₀] [Algebra A B]
    (e : A ⊗[A₀] B₀ ≃ₐ[A] B) :
    (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)).toRingHom).comp
        (algebraMap A₀ B₀) =
      (algebraMap A B).comp (algebraMap A₀ A) := by
  ext a₀
  change e (1 ⊗ₜ[A₀] algebraMap A₀ B₀ a₀) = algebraMap A B (algebraMap A₀ A a₀)
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.TensorProduct.algebraMap_apply]
  exact e.commutes (algebraMap A₀ A a₀)

/-- Proposition 1 (subalgebra form): for any smooth `A`-algebra `B`, there exist a finite-type
`ℤ`-subalgebra `A₀ ≤ A` and a finite-type `ℤ`-algebra `B₀` which is smooth over `A₀` such that
`A ⊗[A₀] B₀ ≃ₐ[A] B` and the induced homomorphism `B₀ →+* B` is injective. -/
theorem exists_subalgebra_noetherian_reduction (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    ∃ (A₀ : Subalgebra ℤ A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀),
      Algebra.FiniteType ℤ A₀ ∧ Algebra.FiniteType ℤ B₀ ∧
      IsNoetherianRing A₀ ∧ IsNoetherianRing B₀ ∧
      Algebra.Smooth A₀ B₀ ∧ Function.Injective (algebraMap A₀ A) ∧
      ∃ e : A ⊗[A₀] B₀ ≃ₐ[A] B,
        Function.Injective
          (e.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)).toRingHom) := by
  obtain ⟨n, m, f, u, h, ⟨e₀⟩, hw⟩ := exists_smoothThickeningWitness A B
  let A₀ := smoothDescentSubalgebra f u h
  let B₀ := SmoothDescentQuotient f u h
  let e : A ⊗[A₀] B₀ ≃ₐ[A] B := (smoothDescentBaseChangeEquiv f u h).trans e₀
  refine ⟨A₀, B₀, inferInstance, inferInstance,
    finiteType_smoothDescentSubalgebra f u h,
    finiteType_int_smoothDescentQuotient f u h,
    isNoetherianRing_smoothDescentSubalgebra f u h,
    isNoetherianRing_smoothDescentQuotient f u h,
    smooth_smoothDescentQuotient hw,
    algebraMap_smoothDescentSubalgebra_injective f u h,
    e, ?_⟩
  exact injective_induced_of_smooth_of_injective
    (finiteType_smoothDescentSubalgebra f u h)
    (smooth_smoothDescentQuotient hw)
    (algebraMap_smoothDescentSubalgebra_injective f u h) e

/-- Proposition 1 (`arXiv:2305.15409`, algebra formulation): if `B` is a smooth `A`-algebra, then
there exist finite-type `ℤ`-algebras `A₀` and `B₀`, a smooth homomorphism `A₀ → B₀`, and an
injective homomorphism `A₀ → A` such that `A ⊗[A₀] B₀ ≃ₐ[A] B` and the induced homomorphism
`B₀ →+* B` is injective. -/
theorem exists_noetherian_reduction (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    ∃ (A₀ : Type u) (B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀)
      (_ : Algebra A₀ A) (_ : Algebra A₀ B₀),
      Algebra.FiniteType ℤ A₀ ∧ Algebra.FiniteType ℤ B₀ ∧
      Algebra.Smooth A₀ B₀ ∧ Function.Injective (algebraMap A₀ A) ∧
      ∃ e : A ⊗[A₀] B₀ ≃ₐ[A] B,
        Function.Injective
          (e.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)).toRingHom) := by
  obtain ⟨A₀, B₀, _, _, hA₀, hB₀, _, _, hsm₀, hinjA, e, hinjB⟩ :=
    exists_subalgebra_noetherian_reduction A B
  exact ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance,
    hA₀, hB₀, hsm₀, hinjA, e, hinjB⟩

/-- Proposition 1 (`arXiv:2305.15409`, ring-homomorphism formulation): if `φ : A →+* B` is smooth,
then there exist finite-type `ℤ`-algebras `A₀` and `B₀`, an injective ring homomorphism
`A₀ →+* A`, a smooth ring homomorphism `A₀ →+* B₀`, and an injective induced homomorphism
`B₀ →+* B` identifying `B` with the base change `A ⊗[A₀] B₀`. -/
theorem ringHom_exists_noetherian_reduction {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] {φ : A →+* B} (hφ : φ.Smooth) :
    let _ : Algebra A B := φ.toAlgebra
    ∃ (A₀ : Type u) (B₀ : Type u) (_ : CommRing A₀) (_ : CommRing B₀)
      (_ : Algebra A₀ A) (_ : Algebra A₀ B₀),
      (Int.castRingHom A₀).FiniteType ∧ (Int.castRingHom B₀).FiniteType ∧
      (algebraMap A₀ B₀).Smooth ∧ Function.Injective (algebraMap A₀ A) ∧
      ∃ e : A ⊗[A₀] B₀ ≃ₐ[A] B,
        Function.Injective
          (e.toRingHom.comp
            (Algebra.TensorProduct.includeRight (R := A₀) (A := A) (B := B₀)).toRingHom) := by
  algebraize [φ]
  obtain ⟨A₀, B₀, _, _, _, _, hA₀, hB₀, hsm₀, hinjA, e, hinjB⟩ :=
    exists_noetherian_reduction A B
  refine ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_, hinjA,
    e, hinjB⟩
  · rwa [← algebraMap_int_eq A₀, RingHom.finiteType_algebraMap]
  · rwa [← algebraMap_int_eq B₀, RingHom.finiteType_algebraMap]
  · exact RingHom.smooth_algebraMap.mpr hsm₀

/-- Corollary 2 (`arXiv:2305.15409`, algebra formulation): any smooth `A`-algebra `B` is flat over
`A`, proved by reducing to a smooth homomorphism of Noetherian rings via Proposition 1, applying
Conde-Lago's theorem in the Noetherian case, and base-changing flatness. -/
theorem flat_of_smooth (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.Smooth A B] :
    Module.Flat A B := by
  obtain ⟨A₀, B₀, _, _, _, _, hA₀, _, hsm₀, _, e, _⟩ :=
    exists_noetherian_reduction A B
  have hnoeth : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing ℤ A₀
  have hflat₀ : Module.Flat A₀ B₀ :=
    @Algebra.Smooth.flat_of_isNoetherianRing A₀ B₀ _ _ _ hnoeth hsm₀
  have hflatBC : Module.Flat A (A ⊗[A₀] B₀) := flat_tensor_baseChange hflat₀
  exact @Module.Flat.of_linearEquiv A (A ⊗[A₀] B₀) B _ _ _ _ _ hflatBC e.toLinearEquiv.symm

/-- Corollary 2 (`arXiv:2305.15409`, ring-homomorphism formulation): any smooth ring homomorphism
`φ : A →+* B` is flat. -/
theorem ringHom_flat_of_smooth {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] {φ : A →+* B} (hφ : φ.Smooth) :
    φ.Flat := by
  algebraize [φ]
  exact flat_of_smooth A B

end Papers.arxiv_2305_15409
