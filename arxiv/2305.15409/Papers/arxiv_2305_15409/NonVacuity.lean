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

public import Papers.arxiv_2305_15409.NoetherianReduction

/-!
# Non-Noetherian Intended-Domain Instantiation

This module verifies that the hypotheses of Proposition 1 (`exists_noetherian_reduction`) and
Corollary 2 (`flat_of_smooth`) are jointly inhabited over a genuinely non-Noetherian base ring.
Specifically, over the non-Noetherian polynomial ring `A = MvPolynomial ℕ ℤ`, the hyperbola
cylinder `B = A[X₀, X₁] ⧸ ((T₀ + 1) * X₀ - 1)` satisfies `IsSmoothThickeningWitness` and
`Algebra.Smooth A B`, while its descended coefficient subalgebra `A₀ ≤ A` is Noetherian and
strictly smaller than `A` (excluding `T₁ = MvPolynomial.X 1`), and `B₀ → B` is injective.

## Main declarations

* `Papers.arxiv_2305_15409.not_isNoetherianRing_mvPolynomial_nat_int`:
  `MvPolynomial ℕ ℤ` is not a Noetherian ring.
* `Papers.arxiv_2305_15409.hyperbolaRel`,
  `Papers.arxiv_2305_15409.hyperbolaLinearCoeff`,
  `Papers.arxiv_2305_15409.hyperbolaQuadCoeff`: explicit presentation and thickening data
  for the hyperbola cylinder over `MvPolynomial ℕ ℤ`.
* `Papers.arxiv_2305_15409.isSmoothThickeningWitness_hyperbola`,
  `Papers.arxiv_2305_15409.smooth_hyperbolaQuotient`: the hyperbola cylinder is smooth over
  the non-Noetherian base ring `MvPolynomial ℕ ℤ`.
* `Papers.arxiv_2305_15409.coe_smoothDescentSubalgebra_hyperbola_ne_univ`: the descended
  Noetherian subalgebra `A₀` is a proper subring of `MvPolynomial ℕ ℤ`.

## Source correspondence

* Intended-domain non-vacuity verification for Proposition 1 and Corollary 2 of
  Nitin Nitsure, *Smooth homomorphisms admit noetherian reductions*, `arXiv:2305.15409`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15409

open MvPolynomial

/-- The polynomial ring `MvPolynomial ℕ ℤ` in countably infinitely many variables over `ℤ` is not
Noetherian. -/
theorem not_isNoetherianRing_mvPolynomial_nat_int : ¬ IsNoetherianRing (MvPolynomial ℕ ℤ) := by
  intro hnoeth
  have hfg : (Ideal.span (Set.range (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ))).FG :=
    Ideal.fg_of_isNoetherianRing _
  obtain ⟨s, hs_sub, hs_eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have hpre : ((MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ) ⁻¹' (s : Set (MvPolynomial ℕ ℤ))).Finite :=
    s.finite_toSet.preimage MvPolynomial.X_injective.injOn
  obtain ⟨k, -, hk⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hpre
  let φ : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval fun i ↦ if i = k then 1 else 0
  have hle : Ideal.span (s : Set (MvPolynomial ℕ ℤ)) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    intro p hp
    obtain ⟨i, rfl⟩ := hs_sub hp
    have hik : i ≠ k := fun h ↦ hk (h ▸ hp)
    simp [RingHom.mem_ker, φ, hik]
  have hxk : (MvPolynomial.X k : MvPolynomial ℕ ℤ) ∈ Ideal.span (s : Set (MvPolynomial ℕ ℤ)) :=
    (SetLike.ext_iff.mp hs_eq (MvPolynomial.X k)).mp (Ideal.subset_span ⟨k, rfl⟩)
  have hmem : (MvPolynomial.X k : MvPolynomial ℕ ℤ) ∈ RingHom.ker φ := hle hxk
  rw [RingHom.mem_ker] at hmem
  simp [φ] at hmem

/-- Relation polynomial `(T₀ + 1) * X₀ - 1` in `MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ)` defining a
relative-dimension-`1` hyperbola cylinder over the non-Noetherian base `MvPolynomial ℕ ℤ`. -/
noncomputable def hyperbolaRel : Fin 1 → MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) :=
  fun _ ↦ MvPolynomial.C (MvPolynomial.X 0 + 1) * MvPolynomial.X 0 - 1

lemma hyperbolaRel_def :
    hyperbolaRel = fun _ ↦ MvPolynomial.C (MvPolynomial.X 0 + 1) * MvPolynomial.X 0 - 1 :=
  (rfl)

@[simp, grind =]
lemma hyperbolaRel_apply (j : Fin 1) :
    hyperbolaRel j = MvPolynomial.C (MvPolynomial.X 0 + 1) * MvPolynomial.X 0 - 1 :=
  (rfl)

/-- Linear lift coefficient family `u_{0,0} = -X₀`, `u_{1,0} = 0` for `hyperbolaRel`. -/
noncomputable def hyperbolaLinearCoeff :
    Fin 2 → Fin 1 → MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) :=
  fun i _ ↦ if i = 0 then -MvPolynomial.X 0 else 0

lemma hyperbolaLinearCoeff_def :
    hyperbolaLinearCoeff = fun i _ ↦ if i = 0 then -MvPolynomial.X 0 else 0 :=
  (rfl)

@[simp, grind =]
lemma hyperbolaLinearCoeff_apply (i : Fin 2) (j : Fin 1) :
    hyperbolaLinearCoeff i j = if i = 0 then -MvPolynomial.X 0 else 0 :=
  (rfl)

/-- Constant quadratic relation coefficient `-1` for `hyperbolaRel`. -/
noncomputable def hyperbolaQuadCoeff :
    Fin 1 → Fin 1 → Fin 1 → MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) :=
  fun _ _ _ ↦ -1

lemma hyperbolaQuadCoeff_def :
    hyperbolaQuadCoeff = fun _ _ _ ↦ -1 :=
  (rfl)

@[simp, grind =]
lemma hyperbolaQuadCoeff_apply (j k l : Fin 1) :
    hyperbolaQuadCoeff j k l = -1 :=
  (rfl)

/-- The triple `(hyperbolaRel, hyperbolaLinearCoeff, hyperbolaQuadCoeff)` satisfies the quadratic
thickening identity `IsSmoothThickeningWitness` over `MvPolynomial ℕ ℤ`. -/
theorem isSmoothThickeningWitness_hyperbola :
    IsSmoothThickeningWitness hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff := by
  rw [isSmoothThickeningWitness_iff]
  intro j
  simp only [hyperbolaRel_apply, map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq,
    aeval_X, smoothDescentOffset_def, Fin.sum_univ_one, hyperbolaLinearCoeff_apply,
    ↓reduceIte, map_one, hyperbolaQuadCoeff_apply]
  ring

/-- The hyperbola cylinder quotient over the non-Noetherian ring `MvPolynomial ℕ ℤ` is
smooth. -/
theorem smooth_hyperbolaQuotient :
    Algebra.Smooth (MvPolynomial ℕ ℤ)
      (MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) ⧸ Ideal.span (Set.range hyperbolaRel)) := by
  let I : Ideal (MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ)) := Ideal.span (Set.range hyperbolaRel)
  let σ : MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) →ₐ[MvPolynomial ℕ ℤ]
      MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) :=
    MvPolynomial.aeval fun i ↦
      MvPolynomial.X i + smoothDescentOffset hyperbolaLinearCoeff hyperbolaRel i
  have hle : I ≤ (I ^ 2).comap σ.toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    change σ (hyperbolaRel j) ∈ I ^ 2
    have heq := (isSmoothThickeningWitness_iff _ _ _).mp isSmoothThickeningWitness_hyperbola j
    change σ (hyperbolaRel j) = _ at heq
    rw [heq, pow_two]
    refine Ideal.sum_mem _ fun k _ ↦ Ideal.sum_mem _ fun l _ ↦ ?_
    exact Ideal.mul_mem_mul
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      (Ideal.subset_span ⟨l, rfl⟩)
  let sec : (MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) ⧸ I) →ₐ[MvPolynomial ℕ ℤ]
      MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) ⧸ I ^ 2 :=
    Ideal.quotientMapₐ (I ^ 2) σ hle
  have hsq : I ^ 2 = RingHom.ker (Ideal.Quotient.mkₐ (MvPolynomial ℕ ℤ) I).toRingHom ^ 2 :=
    congrArg (· ^ 2) (by ext x; simp)
  have hsplit :
      (Ideal.Quotient.mkₐ (MvPolynomial ℕ ℤ) I).kerSquareLift.comp
          ((Ideal.quotientEquivAlgOfEq (MvPolynomial ℕ ℤ) hsq).toAlgHom.comp sec) =
        AlgHom.id (MvPolynomial ℕ ℤ)
          (MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) ⧸ I) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    change (Ideal.Quotient.mkₐ (MvPolynomial ℕ ℤ) I).kerSquareLift
        ((Ideal.quotientEquivAlgOfEq (MvPolynomial ℕ ℤ) hsq)
          (Ideal.Quotient.mk (I ^ 2) (σ (MvPolynomial.X i)))) =
      Ideal.Quotient.mk I (MvPolynomial.X i)
    simp only [Ideal.quotientEquivAlgOfEq_mk, AlgHom.kerSquareLift_mk, Ideal.Quotient.mkₐ_eq_mk,
      σ, aeval_X, map_add]
    have hmem : smoothDescentOffset hyperbolaLinearCoeff hyperbolaRel i ∈ I :=
      smoothDescentOffset_mem_span hyperbolaLinearCoeff hyperbolaRel i
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, add_zero]
  refine ⟨Algebra.FormallySmooth.of_split (Ideal.Quotient.mkₐ _ I) _ hsplit, ?_⟩
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range hyperbolaRel))

/-- The descended quotient algebra of `(hyperbolaRel, hyperbolaLinearCoeff, hyperbolaQuadCoeff)` is
smooth over its coefficient subalgebra. -/
theorem smooth_smoothDescentQuotient_hyperbola :
    Algebra.Smooth
      (smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff)
      (SmoothDescentQuotient hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff) :=
  smooth_smoothDescentQuotient isSmoothThickeningWitness_hyperbola

/-- The descended coefficient subalgebra of
`(hyperbolaRel, hyperbolaLinearCoeff, hyperbolaQuadCoeff)` is a Noetherian ring. -/
theorem isNoetherianRing_smoothDescentSubalgebra_hyperbola :
    IsNoetherianRing
      (smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff) :=
  isNoetherianRing_smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff

/-- The descended map `smoothDescentToQuotient` on the hyperbola cylinder is injective. -/
theorem smoothDescentToQuotient_hyperbola_injective :
    Function.Injective
      (smoothDescentToQuotient hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff) :=
  smoothDescentToQuotient_injective isSmoothThickeningWitness_hyperbola

/-- By Corollary 2 (`flat_of_smooth`), the hyperbola cylinder is flat over the non-Noetherian base
`MvPolynomial ℕ ℤ`. -/
theorem flat_hyperbolaQuotient :
    Module.Flat (MvPolynomial ℕ ℤ)
      (MvPolynomial (Fin 2) (MvPolynomial ℕ ℤ) ⧸ Ideal.span (Set.range hyperbolaRel)) :=
  have := smooth_hyperbolaQuotient
  flat_of_smooth _ _

/-- The unused variable `X 1` in `MvPolynomial ℕ ℤ` does not belong to the descended coefficient
subalgebra of `(hyperbolaRel, hyperbolaLinearCoeff, hyperbolaQuadCoeff)`. -/
theorem X_one_notMem_smoothDescentSubalgebra_hyperbola :
    (MvPolynomial.X 1 : MvPolynomial ℕ ℤ) ∉
      smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff := by
  let ψ₀ : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval fun _ ↦ 0
  let ψ₁ : MvPolynomial ℕ ℤ →+* ℤ := MvPolynomial.eval fun i ↦ if i = 1 then 1 else 0
  intro hx
  rw [smoothDescentSubalgebra_def] at hx
  have heq : ψ₀ (MvPolynomial.X 1) = ψ₁ (MvPolynomial.X 1) := by
    refine Algebra.adjoin_induction (fun a ha ↦ ?_) (fun z ↦ by simp)
      (fun x y _ _ ihx ihy ↦ by rw [map_add, map_add, ihx, ihy])
      (fun x y _ _ ihx ihy ↦ by rw [map_mul, map_mul, ihx, ihy]) hx
    rw [mem_smoothDescentCoeffSet] at ha
    rcases ha with ⟨j, d, rfl, -⟩ | ⟨i, j, d, rfl, -⟩ | ⟨j, k, l, d, rfl, -⟩
    · have hmap : MvPolynomial.map ψ₀ (hyperbolaRel j) =
          MvPolynomial.map ψ₁ (hyperbolaRel j) := by
        simp [hyperbolaRel_apply, ψ₀, ψ₁]
      simpa only [coeff_map] using congrArg (fun p ↦ p.coeff d) hmap
    · have hmap : MvPolynomial.map ψ₀ (hyperbolaLinearCoeff i j) =
          MvPolynomial.map ψ₁ (hyperbolaLinearCoeff i j) := by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp [hyperbolaLinearCoeff_apply, ψ₀, ψ₁]
      simpa only [coeff_map] using congrArg (fun p ↦ p.coeff d) hmap
    · have hmap : MvPolynomial.map ψ₀ (hyperbolaQuadCoeff j k l) =
          MvPolynomial.map ψ₁ (hyperbolaQuadCoeff j k l) := by
        simp [hyperbolaQuadCoeff_apply, ψ₀, ψ₁]
      simpa only [coeff_map] using congrArg (fun p ↦ p.coeff d) hmap
  simp [ψ₀, ψ₁] at heq

/-- The descended coefficient subalgebra of
`(hyperbolaRel, hyperbolaLinearCoeff, hyperbolaQuadCoeff)` is a proper subalgebra of
`MvPolynomial ℕ ℤ`. -/
theorem coe_smoothDescentSubalgebra_hyperbola_ne_univ :
    (smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff :
      Set (MvPolynomial ℕ ℤ)) ≠ Set.univ := by
  intro huniv
  have hmem :
      (MvPolynomial.X 1 : MvPolynomial ℕ ℤ) ∈
        (smoothDescentSubalgebra hyperbolaRel hyperbolaLinearCoeff hyperbolaQuadCoeff :
          Set (MvPolynomial ℕ ℤ)) :=
    huniv ▸ Set.mem_univ _
  exact X_one_notMem_smoothDescentSubalgebra_hyperbola hmem

end Papers.arxiv_2305_15409
