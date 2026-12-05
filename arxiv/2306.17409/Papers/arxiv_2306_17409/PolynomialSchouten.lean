module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17409.CoboundaryCohomology
public import Papers.arxiv_2306_17409.PolynomialMultivector
public import PaperLib.Algebra.TransposedPoisson.SchoutenRinehart
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Polynomial Schouten–Nijenhuis Bracket and Homogeneous Poisson Coboundary Complexes

This module formalizes the polynomial Schouten–Nijenhuis superalgebra, homogeneous Poisson
bivector coboundary operators, and bi-degree slice invariants up to
Remark 4.3 of Section 4.1 of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **Polynomial Schouten–Nijenhuis bracket via Lie–Rinehart transport**: identifies
   `PolyMultivector R n` as an `MvPolynomial (Fin n) R`-algebra with the exterior algebra of the
   coordinate-derivation transformation Lie–Rinehart algebra and transports
   `LieRinehartAlgebra.schoutenRinehartBracket` to `polySchoutenBracket R n`, establishing both
   `TauCeti.IsGerstenhaberAlgebra (polyMultivectorGrading R n)` and the shifted Lie superalgebra
   structure `TauCeti.IsGradedLieAlgebra (fun i ↦ polyMultivectorGrading R n (i + 1)) 0`.
2. **Generator, exterior-basis, and bivector evaluation formulas**: proves `@[simp]` evaluation
   identities on polynomial scalars, `1`-vectors, coordinate exterior-basis elements, and pure
   polynomial bivectors `f ⊗ₜ (yₐ * y_b)` paired against `g ⊗ₜ U`.
3. **Bi-degree shift and slice invariants**: proves the general bi-degree
   shift `[C^r_k, C^s_l]_S ⊂ C^{r+s-1}_{k+l-1}` across all `k, r, l, s : ℕ` (including `m = 0`),
   deduces `d_π(C^m_k) ⊂ C^{m+1}_{h+k-1}` and `d_π ∘ₗ d_π = 0` for `π ∈ C^2_h` with
   `[π, π]_S = 0`, and establishes invariance of the `m + k = N` slice for `h = 0` and the
   `m - k = D` slice for `h = 2`.

## Main declarations

- `Papers.arxiv_2306_17409.polySchoutenBracket`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_isGerstenhaberAlgebra`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_isGradedLieAlgebra`.
- `Papers.arxiv_2306_17409.polySchoutenBracket_tmul_one_tmul_one`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_one_tmul_ι_tmul_one`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_tmul_ι_tmul_one`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_one_tmul_ι_one_tmul_ι`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_one_tmul_one_tmul`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_one_tmul_basis_tmul_one`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_tmul_bivector_tmul`,
  `Papers.arxiv_2306_17409.polySchoutenBracket_tmul_bivector_tmul_basis`.
- `Papers.arxiv_2306_17409.polySchoutenBracket_mapsTo_int`,
  `Papers.arxiv_2306_17409.polyCoboundary_mapsTo_int`,
  `Papers.arxiv_2306_17409.polyCoboundary_mapsTo`,
  `Papers.arxiv_2306_17409.polyCoboundary_comp_self`,
  `Papers.arxiv_2306_17409.polyPoissonCoboundary_mapsTo_and_comp_self`.
- `Papers.arxiv_2306_17409.polyMultivectorSumSlice`,
  `Papers.arxiv_2306_17409.polyCoboundary_mem_sumSlice`,
  `Papers.arxiv_2306_17409.polyMultivectorDiffSlice`,
  `Papers.arxiv_2306_17409.polyCoboundary_mem_diffSlice`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 4.1 (`lines 2218–2224`): `polySchoutenBracket`,
    `polySchoutenBracket_isGerstenhaberAlgebra`, `polySchoutenBracket_isGradedLieAlgebra`.
  - Section 4.1 Proposition (`lines 2263–2270`, ):
    `polyCoboundary_mapsTo_int`, `polyCoboundary_mapsTo`, `polyCoboundary_comp_self`,
    `polyPoissonCoboundary_mapsTo_and_comp_self`.
  - Section 4.1 Remark (`lines 2271–2276`): `polyMultivectorSumSlice`,
    `polyCoboundary_mapsTo_int_sum_eq`, `polyCoboundary_mem_sumSlice`,
    `polyMultivectorDiffSlice`, `polyCoboundary_mapsTo_int_diff_eq`,
    `polyCoboundary_mem_diffSlice`.
  - Section 4.1 bivector expansion (`lines 2318–2334`):
    `polySchoutenBracket_tmul_bivector_tmul`, `polySchoutenBracket_tmul_bivector_tmul_basis`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum TensorProduct LieRinehartAlgebra ExteriorAlgebra

namespace Papers.arxiv_2306_17409

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Transformation Lie–Rinehart transport and `polySchoutenBracket` -/

private structure CoordVect (R : Type*) (n : ℕ) where
  toFun : Fin n → R

@[ext]
private lemma CoordVect.ext {R : Type*} {n : ℕ} {v w : CoordVect R n}
    (h : v.toFun = w.toFun) : v = w := by
  cases v
  cases w
  simp_all

private def coordVectEquiv (R : Type*) (n : ℕ) : CoordVect R n ≃ (Fin n → R) where
  toFun v := v.toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupCoordVect (R : Type*) (n : ℕ) [CommRing R] :
    AddCommGroup (CoordVect R n) :=
  (coordVectEquiv R n).addCommGroup

private instance instModuleCoordVect (R : Type*) (n : ℕ) [CommRing R] :
    Module R (CoordVect R n) :=
  AddEquiv.module R ⟨coordVectEquiv R n, fun _ _ ↦ rfl⟩

private instance instLieRingCoordVect (R : Type*) (n : ℕ) [CommRing R] :
    LieRing (CoordVect R n) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

private instance instLieAlgebraCoordVect (R : Type*) (n : ℕ) [CommRing R] :
    LieAlgebra R (CoordVect R n) where
  lie_smul _ _ _ := (smul_zero _).symm

private def coordVectLinearEquiv (R : Type*) (n : ℕ) [CommRing R] :
    CoordVect R n ≃ₗ[R] (Fin n → R) where
  toFun v := v.toFun
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma sum_smul_derivation_apply {R S A ι : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Semiring S] [Module S A] [SMulCommClass R S A] [SMulCommClass S A A]
    (s : Finset ι) (c : ι → S) (D : ι → Derivation R A A) (f : A) :
    (∑ i ∈ s, c i • D i) f = ∑ i ∈ s, c i • D i f := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_apply, smul_apply, ih]

private noncomputable def coordDerivAction (R : Type*) (n : ℕ) [CommRing R] :
    CoordVect R n →ₗ⁅R⁆ Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) where
  toFun v := ∑ i : Fin n, v.toFun i • MvPolynomial.pderiv i
  map_add' v w := Derivation.ext fun f ↦ by
    rw [add_apply, sum_smul_derivation_apply, sum_smul_derivation_apply,
      sum_smul_derivation_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_smul (v.toFun i) (w.toFun i) _
  map_smul' r v := Derivation.ext fun f ↦ by
    rw [RingHom.id_apply, smul_apply, sum_smul_derivation_apply,
      sum_smul_derivation_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (v.toFun i) _
  map_lie' {v w} := Derivation.ext fun f ↦ by
    have h0 : (⁅v, w⁆ : CoordVect R n).toFun = 0 := rfl
    rw [h0, Derivation.commutator_apply]
    simp_rw [sum_smul_derivation_apply]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_sum, Derivation.map_smul,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine (sub_eq_zero.mpr <| Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_).symm
    rw [MvPolynomial.pderiv_comm i j f, mul_comm]

private def actionTensorEquiv (A : Type*) {R g : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing g] [LieAlgebra R g] (α : g →ₗ⁅R⁆ Derivation R A A) :
    (A ⊗[R] g) ≃ₗ[A] LieRinehartAlgebra.Action A α where
  toFun t := ⟨t⟩
  invFun u := u.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def polyActionEquiv (R : Type*) (n : ℕ) [CommRing R] :
    (MvPolynomial (Fin n) R ⊗[R] (Fin n → R)) ≃ₗ[MvPolynomial (Fin n) R]
      LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n) :=
  let e₀ := TensorProduct.congr (LinearEquiv.refl R (MvPolynomial (Fin n) R))
    (coordVectLinearEquiv R n).symm
  { toFun := fun t ↦ actionTensorEquiv _ _ (e₀ t)
    invFun := fun u ↦ e₀.symm ((actionTensorEquiv _ _).symm u)
    left_inv := fun t ↦ by simp
    right_inv := fun u ↦ by simp
    map_add' := fun x y ↦ by simp
    map_smul' := fun f x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul g v =>
        have he0 : e₀ (f • (g ⊗ₜ[R] v)) = f • e₀ (g ⊗ₜ[R] v) := by
          simp [e₀, TensorProduct.smul_tmul']
        rw [he0, LinearEquiv.map_smul, RingHom.id_apply]
      | add a b ha hb =>
        simp only [smul_add, map_add, ha, hb] }

private lemma exteriorAlgebra_map_ι {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (m : M) :
    ExteriorAlgebra.map f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
  simp

private noncomputable def polyMultivectorAlgEquivA (R : Type*) (n : ℕ) [CommRing R] :
    PolyMultivector R n ≃ₐ[MvPolynomial (Fin n) R]
      ExteriorAlgebra (MvPolynomial (Fin n) R)
        (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) :=
  let eMap : ExteriorAlgebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R ⊗[R] (Fin n → R))
      ≃ₐ[MvPolynomial (Fin n) R]
      ExteriorAlgebra (MvPolynomial (Fin n) R)
        (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) :=
    AlgEquiv.ofAlgHom
      (ExteriorAlgebra.map (polyActionEquiv R n).toLinearMap)
      (ExteriorAlgebra.map (polyActionEquiv R n).symm.toLinearMap)
      (by
        apply ExteriorAlgebra.hom_ext
        ext t
        simp)
      (by
        apply ExteriorAlgebra.hom_ext
        ext t
        simp)
  (ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (MvPolynomial (Fin n) R)).trans eMap

private noncomputable def polyMultivectorAlgEquiv (R : Type*) (n : ℕ) [CommRing R] :
    PolyMultivector R n ≃ₐ[R]
      ExteriorAlgebra (MvPolynomial (Fin n) R)
        (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) :=
  (polyMultivectorAlgEquivA R n).restrictScalars R

private lemma polyMultivectorAlgEquiv_one_tmul_ι (R : Type*) (n : ℕ) [CommRing R]
    (v : Fin n → R) :
    polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) =
      ExteriorAlgebra.ι (MvPolynomial (Fin n) R) (polyActionEquiv R n (1 ⊗ₜ[R] v)) := by
  change ExteriorAlgebra.map (polyActionEquiv R n).toLinearMap
    (ExteriorAlgebra.baseChangeEquiv R (Fin n → R) (MvPolynomial (Fin n) R)
      (1 ⊗ₜ[R] ExteriorAlgebra.ι R v)) = _
  rw [ExteriorAlgebra.baseChangeEquiv_apply, exteriorAlgebra_map_ι]
  rfl

/-- Polynomial Schouten–Nijenhuis bracket `[·, ·]_S` on `PolyMultivector R n`. -/
noncomputable def polySchoutenBracket (R : Type*) (n : ℕ) [CommRing R] :
    PolyMultivector R n →ₗ[R] PolyMultivector R n →ₗ[R] PolyMultivector R n :=
  let e := polyMultivectorAlgEquiv R n
  let B := LieRinehartAlgebra.schoutenRinehartBracket R (MvPolynomial (Fin n) R)
    (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))
  LinearMap.mk₂ R
    (fun U V ↦ e.symm (B (e U) (e V)))
    (fun U₁ U₂ V ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r U V ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun U V₁ V₂ ↦ by simp only [map_add])
    (fun r U V ↦ by simp only [map_smul])

/-! ### 2. Gerstenhaber algebra, Lie superalgebra, and evaluation formulas -/

private lemma one_mem_exteriorPower_zero {R : Type*} {n : ℕ} [CommRing R] :
    (1 : ExteriorAlgebra R (Fin n → R)) ∈ ⋀[R]^0 (Fin n → R) :=
  SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[R]^i (Fin n → R))

private lemma polyMultivectorAlgEquiv_mem_of_mem {R : Type*} {n : ℕ} [CommRing R]
    {p : ℤ} {U : PolyMultivector R n} (hU : U ∈ polyMultivectorGrading R n p) :
    polyMultivectorAlgEquiv R n U ∈
      TauCeti.exteriorIntGradingR R (MvPolynomial (Fin n) R)
        (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) p := by
  let A := MvPolynomial (Fin n) R
  let L := LieRinehartAlgebra.Action A (coordDerivAction R n)
  rcases lt_or_ge p 0 with hp | hp
  · rw [polyMultivectorGrading_of_neg R n hp, Submodule.mem_bot] at hU
    simp [hU]
  · lift p to ℕ using hp
    rw [polyMultivectorGrading_def] at hU
    rcases hU with ⟨t, rfl⟩
    have hmulti : ∀ (m : ℕ) (v : Fin m → (Fin n → R)),
        polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ιMulti R m v) ∈
          TauCeti.exteriorIntGradingR R A L m := by
      intro m
      induction m with
      | zero =>
        intro v
        have h1 : (1 : A) ⊗ₜ[R] ExteriorAlgebra.ιMulti R 0 v = 1 := by
          simp [ExteriorAlgebra.ιMulti_zero_apply, Algebra.TensorProduct.one_def]
        rw [h1, map_one]
        exact SetLike.one_mem_graded (TauCeti.exteriorIntGradingR R A L)
      | succ m ih =>
        intro v
        have hsplit : (1 : A) ⊗ₜ[R] ExteriorAlgebra.ιMulti R (m + 1) v =
            (1 ⊗ₜ[R] ExteriorAlgebra.ι R (v 0)) *
              (1 ⊗ₜ[R] ExteriorAlgebra.ιMulti R m (Matrix.vecTail v)) := by
          simp [ExteriorAlgebra.ιMulti_succ_apply, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hsplit, map_mul]
        have hι1 : polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R (v 0)) ∈
            TauCeti.exteriorIntGradingR R A L ((1 : ℕ) : ℤ) := by
          rw [polyMultivectorAlgEquiv_one_tmul_ι, TauCeti.mem_exteriorIntGradingR_iff,
            TauCeti.ExteriorAlgebra.integerGrading_natCast]
          exact TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _
        have hm := SetLike.mul_mem_graded hι1 (ih (Matrix.vecTail v))
        rwa [show ((1 : ℕ) : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by omega] at hm
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hx hy
    | tmul f u =>
      rcases u with ⟨u₀, hu₀⟩
      have hu : u₀ ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R p)) := by
        rw [_root_.exteriorPower.ιMulti_span_fixedDegree]
        simpa [TauCeti.ExteriorAlgebra.integerGrading_natCast] using hu₀
      change polyMultivectorAlgEquiv R n (f ⊗ₜ[R] u₀) ∈ _
      have hsplit : f ⊗ₜ[R] u₀ = (f ⊗ₜ[R] 1) * (1 ⊗ₜ[R] u₀) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsplit, map_mul]
      have hf : polyMultivectorAlgEquiv R n (f ⊗ₜ[R] 1) ∈
          TauCeti.exteriorIntGradingR R A L ((0 : ℕ) : ℤ) := by
        rw [show polyMultivectorAlgEquiv R n (f ⊗ₜ[R] 1) = algebraMap A _ f from
          (polyMultivectorAlgEquivA R n).commutes f,
          TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast,
          _root_.ExteriorAlgebra.exteriorPower, pow_zero]
        exact Submodule.mem_one.mpr ⟨f, rfl⟩
      have hu' : polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] u₀) ∈
          TauCeti.exteriorIntGradingR R A L p := by
        clear hu₀ hsplit
        induction hu using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨v, rfl⟩ := hy
          exact hmulti p v
        | zero => simp
        | add x y _ _ hx hy =>
          rw [TensorProduct.tmul_add, map_add]
          exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          rw [TensorProduct.tmul_smul, map_smul]
          exact Submodule.smul_mem _ r hx
      simpa using SetLike.mul_mem_graded hf hu'

private lemma polyMultivectorAlgEquiv_symm_mem_of_mem {R : Type*} {n : ℕ} [CommRing R]
    {p : ℤ} {x : ExteriorAlgebra (MvPolynomial (Fin n) R)
      (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))}
    (hx : x ∈ TauCeti.exteriorIntGradingR R (MvPolynomial (Fin n) R)
      (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) p) :
    (polyMultivectorAlgEquiv R n).symm x ∈ polyMultivectorGrading R n p := by
  let A := MvPolynomial (Fin n) R
  let L := LieRinehartAlgebra.Action A (coordDerivAction R n)
  rcases lt_or_ge p 0 with hp | hp
  · rw [TauCeti.exteriorIntGradingR_of_neg hp, Submodule.mem_bot] at hx
    simp [hx]
  · lift p to ℕ using hp
    rw [TauCeti.mem_exteriorIntGradingR_iff, TauCeti.ExteriorAlgebra.integerGrading_natCast,
      ← _root_.exteriorPower.ιMulti_span_fixedDegree] at hx
    have hι : ∀ u : L,
        (polyMultivectorAlgEquiv R n).symm (ExteriorAlgebra.ι A u) ∈
          polyMultivectorGrading R n 1 := by
      intro u
      have hu : (polyMultivectorAlgEquiv R n).symm (ExteriorAlgebra.ι A u) =
          (ExteriorAlgebra.baseChangeEquiv R (Fin n → R) A).symm
            (ExteriorAlgebra.ι A ((polyActionEquiv R n).symm u)) := by
        change (ExteriorAlgebra.baseChangeEquiv R (Fin n → R) A).symm
          (ExteriorAlgebra.map (polyActionEquiv R n).symm.toLinearMap
            (ExteriorAlgebra.ι A u)) = _
        rw [exteriorAlgebra_map_ι]
        rfl
      rw [hu]
      induction ((polyActionEquiv R n).symm u) using TensorProduct.inductionOn with
      | add a b ha hb =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ ha hb
      | tmul f v =>
        rw [ExteriorAlgebra.baseChangeEquiv_symm_apply]
        exact tmul_mem_polyMultivectorGrading f
          (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one v)
    have hmulti : ∀ (m : ℕ) (v : Fin m → L),
        (polyMultivectorAlgEquiv R n).symm (ExteriorAlgebra.ιMulti A m v) ∈
          polyMultivectorGrading R n m := by
      intro m
      induction m with
      | zero =>
        intro v
        simp only [ExteriorAlgebra.ιMulti_zero_apply, map_one]
        exact SetLike.one_mem_graded (polyMultivectorGrading R n)
      | succ m ih =>
        intro v
        rw [ExteriorAlgebra.ιMulti_succ_apply, map_mul]
        have hm := SetLike.mul_mem_graded (hι (v 0)) (ih (Matrix.vecTail v))
        rwa [show (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by omega] at hm
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      exact hmulti p v
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    | smul g y _ hy =>
      have hsmul : (polyMultivectorAlgEquiv R n).symm (g • y) =
          (g ⊗ₜ[R] 1) * (polyMultivectorAlgEquiv R n).symm y := by
        change (polyMultivectorAlgEquivA R n).symm (algebraMap A _ g * y) = _
        rw [map_mul, (polyMultivectorAlgEquivA R n).symm.commutes]
        rfl
      rw [hsmul]
      have hg0 : g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
        tmul_mem_polyMultivectorGrading g one_mem_exteriorPower_zero
      simpa using SetLike.mul_mem_graded hg0 hy

private lemma mem_polyMultivectorGrading_iff {R : Type*} {n : ℕ} [CommRing R]
    {p : ℤ} {U : PolyMultivector R n} :
    U ∈ polyMultivectorGrading R n p ↔
      polyMultivectorAlgEquiv R n U ∈
        TauCeti.exteriorIntGradingR R (MvPolynomial (Fin n) R)
          (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n)) p :=
  ⟨polyMultivectorAlgEquiv_mem_of_mem, fun h ↦ by
    simpa using polyMultivectorAlgEquiv_symm_mem_of_mem h⟩

/-- `PolyMultivector R n` equipped with `polyMultivectorGrading R n` and
`polySchoutenBracket R n` is a Gerstenhaber algebra over `R`. -/
theorem polySchoutenBracket_isGerstenhaberAlgebra (R : Type*) (n : ℕ) [CommRing R] :
    TauCeti.IsGerstenhaberAlgebra (polyMultivectorGrading R n) (polySchoutenBracket R n) := by
  let A := MvPolynomial (Fin n) R
  let L := LieRinehartAlgebra.Action A (coordDerivAction R n)
  let e := polyMultivectorAlgEquiv R n
  let B := LieRinehartAlgebra.schoutenRinehartBracket R A L
  have hG := LieRinehartAlgebra.isGerstenhaberAlgebra_schoutenRinehartBracket R A L
  refine TauCeti.isGerstenhaberAlgebra_iff.mpr ⟨?_, ?_⟩
  · refine TauCeti.isGradedLieAlgebra_iff.mpr ⟨?_, ?_, ?_⟩
    · intro p q U V hU hV
      rw [mem_polyMultivectorGrading_iff] at hU hV ⊢
      have hval : polySchoutenBracket R n U V = e.symm (B (e U) (e V)) := rfl
      rw [hval, e.apply_symm_apply]
      exact hG.bracket_mem hU hV
    · intro p q U V hU hV
      rw [mem_polyMultivectorGrading_iff] at hU hV
      change e.symm (B (e V) (e U)) = -(((p + -1) * (q + -1)).negOnePow • e.symm (B (e U) (e V)))
      rw [hG.skew hU hV, map_neg, map_zsmul_unit]
    · intro p q r U V W hU hV hW
      rw [mem_polyMultivectorGrading_iff] at hU hV hW
      change e.symm (B (e U) (e (e.symm (B (e V) (e W))))) =
        e.symm (B (e (e.symm (B (e U) (e V)))) (e W)) +
          ((p + -1) * (q + -1)).negOnePow • e.symm (B (e V) (e (e.symm (B (e U) (e W)))))
      simp only [e.apply_symm_apply]
      rw [hG.jacobi hU hV hW, map_add, map_zsmul_unit]
  · intro p q U V W hU hV
    rw [mem_polyMultivectorGrading_iff] at hU hV
    rw [sub_eq_add_neg]
    change e.symm (B (e U) (e (V * W))) =
      e.symm (B (e U) (e V)) * W +
        ((p + -1) * q).negOnePow • (V * e.symm (B (e U) (e W)))
    rw [map_mul, hG.leibniz_right (e W) hU hV]
    apply e.injective
    simp only [map_add, map_mul, map_zsmul_unit, e.apply_symm_apply]
    rfl

/-- `PolyMultivector R n` equipped with `polySchoutenBracket R n` is a `ℤ`-graded Lie
superalgebra under the shifted grading `i ↦ polyMultivectorGrading R n (i + 1)`. -/
theorem polySchoutenBracket_isGradedLieAlgebra (R : Type*) (n : ℕ) [CommRing R] :
    TauCeti.IsGradedLieAlgebra (fun i : ℤ ↦ polyMultivectorGrading R n (i + 1)) 0
      (polySchoutenBracket R n) :=
  (isGradedLieAlgebra_shift_one_iff (polyMultivectorGrading R n) (polySchoutenBracket R n)).mpr
    (polySchoutenBracket_isGerstenhaberAlgebra R n).toIsGradedLieAlgebra

/-- Scalar polynomials commute under `polySchoutenBracket`: `[f ⊗ₜ 1, g ⊗ₜ 1]_S = 0`. -/
@[simp, grind =]
theorem polySchoutenBracket_tmul_one_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (f g : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n (f ⊗ₜ[R] 1) (g ⊗ₜ[R] 1) = 0 := by
  change (polyMultivectorAlgEquiv R n).symm
    (LieRinehartAlgebra.schoutenRinehartBracket R (MvPolynomial (Fin n) R)
      (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))
      (polyMultivectorAlgEquivA R n
        (algebraMap (MvPolynomial (Fin n) R) (PolyMultivector R n) f))
      (polyMultivectorAlgEquivA R n
        (algebraMap (MvPolynomial (Fin n) R) (PolyMultivector R n) g))) = 0
  rw [AlgEquiv.commutes, AlgEquiv.commutes,
    LieRinehartAlgebra.schoutenRinehartBracket_algebraMap_algebraMap, map_zero]

/-- Directional derivation formula `[1 ⊗ₜ ι v, g ⊗ₜ 1]_S = (∑ i, v i • pderiv i g) ⊗ₜ 1`. -/
theorem polySchoutenBracket_one_tmul_ι_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (v : Fin n → R) (g : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) (g ⊗ₜ[R] 1) =
      (∑ i : Fin n, v i • MvPolynomial.pderiv i g) ⊗ₜ[R] 1 := by
  have he1 := polyMultivectorAlgEquiv_one_tmul_ι R n v
  have he2 : polyMultivectorAlgEquiv R n (g ⊗ₜ[R] 1) =
      algebraMap (MvPolynomial (Fin n) R) _ g :=
    (polyMultivectorAlgEquivA R n).commutes g
  change (polyMultivectorAlgEquiv R n).symm
    (LieRinehartAlgebra.schoutenRinehartBracket R (MvPolynomial (Fin n) R)
      (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))
      (polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v))
      (polyMultivectorAlgEquiv R n (g ⊗ₜ[R] 1))) = _
  rw [he1, he2, LieRinehartAlgebra.schoutenRinehartBracket_ι_algebraMap]
  have hlie : ⁅polyActionEquiv R n (1 ⊗ₜ[R] v), g⁆ =
      ∑ i : Fin n, v i • MvPolynomial.pderiv i g := by
    have hact : polyActionEquiv R n (1 ⊗ₜ[R] v) =
        LieRinehartAlgebra.Action.tmul (α := coordDerivAction R n) (1 : MvPolynomial (Fin n) R)
          ((coordVectLinearEquiv R n).symm v) := rfl
    rw [hact, LieRinehartAlgebra.Action.lie_apply_tmul, one_mul]
    exact sum_smul_derivation_apply Finset.univ v MvPolynomial.pderiv g
  rw [hlie]
  have hcomm : (algebraMap (MvPolynomial (Fin n) R)
      (ExteriorAlgebra (MvPolynomial (Fin n) R)
        (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))))
      (∑ i : Fin n, v i • MvPolynomial.pderiv i g) =
      polyMultivectorAlgEquiv R n
        ((∑ i : Fin n, v i • MvPolynomial.pderiv i g) ⊗ₜ[R] 1) :=
    ((polyMultivectorAlgEquivA R n).commutes _).symm
  rw [hcomm, AlgEquiv.symm_apply_apply]

/-- Coordinate vector derivation `[1 ⊗ₜ ι (eᵢ), g ⊗ₜ 1]_S = pderiv i g ⊗ₜ 1`. -/
theorem polySchoutenBracket_one_tmul_basisFun_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (i : Fin n) (g : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) (g ⊗ₜ[R] 1) =
      MvPolynomial.pderiv i g ⊗ₜ[R] 1 := by
  rw [polySchoutenBracket_one_tmul_ι_tmul_one]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.basisFun_apply, hji.symm]
  · simp

/-- Polynomial `1`-vector bracket `[f ⊗ₜ ι v, g ⊗ₜ 1]_S = (f * ∑ i, v i • pderiv i g) ⊗ₜ 1`. -/
@[simp, grind =]
theorem polySchoutenBracket_tmul_ι_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (f g : MvPolynomial (Fin n) R) (v : Fin n → R) :
    polySchoutenBracket R n (f ⊗ₜ[R] ExteriorAlgebra.ι R v) (g ⊗ₜ[R] 1) =
      (f * ∑ i : Fin n, v i • MvPolynomial.pderiv i g) ⊗ₜ[R] 1 := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  have hsplit : f ⊗ₜ[R] ExteriorAlgebra.ι R v =
      (f ⊗ₜ[R] 1) * (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hf : f ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
    tmul_mem_polyMultivectorGrading f one_mem_exteriorPower_zero
  have hg : g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
    tmul_mem_polyMultivectorGrading g one_mem_exteriorPower_zero
  have hv : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R v ∈
      polyMultivectorGrading R n 1 :=
    tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one v)
  rw [hsplit, TauCeti.IsGerstenhaberAlgebra.leibniz_left hG hg hf hv,
    polySchoutenBracket_tmul_one_tmul_one, zero_mul, smul_zero, zero_add,
    polySchoutenBracket_one_tmul_ι_tmul_one]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Coordinate `1`-vector bracket `[f ⊗ₜ ι (eᵢ), g ⊗ₜ 1]_S = (f * pderiv i g) ⊗ₜ 1`. -/
theorem polySchoutenBracket_tmul_basisFun_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (f g : MvPolynomial (Fin n) R) (i : Fin n) :
    polySchoutenBracket R n (f ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) (g ⊗ₜ[R] 1) =
      (f * MvPolynomial.pderiv i g) ⊗ₜ[R] 1 := by
  rw [polySchoutenBracket_tmul_ι_tmul_one]
  congr 2
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.basisFun_apply, hji.symm]
  · simp

/-- Constant `1`-vectors commute: `[1 ⊗ₜ ι v, 1 ⊗ₜ ι w]_S = 0`. -/
theorem polySchoutenBracket_one_tmul_ι_one_tmul_ι (R : Type*) (n : ℕ) [CommRing R]
    (v w : Fin n → R) :
    polySchoutenBracket R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) (1 ⊗ₜ[R] ExteriorAlgebra.ι R w) =
      0 := by
  have he1 := polyMultivectorAlgEquiv_one_tmul_ι R n v
  have he2 := polyMultivectorAlgEquiv_one_tmul_ι R n w
  change (polyMultivectorAlgEquiv R n).symm
    (LieRinehartAlgebra.schoutenRinehartBracket R (MvPolynomial (Fin n) R)
      (LieRinehartAlgebra.Action (MvPolynomial (Fin n) R) (coordDerivAction R n))
      (polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v))
      (polyMultivectorAlgEquiv R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R w))) = 0
  rw [he1, he2, LieRinehartAlgebra.schoutenRinehartBracket_ι_ι]
  have hlie : ⁅polyActionEquiv R n (1 ⊗ₜ[R] v), polyActionEquiv R n (1 ⊗ₜ[R] w)⁆ = 0 := by
    have hv : polyActionEquiv R n (1 ⊗ₜ[R] v) =
        LieRinehartAlgebra.Action.tmul (α := coordDerivAction R n) (1 : MvPolynomial (Fin n) R)
          ((coordVectLinearEquiv R n).symm v) := rfl
    have hw : polyActionEquiv R n (1 ⊗ₜ[R] w) =
        LieRinehartAlgebra.Action.tmul (α := coordDerivAction R n) (1 : MvPolynomial (Fin n) R)
          ((coordVectLinearEquiv R n).symm w) := rfl
    rw [hv, hw, LieRinehartAlgebra.Action.lie_tmul]
    have hvw : ⁅(coordVectLinearEquiv R n).symm v, (coordVectLinearEquiv R n).symm w⁆ = 0 := rfl
    simp [hvw]
  rw [hlie, map_zero, map_zero]

private lemma basis_mem_exteriorPower_card {R : Type*} {n : ℕ} [CommRing R] (s : Finset (Fin n)) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra s ∈ ⋀[R]^s.card (Fin n → R) := by
  rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)) ⟨s, rfl⟩]
  exact Subtype.prop _

private lemma basis_mem_exteriorPower_of_card_eq {R : Type*} {n m : ℕ} [CommRing R]
    {s : Finset (Fin n)} (hs : s.card = m) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra s ∈ ⋀[R]^m (Fin n → R) := by
  subst hs
  exact basis_mem_exteriorPower_card s

private lemma intUnits_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) :
    u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

private lemma intUnits_smul_mul {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma mul_intUnits_smul {A : Type*} [Ring A] (u : ℤˣ) (x y : A) :
    x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Constant multivectors have vanishing Schouten bracket: `[1 ⊗ₜ P, 1 ⊗ₜ Q]_S = 0`. -/
@[simp, grind =]
theorem polySchoutenBracket_one_tmul_one_tmul (R : Type*) (n : ℕ) [CommRing R]
    (P Q : ExteriorAlgebra R (Fin n → R)) :
    polySchoutenBracket R n (1 ⊗ₜ[R] P) (1 ⊗ₜ[R] Q) = 0 := by
  let b := Pi.basisFun R (Fin n)
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  have h1_one : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  have hι_basis : ∀ (v : Fin n → R) (t : Finset (Fin n)),
      polySchoutenBracket R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v) (1 ⊗ₜ[R] b.ExteriorAlgebra t) =
        0 := by
    intro v t
    induction t using Finset.induction with
    | empty =>
      rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_empty, List.map_nil, List.map_nil,
        List.prod_nil, h1_one, TauCeti.IsGerstenhaberAlgebra.bracket_one_right hG]
    | @insert j t hjt iht =>
      have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b j t
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjt)] at hmul
      have hins : b.ExteriorAlgebra (insert j t) =
          TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t) •
            (ExteriorAlgebra.ι R (b j) * b.ExteriorAlgebra t) := by
        rw [hmul, smul_smul, Int.units_mul_self, one_smul]
      have hprod0 : polySchoutenBracket R n (1 ⊗ₜ[R] ExteriorAlgebra.ι R v)
          (1 ⊗ₜ[R] (ExteriorAlgebra.ι R (b j) * b.ExteriorAlgebra t)) = 0 := by
        have hsplit : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R]
            (ExteriorAlgebra.ι R (b j) * b.ExteriorAlgebra t) =
            (1 ⊗ₜ[R] ExteriorAlgebra.ι R (b j)) * (1 ⊗ₜ[R] b.ExteriorAlgebra t) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hv1 : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R v ∈
            polyMultivectorGrading R n 1 :=
          tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one v)
        have hj1 : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R (b j) ∈
            polyMultivectorGrading R n 1 :=
          tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b j))
        rw [hsplit, hG.leibniz_right _ hv1 hj1, polySchoutenBracket_one_tmul_ι_one_tmul_ι,
          zero_mul, zero_add, iht, mul_zero, smul_zero]
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t)) with
        hsign | hsign
      · rw [hsign, one_smul] at hins
        rw [hins, hprod0]
      · rw [hsign, Units.neg_smul, one_smul] at hins
        rw [hins, TensorProduct.tmul_neg, map_neg, hprod0, neg_zero]
  have hbasis : ∀ s t : Finset (Fin n),
      polySchoutenBracket R n (1 ⊗ₜ[R] b.ExteriorAlgebra s) (1 ⊗ₜ[R] b.ExteriorAlgebra t) =
        0 := by
    intro s t
    induction s using Finset.induction with
    | empty =>
      rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_empty, List.map_nil, List.map_nil,
        List.prod_nil, h1_one, TauCeti.IsGerstenhaberAlgebra.bracket_one_left hG]
    | @insert i s his ihs =>
      have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b i s
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h his)] at hmul
      have hins : b.ExteriorAlgebra (insert i s) =
          TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) •
            (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s) := by
        rw [hmul, smul_smul, Int.units_mul_self, one_smul]
      have hprod0 : polySchoutenBracket R n
          (1 ⊗ₜ[R] (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s))
          (1 ⊗ₜ[R] b.ExteriorAlgebra t) = 0 := by
        have hsplit : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R]
            (ExteriorAlgebra.ι R (b i) * b.ExteriorAlgebra s) =
            (1 ⊗ₜ[R] ExteriorAlgebra.ι R (b i)) * (1 ⊗ₜ[R] b.ExteriorAlgebra s) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have ht : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] b.ExteriorAlgebra t ∈
            polyMultivectorGrading R n t.card :=
          tmul_mem_polyMultivectorGrading 1 (basis_mem_exteriorPower_card t)
        have hi1 : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R (b i) ∈
            polyMultivectorGrading R n 1 :=
          tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b i))
        have hs' : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] b.ExteriorAlgebra s ∈
            polyMultivectorGrading R n s.card :=
          tmul_mem_polyMultivectorGrading 1 (basis_mem_exteriorPower_card s)
        rw [hsplit, TauCeti.IsGerstenhaberAlgebra.leibniz_left hG ht hi1 hs', hι_basis, zero_mul,
          smul_zero, zero_add, ihs, mul_zero]
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s)) with
        hsign | hsign
      · rw [hsign, one_smul] at hins
        rw [hins, hprod0]
      · rw [hsign, Units.neg_smul, one_smul] at hins
        rw [hins, TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply, hprod0, neg_zero]
  let F : ExteriorAlgebra R (Fin n → R) →ₗ[R]
      ExteriorAlgebra R (Fin n → R) →ₗ[R] PolyMultivector R n :=
    LinearMap.mk₂ R
      (fun U V ↦ polySchoutenBracket R n (1 ⊗ₜ[R] U) (1 ⊗ₜ[R] V))
      (fun U₁ U₂ V ↦ by simp [TensorProduct.tmul_add])
      (fun r U V ↦ by simp [TensorProduct.tmul_smul])
      (fun U V₁ V₂ ↦ by simp [TensorProduct.tmul_add])
      (fun r U V ↦ by simp [TensorProduct.tmul_smul])
  have hF0 : F = 0 := by
    refine b.ExteriorAlgebra.ext fun s ↦ b.ExteriorAlgebra.ext fun t ↦ ?_
    exact hbasis s t
  exact LinearMap.congr_fun (LinearMap.congr_fun hF0 P) Q

private lemma negOnePow_natCast_smul (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m : ℕ) (x : M) :
    (m : ℤ).negOnePow • x = (-1 : R) ^ m • x := by
  rw [Units.smul_def, Int.coe_negOnePow_natCast, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- Pure-tensor decomposition of `polySchoutenBracket` for homogeneous exterior factors
`P ∈ ⋀[R]^r (Fin n → R)` and `Q ∈ ⋀[R]^s (Fin n → R)` across all `r, s : ℕ`. -/
theorem polySchoutenBracket_tmul_pure (R : Type*) (n r s : ℕ) [CommRing R]
    (f g : MvPolynomial (Fin n) R)
    {P : ExteriorAlgebra R (Fin n → R)} (hP : P ∈ ⋀[R]^r (Fin n → R))
    {Q : ExteriorAlgebra R (Fin n → R)} (hQ : Q ∈ ⋀[R]^s (Fin n → R)) :
    polySchoutenBracket R n (f ⊗ₜ[R] P) (g ⊗ₜ[R] Q) =
      (f ⊗ₜ[R] 1) * polySchoutenBracket R n (1 ⊗ₜ[R] P) (g ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Q) -
        (((r : ℤ) - 1) * ((s : ℤ) - 1)).negOnePow •
          ((g ⊗ₜ[R] 1) * polySchoutenBracket R n (1 ⊗ₜ[R] Q) (f ⊗ₜ[R] 1) * (1 ⊗ₜ[R] P)) := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  have hf : f ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
    tmul_mem_polyMultivectorGrading f one_mem_exteriorPower_zero
  have hg : g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
    tmul_mem_polyMultivectorGrading g one_mem_exteriorPower_zero
  have hP' : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] P ∈ polyMultivectorGrading R n r :=
    tmul_mem_polyMultivectorGrading 1 hP
  have hQ' : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] Q ∈ polyMultivectorGrading R n s :=
    tmul_mem_polyMultivectorGrading 1 hQ
  have hsf : f ⊗ₜ[R] P = (f ⊗ₜ[R] 1) * (1 ⊗ₜ[R] P) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hsg : g ⊗ₜ[R] Q = (g ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Q) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hsf, hsg]
  have hgQ : (g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R))) * (1 ⊗ₜ[R] Q) ∈
      polyMultivectorGrading R n (0 + s) := SetLike.mul_mem_graded hg hQ'
  rw [TauCeti.IsGerstenhaberAlgebra.leibniz_left hG hgQ hf hP']
  have h1 : polySchoutenBracket R n (f ⊗ₜ[R] 1) ((g ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Q)) =
      (g ⊗ₜ[R] 1) * polySchoutenBracket R n (f ⊗ₜ[R] 1) (1 ⊗ₜ[R] Q) := by
    rw [hG.leibniz_right _ hf hg, polySchoutenBracket_tmul_one_tmul_one, zero_mul, zero_add,
      mul_zero, Int.negOnePow_zero, one_smul]
  have h2 : polySchoutenBracket R n ((1 : MvPolynomial (Fin n) R) ⊗ₜ[R] P)
      ((g ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Q)) =
      polySchoutenBracket R n (1 ⊗ₜ[R] P) (g ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Q) := by
    rw [hG.leibniz_right _ hP' hg, polySchoutenBracket_one_tmul_one_tmul, mul_zero, mul_zero,
      smul_zero, add_zero]
  rw [h1, h2, hG.skew hQ' hf]
  simp only [mul_neg, neg_mul, smul_neg, mul_intUnits_smul, intUnits_smul_mul, smul_smul]
  have hexp : (r : ℤ) * (0 + (s : ℤ) - 1) + ((s : ℤ) + -1) * (0 + -1) =
      ((r : ℤ) - 1) * ((s : ℤ) - 1) := by ring
  rw [← Int.negOnePow_add, hexp, ← mul_assoc, add_comm, ← sub_eq_add_neg]

/-- Evaluation of `[1 ⊗ₜ y_s, f ⊗ₜ 1]_S` on any coordinate exterior-basis multivector
`y_s = (Pi.basisFun R (Fin n)).ExteriorAlgebra s`. -/
@[simp, grind =]
theorem polySchoutenBracket_one_tmul_basis_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (s : Finset (Fin n)) (f : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n (1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra s) (f ⊗ₜ[R] 1) =
      ∑ j ∈ s, (-1 : R) ^ (s.card - 1) • (TauCeti.ExteriorAlgebra.basisEraseSign j s •
        (MvPolynomial.pderiv j f ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra (s.erase j))) := by
  let b := Pi.basisFun R (Fin n)
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  suffices h : ∀ (m : ℕ) (s : Finset (Fin n)), s.card = m →
      polySchoutenBracket R n (1 ⊗ₜ[R] b.ExteriorAlgebra s) (f ⊗ₜ[R] 1) =
        ∑ j ∈ s, (-1 : R) ^ (s.card - 1) • (TauCeti.ExteriorAlgebra.basisEraseSign j s •
          (MvPolynomial.pderiv j f ⊗ₜ[R] b.ExteriorAlgebra (s.erase j))) from h s.card s rfl
  intro m
  induction m with
  | zero =>
    intro s hs
    obtain rfl := Finset.card_eq_zero.mp hs
    have h1_one : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] b.ExteriorAlgebra ∅ = 1 := by
      rw [b.exteriorAlgebra_eq_prod_map_sort, Finset.sort_empty]
      simp [Algebra.TensorProduct.one_def]
    rw [h1_one, TauCeti.IsGerstenhaberAlgebra.bracket_one_left hG, Finset.sum_empty]
  | succ m ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin n := s.min' hne
    have ha : a ∈ s := Finset.min'_mem s hne
    let t : Finset (Fin n) := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    have hcard_t : t.card = m := by
      rw [Finset.card_erase_of_mem ha, hs, Nat.add_sub_cancel]
    have hlt_a : ∀ x ∈ t, a < x := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxa, hxs⟩
      exact lt_of_le_of_ne (Finset.min'_le s x hxs) hxa.symm
    have hfilt_a : s.filter (fun x ↦ x < a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      exact not_lt_of_ge (Finset.min'_le s x hx.1) hx.2
    have hsign_a : TauCeti.ExteriorAlgebra.basisEraseSign a s = 1 := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt_a,
        Finset.card_empty, pow_zero]
    have hmul_a : ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra t = b.ExteriorAlgebra s := by
      have hm := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase b a s ha
      rwa [TauCeti.ExteriorAlgebra.basis_singleton, hsign_a, one_smul] at hm
    have hsplit : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] b.ExteriorAlgebra s =
        (1 ⊗ₜ[R] ExteriorAlgebra.ι R (b a)) * (1 ⊗ₜ[R] b.ExteriorAlgebra t) := by
      rw [← hmul_a]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hf0 : f ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
      tmul_mem_polyMultivectorGrading f one_mem_exteriorPower_zero
    have ha1 : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R (b a) ∈
        polyMultivectorGrading R n 1 :=
      tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b a))
    have ht_mem : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] b.ExteriorAlgebra t ∈
        polyMultivectorGrading R n m := by
      rw [← hcard_t]
      exact tmul_mem_polyMultivectorGrading 1 (basis_mem_exteriorPower_card t)
    rw [hsplit, TauCeti.IsGerstenhaberAlgebra.leibniz_left hG hf0 ha1 ht_mem,
      polySchoutenBracket_one_tmul_basisFun_tmul_one, ih t hcard_t]
    have hins_s : s = insert a t := (Finset.insert_erase ha).symm
    conv_rhs => rw [hins_s, Finset.sum_insert hat, ← hins_s]
    rw [hs, Nat.add_sub_cancel, hsign_a, one_smul]
    congr 1
    · have h0 : (m : ℤ) * ((0 : ℤ) - 1) = -(m : ℤ) := by ring
      rw [h0, Int.negOnePow_neg, negOnePow_natCast_smul R, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hjt ↦ ?_
      rcases m with _ | m'
      · exact absurd hjt (by rw [Finset.card_eq_zero.mp hcard_t]; simp)
      · rw [hcard_t, Nat.add_sub_cancel]
        have haj : a < j := hlt_a j hjt
        have hanot : a ∉ t.erase j := fun h ↦ hat (Finset.erase_subset j t h)
        have hfilt_ins : (insert a (t.erase j)).filter (fun x ↦ x < a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_filter, Finset.mem_insert] at hx
          rcases hx.1 with rfl | hxt
          · exact lt_irrefl a hx.2
          · exact not_lt_of_gt (hlt_a x (Finset.erase_subset j t hxt)) hx.2
        have hmul_j : ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra (t.erase j) =
            b.ExteriorAlgebra (s.erase j) := by
          rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h hanot),
            TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt_ins,
            Finset.card_empty, pow_zero, one_smul]
          congr 1
          ext x
          simp only [hins_s, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxj, hxt⟩)
            · exact ⟨haj.ne, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxt⟩
          · rintro ⟨hxj, rfl | hxt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxt⟩
        have hfilt_j : s.filter (fun x ↦ x < j) = insert a (t.filter (fun x ↦ x < j)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, t, Finset.mem_erase]
          constructor
          · rintro ⟨hxs, hxj⟩
            rcases eq_or_ne x a with rfl | hxa
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hxa, hxs⟩, hxj⟩
          · rintro (rfl | ⟨⟨_, hxs⟩, hxj⟩)
            · exact ⟨ha, haj⟩
            · exact ⟨hxs, hxj⟩
        have hanot_filt : a ∉ t.filter (fun x ↦ x < j) := by simp [hat]
        have hsign_j : TauCeti.ExteriorAlgebra.basisEraseSign j s =
            -TauCeti.ExteriorAlgebra.basisEraseSign j t := by
          rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt,
            TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt_j,
            Finset.card_insert_of_notMem hanot_filt, pow_succ, mul_neg_one]
        rw [mul_smul_comm, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hmul_j,
          hsign_j, pow_succ, mul_neg_one, neg_smul, Units.neg_smul, smul_neg, neg_neg]

/-- Coordinate bivector bracket
`[1 ⊗ₜ (yₐ * y_c), g ⊗ₜ 1]_S = pderiv c g ⊗ₜ yₐ - pderiv a g ⊗ₜ y_c`. -/
theorem polySchoutenBracket_one_tmul_bivector_tmul_one (R : Type*) (n : ℕ) [CommRing R]
    (a c : Fin n) (g : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n
        (1 ⊗ₜ[R] (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
          ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c)))
        (g ⊗ₜ[R] 1) =
      MvPolynomial.pderiv c g ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) -
        MvPolynomial.pderiv a g ⊗ₜ[R] ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c) := by
  let b := Pi.basisFun R (Fin n)
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  have hsplit : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R]
      (ExteriorAlgebra.ι R (b a) * ExteriorAlgebra.ι R (b c)) =
      (1 ⊗ₜ[R] ExteriorAlgebra.ι R (b a)) * (1 ⊗ₜ[R] ExteriorAlgebra.ι R (b c)) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hg : g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R)) ∈ polyMultivectorGrading R n 0 :=
    tmul_mem_polyMultivectorGrading g one_mem_exteriorPower_zero
  have ha : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R (b a) ∈
      polyMultivectorGrading R n 1 :=
    tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b a))
  have hc : (1 : MvPolynomial (Fin n) R) ⊗ₜ[R] ExteriorAlgebra.ι R (b c) ∈
      polyMultivectorGrading R n 1 :=
    tmul_mem_polyMultivectorGrading 1 (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b c))
  rw [hsplit, TauCeti.IsGerstenhaberAlgebra.leibniz_left hG hg ha hc,
    polySchoutenBracket_one_tmul_basisFun_tmul_one,
    polySchoutenBracket_one_tmul_basisFun_tmul_one]
  have hneg : ((1 : ℤ) * ((0 : ℤ) - 1)).negOnePow = (-1 : ℤˣ) := by decide
  rw [hneg, Units.neg_smul, one_smul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- Explicit Schouten–Nijenhuis bracket of a pure coordinate bivector `f ⊗ₜ (yₐ * y_c)` with a
homogeneous `m`-multivector `g ⊗ₜ U` (`U ∈ ⋀[R]^m (Fin n → R)`). -/
theorem polySchoutenBracket_tmul_bivector_tmul (R : Type*) (n m : ℕ) [CommRing R]
    (a c : Fin n) (f g : MvPolynomial (Fin n) R)
    {U : ExteriorAlgebra R (Fin n → R)} (hU : U ∈ ⋀[R]^m (Fin n → R)) :
    polySchoutenBracket R n
        (f ⊗ₜ[R] (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
          ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c)))
        (g ⊗ₜ[R] U) =
      (f * MvPolynomial.pderiv c g) ⊗ₜ[R]
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) * U) -
        (f * MvPolynomial.pderiv a g) ⊗ₜ[R]
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c) * U) +
        (-1 : R) ^ m • ((g ⊗ₜ[R] 1) * polySchoutenBracket R n (1 ⊗ₜ[R] U) (f ⊗ₜ[R] 1) *
          (1 ⊗ₜ[R] (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
            ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c)))) := by
  let b := Pi.basisFun R (Fin n)
  have hbiv : ExteriorAlgebra.ι R (b a) * ExteriorAlgebra.ι R (b c) ∈ ⋀[R]^2 (Fin n → R) := by
    simpa using SetLike.mul_mem_graded
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b a))
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (b c))
  have hsign : ∀ X : PolyMultivector R n,
      -((((2 : ℕ) : ℤ) - 1) * ((m : ℤ) - 1)).negOnePow • X = (-1 : R) ^ m • X := by
    intro X
    have h1 : (((2 : ℕ) : ℤ) - 1) * ((m : ℤ) - 1) = (m : ℤ) - 1 := by ring
    rw [h1, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, neg_neg,
      negOnePow_natCast_smul R]
  have hsign' : ∀ X : PolyMultivector R n,
      -(((((2 : ℕ) : ℤ) - 1) * ((m : ℤ) - 1)).negOnePow • X) = (-1 : R) ^ m • X := by
    intro X
    rw [← Units.neg_smul, hsign]
  rw [polySchoutenBracket_tmul_pure R n 2 m f g hbiv hU,
    polySchoutenBracket_one_tmul_bivector_tmul_one, sub_eq_add_neg, hsign']
  simp only [mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rfl

/-- Closed coordinate formula for `[f ⊗ₜ (yₐ * y_c), g ⊗ₜ y_s]_S` on any exterior-basis element
`y_s = (Pi.basisFun R (Fin n)).ExteriorAlgebra s`. -/
theorem polySchoutenBracket_tmul_bivector_tmul_basis (R : Type*) (n : ℕ) [CommRing R]
    (a c : Fin n) (f g : MvPolynomial (Fin n) R) (s : Finset (Fin n)) :
    polySchoutenBracket R n
        (f ⊗ₜ[R] (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
          ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c)))
        (g ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra s) =
      (f * MvPolynomial.pderiv c g) ⊗ₜ[R]
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
            (Pi.basisFun R (Fin n)).ExteriorAlgebra s) -
        (f * MvPolynomial.pderiv a g) ⊗ₜ[R]
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c) *
            (Pi.basisFun R (Fin n)).ExteriorAlgebra s) -
        ∑ j ∈ s, TauCeti.ExteriorAlgebra.basisEraseSign j s •
          ((g * MvPolynomial.pderiv j f) ⊗ₜ[R]
            ((Pi.basisFun R (Fin n)).ExteriorAlgebra (s.erase j) *
              (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
                ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c)))) := by
  rw [polySchoutenBracket_tmul_bivector_tmul R n s.card a c f g (basis_mem_exteriorPower_card s),
    polySchoutenBracket_one_tmul_basis_tmul_one, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  have hsum :
      (∑ j ∈ s, (-1 : R) ^ s.card •
        ((g ⊗ₜ[R] (1 : ExteriorAlgebra R (Fin n → R))) *
          ((-1 : R) ^ (s.card - 1) • (TauCeti.ExteriorAlgebra.basisEraseSign j s •
            (MvPolynomial.pderiv j f ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra (s.erase j)))) *
          (1 ⊗ₜ[R] (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
            ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c))))) =
      -(∑ j ∈ s, TauCeti.ExteriorAlgebra.basisEraseSign j s •
          ((g * MvPolynomial.pderiv j f) ⊗ₜ[R]
            ((Pi.basisFun R (Fin n)).ExteriorAlgebra (s.erase j) *
              (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) a) *
                ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) c))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hjs ↦ ?_
    have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨j, hjs⟩
    have hpow : (-1 : R) ^ s.card * (-1 : R) ^ (s.card - 1) = -1 := by
      rw [← pow_add]
      obtain ⟨d, hd⟩ : Odd (s.card + (s.card - 1)) := ⟨s.card - 1, by omega⟩
      rw [hd, pow_add, pow_mul]
      norm_num
    simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one]
    rw [smul_smul, hpow, neg_one_smul]
  rw [hsum, ← sub_eq_add_neg]

/-! ### 3. Bi-degree shift, coboundary square-zero, and slice invariants -/

/-- General bi-degree shift of `polySchoutenBracket` across all `k, r, l, s : ℕ` (including
`r = 0`, `s = 0`, and `k + l = 0`): `[C^r_k, C^s_l]_S ⊂ C^{r+s-1}_{k+l-1}`. -/
theorem polySchoutenBracket_mapsTo_int (R : Type*) (n k r l s : ℕ) [CommRing R]
    {U V : PolyMultivector R n}
    (hU : U ∈ polyMultivectorPiece R n k r)
    (hV : V ∈ polyMultivectorPiece R n l s) :
    polySchoutenBracket R n U V ∈
      polyMultivectorPieceInt R n ((k : ℤ) + (l : ℤ) - 1) ((r : ℤ) + (s : ℤ) - 1) := by
  let b := Pi.basisFun R (Fin n)
  rw [polyMultivectorPiece_def] at hU hV
  rcases hU with ⟨tU, rfl⟩
  rcases hV with ⟨tV, rfl⟩
  induction tU using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ h₁ h₂
  | tmul f P =>
    induction tV using TensorProduct.inductionOn with
    | add s₁ s₂ hs₁ hs₂ =>
      simp only [map_add]
      exact Submodule.add_mem _ hs₁ hs₂
    | tmul g Q =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
      have hPspan : P ∈ Submodule.span R (Set.range (b.exteriorPower r)) := by
        rw [(b.exteriorPower r).span_eq]
        trivial
      induction hPspan using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        simp only [SetLike.val_smul, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨I, rfl⟩ := hx
        have hQspan : Q ∈ Submodule.span R (Set.range (b.exteriorPower s)) := by
          rw [(b.exteriorPower s).span_eq]
          trivial
        induction hQspan using Submodule.span_induction with
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add]
          exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          simp only [SetLike.val_smul, TensorProduct.tmul_smul, map_smul]
          exact Submodule.smul_mem _ c hx
        | mem y hy =>
          obtain ⟨J, rfl⟩ := hy
          have hI :
              ((b.exteriorPower r I : ⋀[R]^r (Fin n → R)) : ExteriorAlgebra R (Fin n → R)) =
              b.ExteriorAlgebra I.1 := (ExteriorAlgebra.basis_eq_coe_basis b I).symm
          have hJ :
              ((b.exteriorPower s J : ⋀[R]^s (Fin n → R)) : ExteriorAlgebra R (Fin n → R)) =
              b.ExteriorAlgebra J.1 := (ExteriorAlgebra.basis_eq_coe_basis b J).symm
          have hIcard : I.1.card = r := I.2
          have hJcard : J.1.card = s := J.2
          rw [hI, hJ, polySchoutenBracket_tmul_pure R n r s f.1 g.1
            (basis_mem_exteriorPower_of_card_eq hIcard)
            (basis_mem_exteriorPower_of_card_eq hJcard),
            polySchoutenBracket_one_tmul_basis_tmul_one,
            polySchoutenBracket_one_tmul_basis_tmul_one]
          refine Submodule.sub_mem _ ?_ (intUnits_smul_mem _ _ ?_)
          · simp only [Finset.sum_mul, Finset.mul_sum]
            refine Submodule.sum_mem _ fun i hi ↦ ?_
            rcases l with _ | l'
            · simp [pderiv_isHomogeneous_zero i g.2]
            · have hr_pos : 1 ≤ r := by
                rw [← hIcard]
                exact Finset.card_pos.mpr ⟨i, hi⟩
              have hhom : f.1 * MvPolynomial.pderiv i g.1 ∈
                  MvPolynomial.homogeneousSubmodule (Fin n) R (k + l') :=
                MvPolynomial.IsHomogeneous.mul f.2 (pderiv_isHomogeneous i g.2)
              have hext : b.ExteriorAlgebra (I.1.erase i) * b.ExteriorAlgebra J.1 ∈
                  ⋀[R]^(r - 1 + s) (Fin n → R) := by
                have hcard_er : (I.1.erase i).card = r - 1 := by
                  rw [Finset.card_erase_of_mem hi, hIcard]
                exact SetLike.mul_mem_graded (basis_mem_exteriorPower_of_card_eq hcard_er)
                  (basis_mem_exteriorPower_of_card_eq hJcard)
              simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
                one_mul, mul_one]
              refine Submodule.smul_mem _ _ (intUnits_smul_mem _ _ ?_)
              have hk_eq : (k : ℤ) + ((l' + 1 : ℕ) : ℤ) - 1 = ((k + l' : ℕ) : ℤ) := by omega
              have hr_eq : (r : ℤ) + (s : ℤ) - 1 = ((r - 1 + s : ℕ) : ℤ) := by omega
              rw [hk_eq, hr_eq, polyMultivectorPieceInt_natCast]
              exact tmul_mem_polyMultivectorPiece hhom hext
          · simp only [Finset.sum_mul, Finset.mul_sum]
            refine Submodule.sum_mem _ fun j hj ↦ ?_
            rcases k with _ | k'
            · simp [pderiv_isHomogeneous_zero j f.2]
            · have hs_pos : 1 ≤ s := by
                rw [← hJcard]
                exact Finset.card_pos.mpr ⟨j, hj⟩
              have hhom : g.1 * MvPolynomial.pderiv j f.1 ∈
                  MvPolynomial.homogeneousSubmodule (Fin n) R (l + k') :=
                MvPolynomial.IsHomogeneous.mul g.2 (pderiv_isHomogeneous j f.2)
              have hext : b.ExteriorAlgebra (J.1.erase j) * b.ExteriorAlgebra I.1 ∈
                  ⋀[R]^(s - 1 + r) (Fin n → R) := by
                have hcard_er : (J.1.erase j).card = s - 1 := by
                  rw [Finset.card_erase_of_mem hj, hJcard]
                exact SetLike.mul_mem_graded (basis_mem_exteriorPower_of_card_eq hcard_er)
                  (basis_mem_exteriorPower_of_card_eq hIcard)
              simp only [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
                one_mul, mul_one]
              refine Submodule.smul_mem _ _ (intUnits_smul_mem _ _ ?_)
              have hk_eq : ((k' + 1 : ℕ) : ℤ) + (l : ℤ) - 1 = ((l + k' : ℕ) : ℤ) := by omega
              have hr_eq : (r : ℤ) + (s : ℤ) - 1 = ((s - 1 + r : ℕ) : ℤ) := by omega
              rw [hk_eq, hr_eq, polyMultivectorPieceInt_natCast]
              exact tmul_mem_polyMultivectorPiece hhom hext

/-- Bi-degree shift `d_π(C^m_k) ⊂ C^{m+1}_{h+k-1}` for any `h, k, m : ℕ` (including `m = 0` and
`h + k = 0`) and any `h`-homogeneous bivector `π ∈ C^2_h(R^n)`. -/
theorem polyCoboundary_mapsTo_int (R : Type*) (n h k m : ℕ) [CommRing R]
    {π U : PolyMultivector R n}
    (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hU : U ∈ polyMultivectorPiece R n k m) :
    coboundaryOp (polySchoutenBracket R n) π U ∈
      polyMultivectorPieceInt R n ((h : ℤ) + (k : ℤ) - 1) ((m : ℤ) + 1) := by
  rw [coboundaryOp_apply]
  have hm := polySchoutenBracket_mapsTo_int R n h 2 k m hπ hU
  rwa [show ((2 : ℕ) : ℤ) + (m : ℤ) - 1 = (m : ℤ) + 1 by omega] at hm

/-- Integer-indexed bi-degree shift `d_π(C^m_k) ⊂ C^{m+1}_{h+k-1}` across all `k, m : ℤ` for
`π ∈ C^2_h(R^n)`. -/
theorem polyCoboundary_mapsTo_pieceInt (R : Type*) (n h : ℕ) (k m : ℤ) [CommRing R]
    {π U : PolyMultivector R n}
    (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hU : U ∈ polyMultivectorPieceInt R n k m) :
    coboundaryOp (polySchoutenBracket R n) π U ∈
      polyMultivectorPieceInt R n ((h : ℤ) + k - 1) (m + 1) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_left R n m hk, Submodule.mem_bot] at hU
    simp [hU]
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_right R n k hm, Submodule.mem_bot] at hU
    simp [hU]
  lift k to ℕ using hk
  lift m to ℕ using hm
  rw [polyMultivectorPieceInt_natCast] at hU
  exact polyCoboundary_mapsTo_int R n h k m hπ hU

/-- Natural-number bi-degree shift `d_π(C^m_k) ⊂ C^{m+1}_{h+k-1}` when `1 ≤ h + k`, valid for all
`m : ℕ` (including `m = 0`). -/
theorem polyCoboundary_mapsTo (R : Type*) (n h k m : ℕ) [CommRing R] (hhk : 1 ≤ h + k)
    {π U : PolyMultivector R n}
    (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hU : U ∈ polyMultivectorPiece R n k m) :
    coboundaryOp (polySchoutenBracket R n) π U ∈
      polyMultivectorPiece R n (h + k - 1) (m + 1) := by
  have hm := polyCoboundary_mapsTo_int R n h k m hπ hU
  have hk_eq : (h : ℤ) + (k : ℤ) - 1 = ((h + k - 1 : ℕ) : ℤ) := by omega
  have hm_eq : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
  rwa [hk_eq, hm_eq, polyMultivectorPieceInt_natCast] at hm

/-- Square-zero coboundary identity `d_π ∘ₗ d_π = 0` for any `h`-homogeneous Poisson bivector
`π ∈ C^2_h(R^n)` (`[π, π]_S = 0`) when `PolyMultivector R n` is additive-torsion-free. -/
theorem polyCoboundary_comp_self (R : Type*) (n h : ℕ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    coboundaryOp (polySchoutenBracket R n) π ∘ₗ coboundaryOp (polySchoutenBracket R n) π = 0 := by
  let _ : DirectSum.Decomposition (fun i : ℤ ↦ polyMultivectorGrading R n (i + 1)) :=
    decompositionReindex (polyMultivectorGrading R n) (Equiv.addRight (1 : ℤ))
  have hπ1 : π ∈ polyMultivectorGrading R n ((1 : ℤ) + 1) :=
    polyMultivectorPiece_le_grading R n h 2 hπ
  exact coboundaryOp_comp_self (polySchoutenBracket_isGradedLieAlgebra R n) ⟨0, rfl⟩ hπ1 hππ

/-- Combined statement of  for an `h`-homogeneous Poisson bivector
`π ∈ C^2_h(R^n)` (`[π, π]_S = 0`): `d_π` maps `C^m_k` into `C^{m+1}_{h+k-1}` for all `k, m : ℕ`
(including `m = 0`) and satisfies `d_π ∘ₗ d_π = 0`. -/
theorem polyPoissonCoboundary_mapsTo_and_comp_self (R : Type*) (n h : ℕ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    (∀ (k m : ℕ) {U : PolyMultivector R n},
      U ∈ polyMultivectorPiece R n k m →
        coboundaryOp (polySchoutenBracket R n) π U ∈
          polyMultivectorPieceInt R n ((h : ℤ) + (k : ℤ) - 1) ((m : ℤ) + 1)) ∧
      coboundaryOp (polySchoutenBracket R n) π ∘ₗ
        coboundaryOp (polySchoutenBracket R n) π = 0 :=
  ⟨fun k m _ hU ↦ polyCoboundary_mapsTo_int R n h k m hπ hU,
    polyCoboundary_comp_self R n h hπ hππ⟩

/-- Index-sum slice `⨁_{m + k = N} C^m_k(R^n)` preserved by `0`-homogeneous bivector coboundary
operators (`h = 0`). -/
noncomputable def polyMultivectorSumSlice (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    Submodule R (PolyMultivector R n) :=
  ⨆ m : ℕ, polyMultivectorPieceInt R n (N - m) m

/-- Definitional characterization of `polyMultivectorSumSlice`. -/
theorem polyMultivectorSumSlice_def (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    polyMultivectorSumSlice R n N = ⨆ m : ℕ, polyMultivectorPieceInt R n (N - m) m := by
  rfl

/-- Every piece `C^m_k(R^n)` with `m + k = N` lies in `polyMultivectorSumSlice R n N`. -/
theorem polyMultivectorPieceInt_le_sumSlice (R : Type*) (n : ℕ) {k m N : ℤ} [CommRing R]
    (hN : m + k = N) :
    polyMultivectorPieceInt R n k m ≤ polyMultivectorSumSlice R n N := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_right R n k hm]
    exact bot_le
  · lift m to ℕ using hm
    have hk : k = N - m := by omega
    rw [hk, polyMultivectorSumSlice_def]
    exact le_iSup (fun m : ℕ ↦ polyMultivectorPieceInt R n (N - m) m) m

/-- For `h = 0`, `d_π` preserves the sum `m + k = N`: `(m + 1) + (0 + k - 1) = m + k`. -/
theorem polyCoboundary_mapsTo_int_sum_eq (R : Type*) (n : ℕ) {k m N : ℤ} [CommRing R]
    (hN : m + k = N) {π U : PolyMultivector R n}
    (hπ : π ∈ polyMultivectorPiece R n 0 2)
    (hU : U ∈ polyMultivectorPieceInt R n k m) :
    coboundaryOp (polySchoutenBracket R n) π U ∈
        polyMultivectorPieceInt R n ((0 : ℤ) + k - 1) (m + 1) ∧
      (m + 1) + ((0 : ℤ) + k - 1) = N :=
  ⟨polyCoboundary_mapsTo_pieceInt R n 0 k m hπ hU, by omega⟩

/-- For any `0`-homogeneous bivector `π ∈ C^2_0(R^n)`, `d_π` preserves
`polyMultivectorSumSlice R n N`. -/
theorem polyCoboundary_mem_sumSlice (R : Type*) (n : ℕ) (N : ℤ) [CommRing R]
    {π U : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 0 2)
    (hU : U ∈ polyMultivectorSumSlice R n N) :
    coboundaryOp (polySchoutenBracket R n) π U ∈ polyMultivectorSumSlice R n N := by
  have hmap : Submodule.map (coboundaryOp (polySchoutenBracket R n) π)
      (polyMultivectorSumSlice R n N) ≤ polyMultivectorSumSlice R n N := by
    rw [polyMultivectorSumSlice_def, Submodule.map_iSup]
    refine iSup_le fun m ↦ ?_
    rintro _ ⟨V, hV, rfl⟩
    exact polyMultivectorPieceInt_le_sumSlice R n (by omega)
      (polyCoboundary_mapsTo_pieceInt R n 0 (N - m) m hπ hV)
  exact hmap (Submodule.mem_map_of_mem hU)

/-- Index-difference slice `⨁_{m - k = D} C^m_k(R^n)` preserved by `2`-homogeneous bivector
coboundary operators (`h = 2`). -/
noncomputable def polyMultivectorDiffSlice (R : Type*) (n : ℕ) (D : ℤ) [CommRing R] :
    Submodule R (PolyMultivector R n) :=
  ⨆ k : ℕ, polyMultivectorPieceInt R n k (D + k)

/-- Definitional characterization of `polyMultivectorDiffSlice`. -/
theorem polyMultivectorDiffSlice_def (R : Type*) (n : ℕ) (D : ℤ) [CommRing R] :
    polyMultivectorDiffSlice R n D = ⨆ k : ℕ, polyMultivectorPieceInt R n k (D + k) := by
  rfl

/-- Every piece `C^m_k(R^n)` with `m - k = D` lies in `polyMultivectorDiffSlice R n D`. -/
theorem polyMultivectorPieceInt_le_diffSlice (R : Type*) (n : ℕ) {k m D : ℤ} [CommRing R]
    (hD : m - k = D) :
    polyMultivectorPieceInt R n k m ≤ polyMultivectorDiffSlice R n D := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyMultivectorPieceInt_eq_bot_of_neg_left R n m hk]
    exact bot_le
  · lift k to ℕ using hk
    have hm : m = D + k := by omega
    rw [hm, polyMultivectorDiffSlice_def]
    exact le_iSup (fun k : ℕ ↦ polyMultivectorPieceInt R n k (D + k)) k

/-- For `h = 2`, `d_π` preserves the difference `m - k = D`: `(m + 1) - (2 + k - 1) = m - k`. -/
theorem polyCoboundary_mapsTo_int_diff_eq (R : Type*) (n : ℕ) {k m D : ℤ} [CommRing R]
    (hD : m - k = D) {π U : PolyMultivector R n}
    (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hU : U ∈ polyMultivectorPieceInt R n k m) :
    coboundaryOp (polySchoutenBracket R n) π U ∈
        polyMultivectorPieceInt R n ((2 : ℤ) + k - 1) (m + 1) ∧
      (m + 1) - ((2 : ℤ) + k - 1) = D :=
  ⟨polyCoboundary_mapsTo_pieceInt R n 2 k m hπ hU, by omega⟩

/-- For any `2`-homogeneous bivector `π ∈ C^2_2(R^n)`, `d_π` preserves
`polyMultivectorDiffSlice R n D`. -/
theorem polyCoboundary_mem_diffSlice (R : Type*) (n : ℕ) (D : ℤ) [CommRing R]
    {π U : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hU : U ∈ polyMultivectorDiffSlice R n D) :
    coboundaryOp (polySchoutenBracket R n) π U ∈ polyMultivectorDiffSlice R n D := by
  have hmap : Submodule.map (coboundaryOp (polySchoutenBracket R n) π)
      (polyMultivectorDiffSlice R n D) ≤ polyMultivectorDiffSlice R n D := by
    rw [polyMultivectorDiffSlice_def, Submodule.map_iSup]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨V, hV, rfl⟩
    exact polyMultivectorPieceInt_le_diffSlice R n (by omega)
      (polyCoboundary_mapsTo_pieceInt R n 2 k (D + k) hπ hV)
  exact hmap (Submodule.mem_map_of_mem hU)

end Papers.arxiv_2306_17409
