module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02604.Defs
public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Coarsen

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Graded Differential Algebras and Differential Forms as Transposed Poisson Superalgebras

Formalizes Section 4 (Part 1, lines 187–218) of Viktor Abramov and Olga Liivapuu,
*Transposed Poisson superalgebra* (`arXiv:2311.02604v1`), under standard Lean axioms:
1. Abstract `ℤ`-graded DG algebras (`gradedAntiCommutator`, `lieSuperalgebraOfGradedAntiCommutator`,
   `isTransposedPoissonSuperalgebra_of_gradedAntiCommutator`, `_of_isCommDGAlgebra`).
2. Total forms `TotalSmoothForm I M`, `totalSmoothFormNatGrading`, supercommutative
   `totalSmoothFormGrading`, and `totalSmoothFormZeroEquiv`.
3. Cartan operators (`totalExtDeriv`, `totalInterior`, `totalLieDeriv`, `totalLieDeriv_eq_cartan`,
   `isTransposedPoissonSuperalgebra_totalSmoothForm`). Source discrepancies: none (lines 187–218).
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra TauCeti
open scoped ContDiff Manifold DirectSum

/-! ### 1. Abstract `ℤ`-Graded Differential Algebra Construction -/

section GradedDiffConstruction

/-- Graded anticommutator `d ∘ₗ δ + δ ∘ₗ d` of two `R`-linear endomorphisms. -/
def gradedAntiCommutator {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (d δ : A →ₗ[R] A) : A →ₗ[R] A := d ∘ₗ δ + δ ∘ₗ d

theorem gradedAntiCommutator_def {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (d δ : A →ₗ[R] A) : gradedAntiCommutator d δ = d ∘ₗ δ + δ ∘ₗ d := by rfl

@[simp, grind =]
theorem gradedAntiCommutator_apply {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (d δ : A →ₗ[R] A) (a : A) : gradedAntiCommutator d δ a = d (δ a) + δ (d a) := by rfl

/-- Identification of `gradedAntiCommutator d δ` with `TauCeti.gradedEndBracket 1 (-1) d δ`. -/
theorem gradedAntiCommutator_eq_gradedEndBracket {R A : Type*} [Semiring R] [AddCommGroup A]
    [Module R A] (d δ : A →ₗ[R] A) :
    gradedAntiCommutator d δ = TauCeti.gradedEndBracket 1 (-1) d δ := by
  ext a; rw [gradedAntiCommutator_apply, TauCeti.gradedEndBracket_apply]
  have hneg : ((1 * (-1 : ℤ) : ℤ)).negOnePow = -1 := by decide
  rw [hneg, Units.neg_smul, one_smul, sub_neg_eq_add]

/-- `d ∘ₗ δ + δ ∘ₗ d` for degree-`1` and degree-`(-1)` graded derivations has degree `0`. -/
theorem isGradedDerivation_gradedAntiCommutator {R A : Type*} [Ring R] [Ring A] [Module R A]
    {𝒜 : ℤ → Submodule R A} {d δ : A →ₗ[R] A} (hd : TauCeti.IsGradedDerivation 𝒜 1 d)
    (hδ : TauCeti.IsGradedDerivation 𝒜 (-1) δ) :
    TauCeti.IsGradedDerivation 𝒜 0 (gradedAntiCommutator d δ) := by
  rw [gradedAntiCommutator_eq_gradedEndBracket]
  simpa only [add_neg_cancel] using hd.gradedEndBracket hδ

/-- Every degree-`0` `ℤ`-graded derivation is an even superderivation of `parityGrading 𝒜`. -/
theorem isEvenSuperderivation_parityGrading_of_isGradedDerivation_zero {R A : Type*} [CommRing R]
    [Ring A] [Module R A] {𝒜 : ℤ → Submodule R A} [DirectSum.Decomposition 𝒜] {D : A →ₗ[R] A}
    (hD : TauCeti.IsGradedDerivation 𝒜 0 D) :
    IsEvenSuperderivation (TauCeti.parityGrading 𝒜) D := by
  rw [isEvenSuperderivation_iff]; refine ⟨?_, fun u v ↦ ?_⟩
  · simpa only [map_zero] using hD.isHomogeneous.coarsenGrading (Int.castAddHom (ZMod 2))
  · induction u using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous p u =>
      simpa only [zero_mul, Int.negOnePow_zero, one_smul] using hD.leibniz u.2 v
    | add _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul, add_mul]; abel

/-- Every `ℤ`-graded derivation of odd degree `q` is an odd superderivation of `parityGrading 𝒜`. -/
theorem isSuperderivation_parityGrading_one_of_isGradedDerivation {R A : Type*} [Semiring R]
    [Ring A] [Module R A] {𝒜 : ℤ → Submodule R A} {q : ℤ} (hq : Odd q) {D : A →ₗ[R] A}
    (hD : TauCeti.IsGradedDerivation 𝒜 q D) :
    IsSuperderivation (TauCeti.parityGrading 𝒜) 1 D := by
  obtain ⟨k, rfl⟩ := hq
  refine isSuperderivation_parityGrading_of_isHomogeneous_of_leibniz hD.isHomogeneous ?_ ?_
  · have h2 : (2 : ZMod 2) = 0 := by decide
    simp [Int.cast_add, Int.cast_mul, h2]
  · intro p a ha b
    have hpow : ((2 * k + 1) * p).negOnePow = p.negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨k * p, by ring⟩
    simpa only [hpow] using hD.leibniz ha b

section GradedDiffAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℤ → Submodule R A)
  [GradedAlgebra 𝒜] [TauCeti.IsGradedCommutative 𝒜]

/-- Lie superalgebra on `(A, TauCeti.parityGrading 𝒜)` induced by `d ∘ₗ δ + δ ∘ₗ d`. -/
@[instance_reducible] noncomputable def lieSuperalgebraOfGradedAntiCommutator
    {d δ : A →ₗ[R] A} (hd : TauCeti.IsGradedDerivation 𝒜 1 d)
    (hδ : TauCeti.IsGradedDerivation 𝒜 (-1) δ) :
    LieSuperalgebra R (TauCeti.parityGrading 𝒜) :=
  lieSuperalgebraOfEvenDerivation <|
    isEvenSuperderivation_parityGrading_of_isGradedDerivation_zero <|
      isGradedDerivation_gradedAntiCommutator hd hδ
theorem lieSuperalgebraOfGradedAntiCommutator_bracket {d δ : A →ₗ[R] A}
    (hd : TauCeti.IsGradedDerivation 𝒜 1 d) (hδ : TauCeti.IsGradedDerivation 𝒜 (-1) δ) :
    @LieSuperalgebra.bracket R A _ _ _ (TauCeti.parityGrading 𝒜) _
        (lieSuperalgebraOfGradedAntiCommutator 𝒜 hd hδ) =
      derivationSuperbracket (gradedAntiCommutator d δ) :=
  lieSuperalgebraOfEvenDerivation_bracket _

/-- `(A, TauCeti.parityGrading 𝒜)` with `d ∘ₗ δ + δ ∘ₗ d` is a transposed Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_of_gradedAntiCommutator {d δ : A →ₗ[R] A}
    (hd : TauCeti.IsGradedDerivation 𝒜 1 d) (hδ : TauCeti.IsGradedDerivation 𝒜 (-1) δ) :
    @IsTransposedPoissonSuperalgebra R A _ _ _ _ _ (TauCeti.parityGrading 𝒜) _ _ _
      (lieSuperalgebraOfGradedAntiCommutator 𝒜 hd hδ) :=
  isTransposedPoissonSuperalgebra_of_evenDerivation _

/-- Specialization to a commutative DG `R`-algebra `(𝒜, d)` and degree-`(-1)` derivation `δ`. -/
theorem isTransposedPoissonSuperalgebra_of_isCommDGAlgebra {d δ : A →ₗ[R] A}
    (hA : TauCeti.IsCommDGAlgebra 𝒜 d) (hδ : TauCeti.IsGradedDerivation 𝒜 (-1) δ) :
    @IsTransposedPoissonSuperalgebra R A _ _ _ _ _ (TauCeti.parityGrading 𝒜) _ _ _
      (lieSuperalgebraOfGradedAntiCommutator 𝒜
        (TauCeti.isDGAlgebra_iff_isGradedDerivation_and_sq_zero.mp hA.isDGAlgebra).1 hδ) :=
  isTransposedPoissonSuperalgebra_of_gradedAntiCommutator 𝒜 _ hδ

end GradedDiffAlgebra

end GradedDiffConstruction

/-! ### 2. Total Algebra of Smooth Differential Forms `Ω(M)` -/

section TotalSmoothFormDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Total algebra `Ω(M) = ⨁ k : ℕ, Ω^k(M)` of smooth real-valued differential forms on `M`,
wrapped to avoid global `DirectSum` or `SmoothForm` instances. -/
@[ext]
structure TotalSmoothForm (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] where
  /-- Underlying external direct sum of homogeneous smooth differential forms. -/
  toDirectSum : ⨁ k : ℕ, SmoothForm I M ℝ k

end TotalSmoothFormDef

section SmoothFormGradedAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

private lemma smoothForm_heq_of_apply_eq {a b : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ b)
    (hφ : ∀ x (v : Fin a → TangentSpace I x), φ.1 x v = ψ.1 x (v ∘ Fin.cast h.symm)) :
    HEq φ ψ := by
  subst b; exact heq_of_eq <| Subtype.ext <| funext fun x ↦ by ext v; simpa using hφ x v

private lemma smoothForm_wedge_comm_sigma {k l : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    GradedMonoid.mk _ (SmoothForm.wedge φ ψ) =
      GradedMonoid.mk _ ((-1 : ℝ) ^ (k * l) • SmoothForm.wedge ψ φ) := by
  refine Sigma.ext (Nat.add_comm k l) <|
    smoothForm_heq_of_apply_eq (Nat.add_comm k l) _ _ fun x v ↦ ?_
  have h : (SmoothForm.wedge φ ψ).1 x v =
      ((-1 : ℝ) ^ (k * l) • SmoothForm.wedge ψ φ).1 x (v ∘ Fin.cast (Nat.add_comm l k)) := by
    simpa only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply]
      using SmoothForm.wedge_comm φ ψ x v
  exact h

private lemma smoothForm_wedge_one {k : ℕ} (φ : SmoothForm I M ℝ k) :
    SmoothForm.wedge φ (SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = φ := by
  apply Subtype.ext; funext x; ext v; rw [SmoothForm.wedge_apply_zero_right]
  simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

private lemma smoothForm_const_wedge {k : ℕ} (r : ℝ) (φ : SmoothForm I M ℝ k) :
    GradedMonoid.mk _ (SmoothForm.wedge (r • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) φ) =
      GradedMonoid.mk _ (r • φ) := by
  simpa [smoothForm_wedge_one] using
    smoothForm_wedge_comm_sigma (r • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) φ

/-- Local graded multiplication on `SmoothForm I M ℝ` given by the wedge product. -/
noncomputable local instance instGMulSmoothForm : GradedMonoid.GMul (SmoothForm I M ℝ) where
  mul a b := SmoothForm.wedge a b
/-- Local graded unit on `SmoothForm I M ℝ` given by the constant `0`-form `1`. -/
noncomputable local instance instGOneSmoothForm : GradedMonoid.GOne (SmoothForm I M ℝ) where
  one := SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)

/-- Local graded monoid structure on `SmoothForm I M ℝ` via the wedge product. -/
noncomputable local instance instGMonoidSmoothForm :
    GradedMonoid.GMonoid (SmoothForm I M ℝ) where
  toGMul := instGMulSmoothForm
  toGOne := instGOneSmoothForm
  one_mul a := by
    change GradedMonoid.mk _ (SmoothForm.wedge (SmoothForm.ofFunction 1) a.2) =
      GradedMonoid.mk a.1 a.2
    simpa only [one_smul] using smoothForm_const_wedge (1 : ℝ) a.2
  mul_one a := by
    refine Sigma.ext (Nat.add_zero a.1) <|
      smoothForm_heq_of_apply_eq (Nat.add_zero a.1) _ _ fun _ _ ↦ ?_
    change (SmoothForm.wedge a.2 (SmoothForm.ofFunction 1)).1 _ _ = _
    rw [smoothForm_wedge_one]; rfl
  mul_assoc a b c := by
    exact Sigma.ext (Nat.add_assoc a.1 b.1 c.1) <|
      smoothForm_heq_of_apply_eq (Nat.add_assoc a.1 b.1 c.1) _ _
        (SmoothForm.wedge_assoc_apply a.2 b.2 c.2)

/-- Local graded ring structure on `SmoothForm I M ℝ`. -/
noncomputable local instance instGRingSmoothForm : DirectSum.GRing (SmoothForm I M ℝ) where
  toGMonoid := instGMonoidSmoothForm
  mul_zero _ := map_zero _; zero_mul _ := LinearMap.map_zero₂ _ _
  mul_add _ _ _ := map_add _ _ _; add_mul _ _ _ := LinearMap.map_add₂ _ _ _ _
  natCast n := (n : ℝ) • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)
  natCast_zero := by simp
  natCast_succ n := by simp [Nat.cast_add, add_smul]; rfl
  intCast n := (n : ℝ) • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat n := by rw [Int.cast_negSucc]; exact neg_smul ((n + 1 : ℕ) : ℝ) _

/-- Local graded `ℝ`-algebra structure on `SmoothForm I M ℝ`. -/
noncomputable local instance instGAlgebraSmoothForm :
    DirectSum.GAlgebra ℝ (SmoothForm I M ℝ) where
  toFun := { toFun := fun r ↦ r • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯),
             map_zero' := zero_smul _ _, map_add' := fun _ _ ↦ add_smul _ _ _ }
  map_one := one_smul _ _
  map_mul r s := by
    refine congrArg (GradedMonoid.mk 0) ?_
    change (r * s : ℝ) • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) =
      SmoothForm.wedge (r • SmoothForm.ofFunction 1) (s • SmoothForm.ofFunction 1)
    rw [LinearMap.map_smul, LinearMap.map_smul₂, smoothForm_wedge_one, smul_smul, mul_comm]
  commutes r a := by
    change GradedMonoid.mk (0 + a.1) (SmoothForm.wedge (r • SmoothForm.ofFunction 1) a.2) =
      GradedMonoid.mk (a.1 + 0) (SmoothForm.wedge a.2 (r • SmoothForm.ofFunction 1))
    simpa only [zero_mul, pow_zero, one_smul] using
      smoothForm_wedge_comm_sigma (r • SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) a.2
  smul_def r a := by exact (smoothForm_const_wedge r a.2).symm

section TotalSmoothFormAlgebra

open TotalSmoothForm (ext)

/-- Unital associative `ℝ`-algebra ring structure on `TotalSmoothForm I M`. -/
noncomputable instance instRingTotalSmoothForm : Ring (TotalSmoothForm I M) where
  add a b := ⟨a.toDirectSum + b.toDirectSum⟩; zero := ⟨0⟩; one := ⟨1⟩
  neg a := ⟨-a.toDirectSum⟩; sub a b := ⟨a.toDirectSum - b.toDirectSum⟩
  nsmul n a := ⟨n • a.toDirectSum⟩; zsmul n a := ⟨n • a.toDirectSum⟩
  mul a b := ⟨a.toDirectSum * b.toDirectSum⟩; npow n a := ⟨a.toDirectSum ^ n⟩
  natCast n := ⟨(n : ⨁ k : ℕ, SmoothForm I M ℝ k)⟩
  intCast n := ⟨(n : ⨁ k : ℕ, SmoothForm I M ℝ k)⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul a.toDirectSum n); zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toDirectSum)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toDirectSum)
  neg_add_cancel _ := ext (neg_add_cancel _); add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); left_distrib _ _ _ := ext (mul_add _ _ _)
  right_distrib _ _ _ := ext (add_mul _ _ _); zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _); mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  npow_zero _ := ext (pow_zero _); npow_succ _ _ := ext (pow_succ _ _)
  natCast_zero := ext Nat.cast_zero; intCast_ofNat n := ext (Int.cast_natCast n)
  natCast_succ n := ext <| by change (↑(n + 1) : ⨁ k : ℕ, SmoothForm I M ℝ k) = ↑n + 1; simp
  intCast_negSucc n := ext (Int.cast_negSucc n)

/-- Unital associative `ℝ`-algebra structure on `TotalSmoothForm I M`. -/
noncomputable instance instAlgebraTotalSmoothForm : Algebra ℝ (TotalSmoothForm I M) where
  smul r a := ⟨r • a.toDirectSum⟩
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap ℝ (⨁ k : ℕ, SmoothForm I M ℝ k) r⟩
      map_one' := ext (map_one _), map_mul' := fun _ _ ↦ ext (map_mul _ _ _)
      map_zero' := ext (map_zero _), map_add' := fun _ _ ↦ ext (map_add _ _ _) }
  commutes' r a := ext (Algebra.commutes r a.toDirectSum)
  smul_def' r a := ext (Algebra.smul_def r a.toDirectSum)

end TotalSmoothFormAlgebra

namespace TotalSmoothForm

/-- Canonical embedding `Ω^k(M) →ₗ[ℝ] Ω(M)` of homogeneous smooth `k`-forms. -/
noncomputable def ofForm {k : ℕ} : SmoothForm I M ℝ k →ₗ[ℝ] TotalSmoothForm I M where
  toFun φ := ⟨DirectSum.of (SmoothForm I M ℝ) k φ⟩
  map_add' _ _ := TotalSmoothForm.ext (map_add (DirectSum.of (SmoothForm I M ℝ) k) _ _)
  map_smul' _ _ := TotalSmoothForm.ext (map_smul (DirectSum.lof ℝ ℕ (SmoothForm I M ℝ) k) _ _)

theorem ofForm_def {k : ℕ} (φ : SmoothForm I M ℝ k) :
    ofForm φ = ⟨DirectSum.of (SmoothForm I M ℝ) k φ⟩ := by rfl
theorem ofForm_injective {k : ℕ} :
    Function.Injective (ofForm (I := I) (M := M) (k := k)) := fun _ _ h ↦
  DirectSum.of_injective k (congrArg toDirectSum h)
@[simp, grind =] theorem ofForm_inj {k : ℕ} {φ ψ : SmoothForm I M ℝ k} :
    ofForm φ = ofForm ψ ↔ φ = ψ := ofForm_injective.eq_iff
theorem ofForm_add {k : ℕ} (φ ψ : SmoothForm I M ℝ k) :
    ofForm (φ + ψ) = ofForm φ + ofForm ψ := map_add _ φ ψ
theorem ofForm_smul {k : ℕ} (c : ℝ) (φ : SmoothForm I M ℝ k) :
    ofForm (c • φ) = c • ofForm φ := map_smul _ c φ
theorem ofForm_zero (k : ℕ) : ofForm (0 : SmoothForm I M ℝ k) = 0 := map_zero _

/-- The product of two embedded homogeneous smooth forms is the embedded wedge product. -/
@[simp, grind =] theorem ofForm_mul_ofForm {k l : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    ofForm φ * ofForm ψ = ofForm (φ.wedge ψ) := TotalSmoothForm.ext (DirectSum.of_mul_of φ ψ)

/-- The multiplicative unit of `TotalSmoothForm I M` is the embedded constant `0`-form `1`. -/
@[simp, grind =] theorem ofForm_one :
    ofForm (SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = (1 : TotalSmoothForm I M) := by
  apply TotalSmoothForm.ext; rfl

/-- Graded commutativity of homogeneous forms inside `TotalSmoothForm I M`. -/
theorem ofForm_mul_comm {k l : ℕ} (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
    ofForm φ * ofForm ψ = (-1 : ℝ) ^ (k * l) • (ofForm ψ * ofForm φ) := by
  rw [ofForm_mul_ofForm, ofForm_mul_ofForm, ← ofForm_smul]
  exact TotalSmoothForm.ext <| DirectSum.of_eq_of_gradedMonoid_eq (smoothForm_wedge_comm_sigma φ ψ)

/-- Induction principle on `TotalSmoothForm I M` by reduction to `TotalSmoothForm.ofForm`. -/
theorem induction_ofForm {motive : TotalSmoothForm I M → Prop} (zero : motive 0)
    (ofForm_mem : ∀ (k : ℕ) (φ : SmoothForm I M ℝ k), motive (ofForm φ))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : TotalSmoothForm I M) :
    motive x := by
  rcases x with ⟨s⟩; induction s using DirectSum.induction_on with
  | zero => exact zero | of k φ => exact ofForm_mem k φ
  | add _ _ hx hy => exact add _ _ hx hy

/-- Extensionality for `ℝ`-linear maps out of `TotalSmoothForm I M` on homogeneous forms. -/
theorem ext_ofForm {N : Type*} [AddCommMonoid N] [Module ℝ N]
    {f g : TotalSmoothForm I M →ₗ[ℝ] N}
    (h : ∀ (k : ℕ) (φ : SmoothForm I M ℝ k), f (ofForm φ) = g (ofForm φ)) : f = g := by
  ext x; induction x using induction_ofForm with
  | zero => simp | ofForm_mem k φ => exact h k φ | add _ _ hx hy => simp [hx, hy]

/-- Universal `ℝ`-linear map out of `TotalSmoothForm I M` determined on homogeneous `k`-forms. -/
noncomputable def lift {N : Type*} [AddCommMonoid N] [Module ℝ N]
    (f : ∀ k : ℕ, SmoothForm I M ℝ k →ₗ[ℝ] N) : TotalSmoothForm I M →ₗ[ℝ] N :=
  (DirectSum.toModule ℝ ℕ N f).comp
    ({ toFun := toDirectSum, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      TotalSmoothForm I M →ₗ[ℝ] ⨁ k : ℕ, SmoothForm I M ℝ k)
@[simp, grind =] theorem lift_ofForm {N : Type*} [AddCommMonoid N] [Module ℝ N]
    (f : ∀ k : ℕ, SmoothForm I M ℝ k →ₗ[ℝ] N) {k : ℕ} (φ : SmoothForm I M ℝ k) :
    lift f (ofForm φ) = f k φ := DirectSum.toModule_lof ℝ k φ

end TotalSmoothForm

open TotalSmoothForm (ofForm)

variable (I M) in
/-- Internal `ℕ`-grading on `TotalSmoothForm I M`. -/
noncomputable def totalSmoothFormNatGrading (k : ℕ) : Submodule ℝ (TotalSmoothForm I M) :=
  LinearMap.range (ofForm (I := I) (M := M) (k := k))

@[simp, grind =] theorem mem_totalSmoothFormNatGrading_iff {k : ℕ} {x : TotalSmoothForm I M} :
    x ∈ totalSmoothFormNatGrading I M k ↔ ∃ φ : SmoothForm I M ℝ k, ofForm φ = x :=
  LinearMap.mem_range
theorem ofForm_mem_natGrading {k : ℕ} (φ : SmoothForm I M ℝ k) :
    ofForm φ ∈ totalSmoothFormNatGrading I M k := ⟨φ, rfl⟩

/-- Internal `ℕ`-graded algebra structure on `TotalSmoothForm I M`. -/
noncomputable instance instGradedAlgebraTotalSmoothFormNatGrading :
    GradedAlgebra (totalSmoothFormNatGrading I M) :=
  let toDS : TotalSmoothForm I M →ₗ[ℝ] ⨁ k : ℕ, SmoothForm I M ℝ k :=
    ⟨⟨TotalSmoothForm.toDirectSum, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  { toDecomposition := TauCeti.DirectSum.Decomposition.restrict
      (DirectSum.summand ℝ (SmoothForm I M ℝ)) (totalSmoothFormNatGrading I M) toDS
      (fun _ _ ↦ TotalSmoothForm.ext)
      (fun _ _ ↦ by
        rw [mem_totalSmoothFormNatGrading_iff, DirectSum.mem_summand]
        exact exists_congr fun _ ↦ ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ TotalSmoothForm.ext h⟩)
      (fun k x ↦ ⟨⟨(DirectSum.decompose (DirectSum.summand ℝ (SmoothForm I M ℝ))
        (toDS x) k).1⟩, rfl⟩)
    one_mem := mem_totalSmoothFormNatGrading_iff.mpr
      ⟨SmoothForm.ofFunction 1, TotalSmoothForm.ofForm_one⟩
    mul_mem := by rintro k l _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩; simp [TotalSmoothForm.ofForm_mul_ofForm] }

variable (I M) in
/-- Parity-coarsened `ZMod 2`-grading on `TotalSmoothForm I M`. -/
noncomputable abbrev totalSmoothFormGrading : ZMod 2 → Submodule ℝ (TotalSmoothForm I M) :=
  TauCeti.coarsenGrading (totalSmoothFormNatGrading I M) (Nat.castAddMonoidHom (ZMod 2))

@[simp] theorem ofForm_mem_grading {k : ℕ} (φ : SmoothForm I M ℝ k) :
    ofForm φ ∈ totalSmoothFormGrading I M (k : ZMod 2) :=
  TauCeti.mem_coarsenGrading_of_mem (Nat.castAddMonoidHom (ZMod 2)) (ofForm_mem_natGrading φ)

private lemma koszulSign_natCast_smul {A : Type*} [AddCommGroup A] [Module ℝ A]
    (k l : ℕ) (x : A) :
    koszulSign (k : ZMod 2) (l : ZMod 2) • x = (-1 : ℝ) ^ (k * l) • x := by
  have hev (n : ℕ) : (n : ZMod 2) = 0 ↔ Even n := by rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  have hod (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
    rw [← Nat.not_even_iff_odd, ← hev]
    rcases eq_zero_or_eq_one (n : ZMod 2) with h | h <;> simp [h]
  rcases eq_zero_or_eq_one (k : ZMod 2) with hk | hk <;>
    rcases eq_zero_or_eq_one (l : ZMod 2) with hl | hl <;>
    simp only [hk, hl, koszulSign_zero_left, koszulSign_zero_right, koszulSign_one_one,
      Units.neg_smul, one_smul]
  · rw [((hev k).mp hk).mul_right l |>.neg_one_pow, one_smul]
  · rw [((hev k).mp hk).mul_right l |>.neg_one_pow, one_smul]
  · rw [((hev l).mp hl).mul_left k |>.neg_one_pow, one_smul]
  · rw [(((hod k).mp hk).mul ((hod l).mp hl)).neg_one_pow, neg_one_smul]

/-- `(TotalSmoothForm I M, totalSmoothFormGrading I M)` is a supercommutative `ℝ`-algebra. -/
instance instIsSuperCommutativeTotalSmoothFormGrading :
    IsSuperCommutative (totalSmoothFormGrading I M) where
  mul_comm_koszul {i j a b} ha hb := by
    refine TauCeti.coarsenGrading_induction (motive := fun x ↦ x * b = koszulSign i j • (b * x))
      ha (fun k hk x hx ↦ ?_) (by simp) fun _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy, smul_add]
    refine TauCeti.coarsenGrading_induction (motive := fun y ↦ x * y = koszulSign i j • (y * x))
      hb (fun l hl y hy ↦ ?_) (by simp) fun _ _ hu hv ↦ by rw [mul_add, add_mul, hu, hv, smul_add]
    rcases mem_totalSmoothFormNatGrading_iff.mp hx with ⟨φ, rfl⟩
    rcases mem_totalSmoothFormNatGrading_iff.mp hy with ⟨ψ, rfl⟩
    have hk' : (k : ZMod 2) = i := hk; have hl' : (l : ZMod 2) = j := hl
    rw [← hk', ← hl', koszulSign_natCast_smul, TotalSmoothForm.ofForm_mul_comm]

private lemma smoothForm_ofFunction_wedge_ofFunction (f g : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.wedge (SmoothForm.ofFunction f) (SmoothForm.ofFunction g) =
      SmoothForm.ofFunction (f * g) := by
  apply Subtype.ext; funext x; ext v; rw [SmoothForm.wedge_apply_zero_right]
  simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]

private noncomputable def zeroFormToSmoothFun (φ : SmoothForm I M ℝ 0) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y ↦ φ.1 y 0,
    TauCeti.isSmoothForm_ofFunction_iff.mp (RoughForm.eq_ofFunction φ.1 ▸ φ.isSmoothForm)⟩

variable (I M) in
/-- Canonical `ℝ`-algebra isomorphism `C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] ↥(totalSmoothFormNatGrading I M 0)`. -/
noncomputable def totalSmoothFormZeroEquiv :
    C^∞⟮I, M; ℝ⟯ ≃ₐ[ℝ] ↥(totalSmoothFormNatGrading I M 0) where
  toFun f := ⟨ofForm (SmoothForm.ofFunction f), ofForm_mem_natGrading _⟩
  invFun x := zeroFormToSmoothFun (x.1.toDirectSum 0)
  left_inv f := by
    ext y
    have h0 : (ofForm (SmoothForm.ofFunction f)).toDirectSum 0 = SmoothForm.ofFunction f := by
      rw [TotalSmoothForm.ofForm_def]; exact DirectSum.of_eq_same 0 _
    change zeroFormToSmoothFun ((ofForm (SmoothForm.ofFunction f)).toDirectSum 0) y = f y
    rw [h0]; exact congrFun (SmoothForm.ofFunction_apply_zero f) y
  right_inv x := Subtype.ext <| by
    rcases mem_totalSmoothFormNatGrading_iff.mp x.2 with ⟨φ, hφ⟩
    have hx0 : x.1.toDirectSum 0 = φ := by
      rw [← hφ, TotalSmoothForm.ofForm_def]; exact DirectSum.of_eq_same 0 φ
    change ofForm (SmoothForm.ofFunction (zeroFormToSmoothFun (x.1.toDirectSum 0))) = x.1
    rw [hx0, ← hφ]; congr 1; apply Subtype.ext; rw [SmoothForm.coe_ofFunction]
    exact (RoughForm.eq_ofFunction φ.1).symm
  map_mul' f g := Subtype.ext <| by
    change ofForm (SmoothForm.ofFunction (f * g)) = ofForm _ * ofForm _
    rw [TotalSmoothForm.ofForm_mul_ofForm, smoothForm_ofFunction_wedge_ofFunction]
  map_add' f g := Subtype.ext <| by
    change ofForm (SmoothForm.ofFunction (f + g)) = ofForm _ + ofForm _
    simp only [← SmoothForm.ofFunctionLinearMap_apply, map_add]
  commutes' r := Subtype.ext <| by
    change ofForm (SmoothForm.ofFunction (algebraMap ℝ C^∞⟮I, M; ℝ⟯ r)) =
      algebraMap ℝ (TotalSmoothForm I M) r
    rw [Algebra.algebraMap_eq_smul_one, ← SmoothForm.ofFunctionLinearMap_apply, map_smul,
      SmoothForm.ofFunctionLinearMap_apply, TotalSmoothForm.ofForm_smul,
      TotalSmoothForm.ofForm_one, Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem coe_totalSmoothFormZeroEquiv_apply (f : C^∞⟮I, M; ℝ⟯) :
    (totalSmoothFormZeroEquiv I M f : TotalSmoothForm I M) =
      ofForm (SmoothForm.ofFunction f) := by rfl
@[simp, grind =] theorem totalSmoothFormZeroEquiv_symm_ofForm (f : C^∞⟮I, M; ℝ⟯) :
    (totalSmoothFormZeroEquiv I M).symm
      ⟨ofForm (SmoothForm.ofFunction f), ofForm_mem_natGrading _⟩ = f :=
  (totalSmoothFormZeroEquiv I M).symm_apply_apply f

end SmoothFormGradedAlgebra

/-! ### 3. Cartan Operators, Transposed Poisson Structure, and Degree-0 Reduction -/

section CartanOperators

open TotalSmoothForm (ofForm)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma ofForm_linearEquivCast [IsManifold I 1 M] {a b : ℕ} (h : a = b)
    (φ : SmoothForm I M ℝ a) :
    ofForm (LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) h φ) = ofForm φ := by
  subst h; rfl

private lemma isSuperderivation_one_of_ofForm [IsManifold I 1 M]
    (f : TotalSmoothForm I M →ₗ[ℝ] TotalSmoothForm I M)
    (hdeg : ∀ (k : ℕ) (φ : SmoothForm I M ℝ k),
      f (ofForm φ) ∈ totalSmoothFormGrading I M ((k : ZMod 2) + 1))
    (hleib : ∀ (k l : ℕ) (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l),
      f (ofForm (φ.wedge ψ)) =
        f (ofForm φ) * ofForm ψ + (-1 : ℝ) ^ k • (ofForm φ * f (ofForm ψ))) :
    IsSuperderivation (totalSmoothFormGrading I M) 1 f := by
  rw [isSuperderivation_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i a ha b ↦ ?_⟩
  · refine TauCeti.coarsenGrading_induction
      (motive := fun y ↦ f y ∈ totalSmoothFormGrading I M (i + 1)) hx
      (fun k hk y hy ↦ ?_) (by simp) fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv
    rcases mem_totalSmoothFormNatGrading_iff.mp hy with ⟨φ, rfl⟩
    have hk' : (k : ZMod 2) = i := hk; simpa only [← hk'] using hdeg k φ
  · refine TauCeti.coarsenGrading_induction
      (motive := fun u ↦ f (u * b) = f u * b + koszulSign 1 i • (u * f b)) ha
      (fun k hk u hu ↦ ?_) (by simp) fun _ _ h₁ h₂ ↦ by
        rw [add_mul, map_add, h₁, h₂, map_add, add_mul, add_mul, smul_add]; abel
    rcases mem_totalSmoothFormNatGrading_iff.mp hu with ⟨φ, rfl⟩
    have hk' : (k : ZMod 2) = i := hk
    induction b using TotalSmoothForm.induction_ofForm with
    | zero => simp
    | ofForm_mem l ψ =>
      have hneg : koszulSign (1 : ZMod 2) (k : ZMod 2) • (ofForm φ * f (ofForm ψ)) =
          (-1 : ℝ) ^ k • (ofForm φ * f (ofForm ψ)) := by
        simpa only [Nat.cast_one, one_mul] using koszulSign_natCast_smul 1 k _
      rw [TotalSmoothForm.ofForm_mul_ofForm, ← hk', hneg]; exact hleib k l φ ψ
    | add _ _ hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add, smul_add]; abel

section ExtDeriv

variable (I M) [IsManifold I 2 M]

/-- Total exterior derivative `d : Ω(M) →ₗ[ℝ] Ω(M)`. -/
noncomputable def totalExtDeriv : TotalSmoothForm I M →ₗ[ℝ] TotalSmoothForm I M :=
  TotalSmoothForm.lift fun k ↦ ofForm.comp (mextDerivₗ I k)
theorem totalExtDeriv_def :
    totalExtDeriv I M = TotalSmoothForm.lift fun k ↦ ofForm.comp (mextDerivₗ I k) := by rfl
@[simp, grind =] theorem totalExtDeriv_ofForm {k : ℕ} (φ : SmoothForm I M ℝ k) :
    totalExtDeriv I M (ofForm φ) = ofForm (mextDerivₗ I k φ) := TotalSmoothForm.lift_ofForm _ φ

/-- `totalExtDeriv` is an odd superderivation of `TotalSmoothForm I M`. -/
theorem isSuperderivation_totalExtDeriv :
    IsSuperderivation (totalSmoothFormGrading I M) 1 (totalExtDeriv I M) := by
  refine isSuperderivation_one_of_ofForm (totalExtDeriv I M) (fun k φ ↦ ?_) fun k l φ ψ ↦ ?_
  · rw [totalExtDeriv_ofForm]
    simpa only [Nat.cast_add, Nat.cast_one] using ofForm_mem_grading (mextDerivₗ I k φ)
  · rw [totalExtDeriv_ofForm, SmoothForm.mextDerivₗ_wedge, TotalSmoothForm.ofForm_add,
      TotalSmoothForm.ofForm_smul, ofForm_linearEquivCast, ofForm_linearEquivCast,
      totalExtDeriv_ofForm, totalExtDeriv_ofForm, TotalSmoothForm.ofForm_mul_ofForm,
      TotalSmoothForm.ofForm_mul_ofForm]

end ExtDeriv

section Interior

variable [IsManifold I 1 M] (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

private lemma interior_wedge_zero_left {l' : ℕ} (φ : SmoothForm I M ℝ 0)
    (ψ : SmoothForm I M ℝ (l' + 1)) : (φ.wedge ψ).interior X = φ.wedge (ψ.interior X) := by
  have hφ : φ.1 = RoughForm.ofFunction I (fun y ↦ φ.1 y 0) := RoughForm.eq_ofFunction φ.1
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.interior_apply, SmoothForm.coe_wedge, SmoothForm.coe_wedge, hφ,
    RoughForm.ofFunction_wedge_apply, RoughForm.ofFunction_wedge_apply, SmoothForm.interior_apply]
  congr 2; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma interior_wedge_zero_right {k' : ℕ} (φ : SmoothForm I M ℝ (k' + 1))
    (ψ : SmoothForm I M ℝ 0) : (φ.wedge ψ).interior X = (φ.interior X).wedge ψ := by
  apply Subtype.ext; funext x; ext v; rw [SmoothForm.interior_apply,
    SmoothForm.wedge_apply_zero_right, SmoothForm.wedge_apply_zero_right, SmoothForm.interior_apply]

private lemma interior_wedge_succ_succ {k' l' : ℕ} (φ : SmoothForm I M ℝ (k' + 1))
    (ψ : SmoothForm I M ℝ (l' + 1)) :
    (φ.wedge ψ).interior X =
      LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M ℝ q) (by omega)
        ((φ.interior X).wedge ψ) + (-1 : ℝ) ^ (k' + 1) • (φ.wedge (ψ.interior X)) := by
  apply Subtype.ext; funext x; ext v
  simpa only [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm, Pi.add_apply,
    Pi.smul_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    SmoothForm.cast_apply, SmoothForm.coe_interior, SmoothForm.coe_wedge] using
    RoughForm.interior_wedge_apply X φ.1 ψ.1 x v

include X in
private noncomputable def interiorAt : ∀ k : ℕ, SmoothForm I M ℝ k →ₗ[ℝ] TotalSmoothForm I M
  | 0 => 0
  | k + 1 => ofForm.comp
      ({ toFun := fun φ ↦ φ.interior X, map_add' := fun _ _ ↦ SmoothForm.interior_add _ _ X,
         map_smul' := fun _ _ ↦ SmoothForm.interior_smul _ _ X } :
        SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k)

/-- Total interior product (contraction) `i_X : Ω(M) →ₗ[ℝ] Ω(M)` along `X`. -/
noncomputable def totalInterior : TotalSmoothForm I M →ₗ[ℝ] TotalSmoothForm I M :=
  TotalSmoothForm.lift (interiorAt X)
@[simp, grind =] theorem totalInterior_ofForm_zero (φ : SmoothForm I M ℝ 0) :
    totalInterior X (ofForm φ) = 0 := by rw [totalInterior, TotalSmoothForm.lift_ofForm]; rfl
@[simp, grind =] theorem totalInterior_ofForm_succ {k : ℕ} (φ : SmoothForm I M ℝ (k + 1)) :
    totalInterior X (ofForm φ) = ofForm (φ.interior X) :=
  TotalSmoothForm.lift_ofForm (interiorAt X) φ

/-- `totalInterior X` is an odd superderivation of `TotalSmoothForm I M`. -/
theorem isSuperderivation_totalInterior :
    IsSuperderivation (totalSmoothFormGrading I M) 1 (totalInterior X) := by
  refine isSuperderivation_one_of_ofForm (totalInterior X) (fun k φ ↦ ?_) fun k l φ ψ ↦ ?_
  · cases k with
    | zero => rw [totalInterior_ofForm_zero]; exact Submodule.zero_mem _
    | succ k' =>
      have h1 : (1 : ZMod 2) + 1 = 0 := by decide
      have hk : (k' : ZMod 2) = ((k' + 1 : ℕ) : ZMod 2) + 1 := by simp [add_assoc, h1]
      rw [totalInterior_ofForm_succ]; simpa only [hk] using ofForm_mem_grading (φ.interior X)
  · cases k with
    | zero => cases l with
      | zero => simp
      | succ l' =>
        rw [totalInterior_ofForm_succ X (k := 0 + l'), totalInterior_ofForm_zero, zero_mul,
          zero_add (M := TotalSmoothForm I M), totalInterior_ofForm_succ,
          TotalSmoothForm.ofForm_mul_ofForm, pow_zero, one_smul]
        exact congrArg ofForm (interior_wedge_zero_left X φ ψ)
    | succ k' => cases l with
      | zero =>
        rw [totalInterior_ofForm_succ X (k := k'), totalInterior_ofForm_succ,
          totalInterior_ofForm_zero, mul_zero, smul_zero, add_zero (M := TotalSmoothForm I M),
          TotalSmoothForm.ofForm_mul_ofForm]
        exact congrArg ofForm (interior_wedge_zero_right X φ ψ)
      | succ l' =>
        rw [totalInterior_ofForm_succ X (k := k' + 1 + l'), totalInterior_ofForm_succ,
          totalInterior_ofForm_succ, TotalSmoothForm.ofForm_mul_ofForm,
          TotalSmoothForm.ofForm_mul_ofForm, interior_wedge_succ_succ, TotalSmoothForm.ofForm_add,
          TotalSmoothForm.ofForm_smul, ofForm_linearEquivCast]

end Interior

section LieDeriv

variable [IsManifold I ∞ M] (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)

/-- Total Lie derivative `ℒ_X : Ω(M) →ₗ[ℝ] Ω(M)` along a smooth vector field `X`. -/
noncomputable def totalLieDeriv : TotalSmoothForm I M →ₗ[ℝ] TotalSmoothForm I M :=
  TotalSmoothForm.lift fun _ ↦ ofForm.comp (SmoothForm.lieDeriv X)
theorem totalLieDeriv_def :
    totalLieDeriv X = TotalSmoothForm.lift fun _ ↦ ofForm.comp (SmoothForm.lieDeriv X) := by rfl
@[simp, grind =] theorem totalLieDeriv_ofForm {k : ℕ} (φ : SmoothForm I M ℝ k) :
    totalLieDeriv X (ofForm φ) = ofForm (SmoothForm.lieDeriv X φ) := TotalSmoothForm.lift_ofForm _ φ

/-- **Cartan's magic formula** on `TotalSmoothForm I M`: `ℒ_X = d ∘ₗ i_X + i_X ∘ₗ d`. -/
theorem totalLieDeriv_eq_cartan :
    totalLieDeriv X =
      totalExtDeriv I M ∘ₗ totalInterior X + totalInterior X ∘ₗ totalExtDeriv I M := by
  apply TotalSmoothForm.ext_ofForm; rintro (_ | k) φ
  · simp [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
  · simp [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, add_comm]

/-- `totalLieDeriv X` is an even superderivation of `TotalSmoothForm I M`. -/
theorem isEvenSuperderivation_totalLieDeriv :
    IsEvenSuperderivation (totalSmoothFormGrading I M) (totalLieDeriv X) := by
  rw [isEvenSuperderivation_iff_isSuperderivation_zero]
  have hsc : totalLieDeriv X = Superalgebra.supercommutator (1 : ZMod 2) (1 : ZMod 2)
      (totalExtDeriv I M) (totalInterior X) := by ext x; simp [totalLieDeriv_eq_cartan]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [hsc, ← h11]
  exact IsSuperderivation.supercommutator (isSuperderivation_totalExtDeriv I M)
    (isSuperderivation_totalInterior X)

/-- `LieSuperalgebra` structure on `TotalSmoothForm I M` induced by `totalLieDeriv X`. -/
@[instance_reducible] noncomputable def lieSuperalgebraOfTotalSmoothForm :
    LieSuperalgebra ℝ (totalSmoothFormGrading I M) :=
  lieSuperalgebraOfEvenDerivation (isEvenSuperderivation_totalLieDeriv X)
theorem lieSuperalgebraOfTotalSmoothForm_bracket :
    @LieSuperalgebra.bracket ℝ (TotalSmoothForm I M) _ _ _ (totalSmoothFormGrading I M) _
        (lieSuperalgebraOfTotalSmoothForm X) = derivationSuperbracket (totalLieDeriv X) :=
  lieSuperalgebraOfEvenDerivation_bracket _

/-- `(TotalSmoothForm I M, totalSmoothFormGrading I M)` is a transposed Poisson superalgebra. -/
theorem isTransposedPoissonSuperalgebra_totalSmoothForm :
    @IsTransposedPoissonSuperalgebra ℝ (TotalSmoothForm I M) _ _ _ _ _
        (totalSmoothFormGrading I M) _ _ _ (lieSuperalgebraOfTotalSmoothForm X) :=
  isTransposedPoissonSuperalgebra_of_evenDerivation (isEvenSuperderivation_totalLieDeriv X)

/-- On smooth `0`-forms `f ∈ C^∞⟮I, M; ℝ⟯`, `SmoothForm.lieDeriv X` acts as `X(f)`. -/
@[simp, grind =] theorem smoothForm_lieDeriv_ofFunction (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv X (SmoothForm.ofFunction f) =
      SmoothForm.ofFunction (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X f) := by
  apply Subtype.ext; funext x; ext v
  have hvec : Matrix.vecCons (X x) v = ![X x] := by ext i; fin_cases i; rfl
  rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, SmoothForm.interior_apply, hvec,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    ← ContMDiffSection.vectorFieldDerivation_apply_apply, Subsingleton.elim v 0,
    congrFun (SmoothForm.ofFunction_apply_zero _) x]
theorem totalLieDeriv_ofForm_ofFunction (f : C^∞⟮I, M; ℝ⟯) :
    totalLieDeriv X (ofForm (SmoothForm.ofFunction f)) =
      ofForm (SmoothForm.ofFunction (TauCeti.vectorFieldDerivation (𝕜 := ℝ) (I := I) X f)) := by
  rw [totalLieDeriv_ofForm, smoothForm_lieDeriv_ofFunction]

/-- Restriction of `[·, ·]_X` on `TotalSmoothForm I M` to `0`-forms recovers `X(f)g - fX(g)`. -/
theorem derivationSuperbracket_totalLieDeriv_ofFunction (f g : C^∞⟮I, M; ℝ⟯) :
    derivationSuperbracket (totalLieDeriv X) (ofForm (SmoothForm.ofFunction f))
        (ofForm (SmoothForm.ofFunction g)) =
      ofForm (SmoothForm.ofFunction (smoothFunctionBracket X f g)) := by
  rw [derivationSuperbracket_apply, totalLieDeriv_ofForm_ofFunction,
    totalLieDeriv_ofForm_ofFunction, TotalSmoothForm.ofForm_mul_ofForm,
    TotalSmoothForm.ofForm_mul_ofForm, smoothForm_ofFunction_wedge_ofFunction,
    smoothForm_ofFunction_wedge_ofFunction, ← ofForm.map_sub,
    ← SmoothForm.ofFunctionLinearMap_apply, ← SmoothForm.ofFunctionLinearMap_apply,
    ← SmoothForm.ofFunctionLinearMap_apply, ← map_sub]
  simp only [SmoothForm.ofFunctionLinearMap_apply, smoothFunctionBracket_apply, mul_comm _ g]

end LieDeriv

end CartanOperators

end Papers.arxiv_2311_02604
