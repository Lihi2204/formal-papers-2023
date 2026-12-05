module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Begüm Ateşli, Oğul Esen, Manuel de León,
   Cristina Sardón, "On Non-autonomous Hamiltonian Dynamics, Dual Spaces, and Kinetic Lifts",
   arXiv:2308.10336, https://arxiv.org/abs/2308.10336. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_10336/README.md.
-/

public import PaperLib.Geometry.Manifold.JacobiManifold.Poissonization
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Manifold.Volume

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Symplectic, Almost Poisson, Jacobi, and Lie–Poisson Foundations

Formalizes Section 2.1 and Appendix A.1–A.3 of `arXiv:2308.10336`: `NegLieBracket` (`-[·, ·]`),
Jacobi manifolds and `jacobiHamLieHom` (Appendix A.1), almost Poisson sharp/Hamiltonian dynamics
(Appendix A.2), Lie–Poisson coadjoint dynamics and vector-field adjoint action (Appendix A.3), and
symplectic volume, cotangent `Ω_Q = -dΘ_Q`, `sympHamLieHom`, and the Darboux model (§2.1). -/

public section
noncomputable section
namespace Papers.arxiv_2308_10336
open Bundle Filter Manifold TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### Opposite-bracket Lie algebra carrier -/
/-- Lie algebra carrier equipping `L` with the negated bracket `⁅x, y⁆ = -⁅x, y⁆_L`. -/
@[expose] def NegLieBracket (L : Type*) : Type _ := L
namespace NegLieBracket
variable {R L : Type*}
instance instAddCommGroup [AddCommGroup L] : AddCommGroup (NegLieBracket L) :=
  inferInstanceAs (AddCommGroup L)
instance instModule [Semiring R] [AddCommGroup L] [Module R L] : Module R (NegLieBracket L) :=
  inferInstanceAs (Module R L)
/-- Canonical additive equivalence identifying `NegLieBracket L` with `L`. -/
def addEquiv (L : Type*) [AddCommGroup L] : NegLieBracket L ≃+ L := AddEquiv.refl L
/-- Canonical `R`-linear equivalence identifying `NegLieBracket L` with `L`. -/
def equiv (R L : Type*) [Semiring R] [AddCommGroup L] [Module R L] : NegLieBracket L ≃ₗ[R] L :=
  LinearEquiv.refl R L
@[ext] theorem ext [AddCommGroup L] {x y : NegLieBracket L} (h : addEquiv L x = addEquiv L y) :
    x = y := (addEquiv L).injective h
/-- Equality in `NegLieBracket L` is equivalent to equality under `NegLieBracket.addEquiv`. -/
add_decl_doc NegLieBracket.ext_iff
instance instBracket [AddCommGroup L] [Bracket L L] :
    Bracket (NegLieBracket L) (NegLieBracket L) where
  bracket x y := (addEquiv L).symm (-⁅addEquiv L x, addEquiv L y⁆)
@[simp, grind =] theorem addEquiv_lie [AddCommGroup L] [Bracket L L] (x y : NegLieBracket L) :
    addEquiv L ⁅x, y⁆ = -⁅addEquiv L x, addEquiv L y⁆ := by rfl
@[simp, grind =] theorem equiv_lie [Semiring R] [AddCommGroup L] [Module R L] [Bracket L L]
    (x y : NegLieBracket L) : equiv R L ⁅x, y⁆ = -⁅equiv R L x, equiv R L y⁆ := by rfl
@[simp, grind =] theorem lie_equiv_symm [Semiring R] [AddCommGroup L] [Module R L] [Bracket L L]
    (x y : L) : ⁅(equiv R L).symm x, (equiv R L).symm y⁆ = (equiv R L).symm (-⁅x, y⁆) := by
  apply (equiv R L).injective; simp
instance instLieRing [LieRing L] : LieRing (NegLieBracket L) where
  add_lie _ _ _ := by ext; simp [add_lie]; abel
  lie_add _ _ _ := by ext; simp [lie_add]; abel
  lie_self _ := by ext; simp [lie_self]
  leibniz_lie x y z := by
    ext; simp only [addEquiv_lie, map_add, lie_neg, neg_lie, neg_neg]
    exact leibniz_lie (addEquiv L x) (addEquiv L y) (addEquiv L z)
instance instLieAlgebra [CommRing R] [LieRing L] [LieAlgebra R L] :
    LieAlgebra R (NegLieBracket L) where
  lie_smul r x y := by
    apply (equiv R L).injective
    rw [equiv_lie, LinearEquiv.map_smul, LinearEquiv.map_smul, equiv_lie, lie_smul, smul_neg]
end NegLieBracket

/-! ### Algebraic and Smooth Jacobi Manifolds (Appendix A.1) -/
section AlgebraicJacobi
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
/-- Jacobi bracket `{F, H}^J = Λ(F, H) + F * E(H) - H * E(F)` from `(Λ, E)`. -/
def jacobiBracketOf (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.jacobiOfBiderivationReeb Λ E
theorem jacobiBracketOf_def (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A) :
    jacobiBracketOf Λ E = LinearMap.jacobiOfBiderivationReeb Λ E := by rfl
@[simp, grind =] theorem jacobiBracketOf_apply (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A)
    (F H : A) : jacobiBracketOf Λ E F H = Λ F H + F * E H - H * E F :=
  LinearMap.jacobiOfBiderivationReeb_apply Λ E F H
/-- Schouten–Jacobi compatibility for an alternating biderivation `Λ` and derivation `E`. -/
def IsJacobiPair (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A) : Prop :=
  Λ.IsAlternatingBiderivation ∧ (∀ f g : A, E (Λ f g) = Λ (E f) g + Λ f (E g)) ∧
    (∀ f g h : A, Λ f (Λ g h) + Λ g (Λ h f) + Λ h (Λ f g) +
      Λ f g * E h + Λ g h * E f + Λ h f * E g = 0)
@[simp, grind =] theorem isJacobiPair_iff (Λ : A →ₗ[R] A →ₗ[R] A) (E : Derivation R A A) :
    IsJacobiPair Λ E ↔ Λ.IsAlternatingBiderivation ∧
      (∀ f g : A, E (Λ f g) = Λ (E f) g + Λ f (E g)) ∧
      (∀ f g h : A, Λ f (Λ g h) + Λ g (Λ h f) + Λ h (Λ f g) +
        Λ f g * E h + Λ g h * E f + Λ h f * E g = 0) := Iff.rfl
theorem isJacobiBracket_jacobiBracketOf_iff {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (E : Derivation R A A) :
    (jacobiBracketOf Λ E).IsJacobiBracket ↔ IsJacobiPair Λ E := by
  rw [jacobiBracketOf_def, LinearMap.isJacobiBracket_jacobiOfBiderivationReeb_iff hΛ,
    isJacobiPair_iff]; exact ⟨fun h ↦ ⟨hΛ, h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩
theorem IsJacobiPair.isJacobiBracket {Λ : A →ₗ[R] A →ₗ[R] A} {E : Derivation R A A}
    (h : IsJacobiPair Λ E) : (jacobiBracketOf Λ E).IsJacobiBracket :=
  (isJacobiBracket_jacobiBracketOf_iff h.1 E).mpr h
/-- Weak Leibniz rule `{F, K * H}^J = K * {F, H}^J + H * {F, K}^J + K * H * E_J(F)`. -/
theorem jacobi_leibniz_right {J : A →ₗ[R] A →ₗ[R] A} (hJ : J.IsJacobiBracket) (F K H : A) :
    J F (K * H) = K * J F H + H * J F K + K * H * hJ.reebDerivation F := by
  rw [hJ.leibniz_right, hJ.apply_one_right_eq_neg_reebDerivation]; ring
theorem jacobiBracketOf_leibniz_right {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (E : Derivation R A A) (F K H : A) :
    jacobiBracketOf Λ E F (K * H) =
      K * jacobiBracketOf Λ E F H + H * jacobiBracketOf Λ E F K + K * H * E F := by
  simp only [jacobiBracketOf_apply, hΛ.leibniz_right, Derivation.leibniz, smul_eq_mul]; ring
/-- Lie `R`-algebra type synonym of `A` equipped with the Jacobi bracket `⁅F, H⁆ = J F H`. -/
@[expose] def JacobiLieAlgebra {J : A →ₗ[R] A →ₗ[R] A} (_hJ : J.IsJacobiBracket) : Type _ := A
namespace JacobiLieAlgebra
variable {J : A →ₗ[R] A →ₗ[R] A} {hJ : J.IsJacobiBracket}
instance instAddCommGroup : AddCommGroup (JacobiLieAlgebra hJ) := inferInstanceAs (AddCommGroup A)
instance instModule : Module R (JacobiLieAlgebra hJ) := inferInstanceAs (Module R A)
/-- Canonical `R`-linear equivalence identifying `JacobiLieAlgebra hJ` with `A`. -/
def equiv (hJ : J.IsJacobiBracket) : JacobiLieAlgebra hJ ≃ₗ[R] A := LinearEquiv.refl R A
instance instBracket : Bracket (JacobiLieAlgebra hJ) (JacobiLieAlgebra hJ) where
  bracket F H := (equiv hJ).symm (J (equiv hJ F) (equiv hJ H))
@[ext] theorem ext {F H : JacobiLieAlgebra hJ} (h : equiv hJ F = equiv hJ H) : F = H :=
  (equiv hJ).injective h
/-- Equality in `JacobiLieAlgebra hJ` is equivalent to equality under `JacobiLieAlgebra.equiv`. -/
add_decl_doc JacobiLieAlgebra.ext_iff
@[simp, grind =] theorem equiv_lie (F H : JacobiLieAlgebra hJ) :
    equiv hJ ⁅F, H⁆ = J (equiv hJ F) (equiv hJ H) := by rfl
@[simp, grind =] theorem lie_equiv_symm (F H : A) :
    ⁅(equiv hJ).symm F, (equiv hJ).symm H⁆ = (equiv hJ).symm (J F H) := by rfl
instance instLieRing : LieRing (JacobiLieAlgebra hJ) where
  add_lie _ _ _ := by ext; simp only [equiv_lie, map_add, LinearMap.add_apply]
  lie_add _ _ _ := by ext; simp only [equiv_lie, map_add]
  lie_self _ := by ext; simp only [equiv_lie, hJ.apply_self, map_zero]
  leibniz_lie F G H := by
    ext; have hjac := hJ.jacobi (equiv hJ F) (equiv hJ G) (equiv hJ H)
    rw [hJ.skew (equiv hJ H) (equiv hJ F), map_neg,
      hJ.skew (equiv hJ H) (J (equiv hJ F) (equiv hJ G))] at hjac
    simp only [equiv_lie, map_add]; linear_combination hjac
instance instLieAlgebra : LieAlgebra R (JacobiLieAlgebra hJ) where
  lie_smul _ _ _ := by ext; simp only [equiv_lie, LinearMap.map_smul, LinearEquiv.map_smul]
end JacobiLieAlgebra
end AlgebraicJacobi

section SmoothJacobiAndPoisson
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H₀ P] [IsManifold I ∞ P] [T2Space P]
  [BoundarylessManifold I P]
section SmoothJacobi
variable {J : C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯}
private lemma jacobi_eq_zero_of_notMem_tsupport_left (hJ : J.IsJacobiBracket)
    {H F : C^∞⟮I, P; ℝ⟯} {x : P} (hx : x ∉ tsupport (H : P → ℝ)) : J H F x = 0 := by
  have hloc : H =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hH0 : H x = 0 := hloc.eq_of_nhds
  have hd0 : mvfderiv I H x = 0 := by rw [hloc.mvfderiv_eq]; exact mvfderiv_const 0
  have hb0 :=
    hJ.isAlternatingBiderivation_biderivationPart.apply_eq_zero_of_mvfderiv_left_eq_zero hd0 F
  have heH : hJ.reebDerivation H x = 0 := by
    rw [hJ.reebDerivation_apply, ← hJ.mvfderiv_reebVectorField H x, hd0, zero_apply]
  have heq := congrArg (· x) (hJ.eq_biderivationPart_add_reebDerivation H F)
  simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply] at heq; rw [heq, hb0, hH0, heH]; ring
/-- Locality of a Jacobi bracket: `tsupport (J H F) ⊆ tsupport H ∩ tsupport F`. -/
theorem tsupport_jacobiBracket_subset (hJ : J.IsJacobiBracket) (H F : C^∞⟮I, P; ℝ⟯) :
    tsupport (J H F) ⊆ tsupport H ∩ tsupport F := by
  refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩) ((isClosed_tsupport H).inter (isClosed_tsupport F))
  · by_contra hnot; exact hx (jacobi_eq_zero_of_notMem_tsupport_left hJ hnot)
  · by_contra hnot
    have h0 := jacobi_eq_zero_of_notMem_tsupport_left hJ (F := H) hnot
    exact hx (by simpa [h0] using congrArg (· x) (hJ.skew H F))
private lemma mvfderiv_neg_jacobiHamVF (hJ : J.IsJacobiBracket) (G F : C^∞⟮I, P; ℝ⟯) (x : P) :
    mvfderiv I F x (-hJ.jacobiHamiltonianVectorField G x) =
      J F G x - F x * hJ.reebDerivation G x := by
  rw [map_neg, hJ.mvfderiv_jacobiHamiltonianVectorField, hJ.skew G F,
    hJ.apply_one_right_eq_neg_reebDerivation G]
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply]; ring
/-- Smooth Jacobi Hamiltonian vector field `X_H^J = -hJ.jacobiHamiltonianVectorField H`. -/
def paperJacobiHamVF (hJ : J.IsJacobiBracket) :
    C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : P → Type _)⟯ where
  toFun H := -hJ.jacobiHamiltonianVectorField H
  map_add' H₁ H₂ := by
    ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, P; ℝ⟯)
    rw [ContMDiffSection.coe_add, Pi.add_apply, tangentToPointDerivation_apply,
      tangentToPointDerivation_apply, map_add]
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, mvfderiv_neg_jacobiHamVF, map_add,
      hJ.reebDerivation_apply, ContMDiffMap.coe_add, Pi.add_apply]; ring
  map_smul' r H := by
    ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, P; ℝ⟯)
    rw [RingHom.id_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
      tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_smul]
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, mvfderiv_neg_jacobiHamVF, map_smul,
      hJ.reebDerivation_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
theorem paperJacobiHamVF_def (hJ : J.IsJacobiBracket) (H : C^∞⟮I, P; ℝ⟯) :
    paperJacobiHamVF hJ H = -hJ.jacobiHamiltonianVectorField H := by rfl
@[simp, grind =] theorem paperJacobiHamVF_apply (hJ : J.IsJacobiBracket) (H : C^∞⟮I, P; ℝ⟯)
    (x : P) : paperJacobiHamVF hJ H x = -hJ.jacobiHamiltonianVectorField H x := by rfl
/-- Directional derivative identity `X_H^J(F) = {F, H}^J - F E_J(H)`. -/
theorem mvfderiv_paperJacobiHamVF (hJ : J.IsJacobiBracket) (H F : C^∞⟮I, P; ℝ⟯) (x : P) :
    mvfderiv I F x (paperJacobiHamVF hJ H x) = J F H x - F x * hJ.reebDerivation H x :=
  mvfderiv_neg_jacobiHamVF hJ H F x
theorem mvfderiv_paperJacobiHamVF_self (hJ : J.IsJacobiBracket) (H : C^∞⟮I, P; ℝ⟯) (x : P) :
    mvfderiv I H x (paperJacobiHamVF hJ H x) = -H x * hJ.reebDerivation H x := by
  rw [mvfderiv_paperJacobiHamVF, hJ.apply_self]; simp
/-- Decomposition `X_H^J = -Λ_J♯(dH) - H • E_J`. -/
theorem paperJacobiHamVF_eq_neg_sharpAt_sub (hJ : J.IsJacobiBracket) (H : C^∞⟮I, P; ℝ⟯)
    (x : P) : paperJacobiHamVF hJ H x =
      -hJ.isAlternatingBiderivation_biderivationPart.sharpAt x (mvfderiv I H x) -
        H x • hJ.reebVectorField x := by
  apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, P; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, mvfderiv_paperJacobiHamVF,
    map_sub, map_neg, map_smul, hJ.isAlternatingBiderivation_biderivationPart.sharpAt_mvfderiv,
    Derivation.mvfderiv_vectorField, LinearMap.IsAlternatingBiderivation.rightDerivation_apply,
    hJ.mvfderiv_reebVectorField, hJ.eq_biderivationPart_add_reebDerivation F H]
  have hskew := congrArg (· x) (hJ.biderivationPart_skew H F)
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_sub, ContMDiffMap.coe_add,
    ContMDiffMap.coe_mul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    hJ.reebDerivation_apply, smul_eq_mul] at hskew ⊢; linarith
/-- Lie bracket identity `[X_F^J, X_H^J] = -X_{{F, H}^J}^J`. -/
theorem mlieBracket_paperJacobiHamVF (hJ : J.IsJacobiBracket) (F H : C^∞⟮I, P; ℝ⟯) (x : P) :
    mlieBracket I (paperJacobiHamVF hJ F) (paperJacobiHamVF hJ H) x =
      -paperJacobiHamVF hJ (J F H) x := by
  have hfn G : ⇑(paperJacobiHamVF hJ G) = -⇑(hJ.jacobiHamiltonianVectorField G) :=
    funext (paperJacobiHamVF_apply hJ G)
  rw [hfn F, hfn H, mlieBracket_neg_left, mlieBracket_neg_right, neg_neg,
    hJ.mlieBracket_jacobiHamiltonianVectorField, paperJacobiHamVF_apply, neg_neg]
/-- Lie algebra homomorphism `(C^∞(P), {·, ·}^J) → (X(P), -[·, ·])` sending `H` to `X_H^J`. -/
def jacobiHamLieHom (hJ : J.IsJacobiBracket) :
    JacobiLieAlgebra hJ →ₗ⁅ℝ⁆ NegLieBracket (LieAlgebroid.tangent I P).Sections where
  toFun H := (NegLieBracket.equiv ℝ _).symm ((LieAlgebroid.tangent I P).sectionsEquiv.symm
    (paperJacobiHamVF hJ (JacobiLieAlgebra.equiv hJ H)))
  map_add' _ _ := by apply (NegLieBracket.equiv ℝ _).injective; simp
  map_smul' r H := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [RingHom.id_apply, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply,
      LinearMap.map_smul]
    apply (LieAlgebroid.tangent I P).sectionsEquiv.injective
    rw [LinearEquiv.apply_symm_apply, LinearMapClass.map_smul_of_tower,
      LinearEquiv.apply_symm_apply]
  map_lie' {F H} := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply, JacobiLieAlgebra.equiv_lie]
    apply (LieAlgebroid.tangent I P).sectionsEquiv.injective; ext x
    simp only [map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, LinearEquiv.apply_symm_apply,
      LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply,
      mlieBracket_paperJacobiHamVF, neg_neg]
@[simp, grind =] theorem jacobiHamLieHom_apply (hJ : J.IsJacobiBracket)
    (H : JacobiLieAlgebra hJ) (x : P) :
    (LieAlgebroid.tangent I P).sectionsEquiv (NegLieBracket.equiv ℝ _ (jacobiHamLieHom hJ H)) x =
      paperJacobiHamVF hJ (JacobiLieAlgebra.equiv hJ H) x := by
  change (LieAlgebroid.tangent I P).sectionsEquiv
    ((NegLieBracket.equiv ℝ _) ((NegLieBracket.equiv ℝ _).symm _)) x = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
/-- Lie subalgebra of Jacobi Hamiltonian vector fields inside `NegLieBracket` of vector fields. -/
def jacobiHamLieSubalgebra (hJ : J.IsJacobiBracket) :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I P).Sections) :=
  (jacobiHamLieHom hJ).range
end SmoothJacobi

/-! ### Almost Poisson and Poisson Manifolds (Appendix A.2) -/
section AlmostPoisson
variable {Λ : C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯}
/-- Pointwise sharp map `♯_Λ(α)` satisfying `β (biderivSharpAt hΛ x α) = hΛ.bivectorAt x β α`. -/
def biderivSharpAt (hΛ : Λ.IsAlternatingBiderivation) (x : P) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x := -hΛ.sharpAt x
theorem biderivSharpAt_def (hΛ : Λ.IsAlternatingBiderivation) (x : P) :
    biderivSharpAt hΛ x = -hΛ.sharpAt x := by rfl
@[simp, grind =] theorem biderivSharpAt_apply_pair (hΛ : Λ.IsAlternatingBiderivation) (x : P)
    (α β : TangentSpace I x →L[ℝ] ℝ) : β (biderivSharpAt hΛ x α) = hΛ.bivectorAt x β α := by
  rw [biderivSharpAt_def, neg_apply, map_neg, ← hΛ.bivectorAt_apply, hΛ.bivectorAt_skew x β α]
/-- Smooth bundle map `♯_Λ` from smooth one-forms to smooth vector fields. -/
def biderivSharp (hΛ : Λ.IsAlternatingBiderivation) :
    SmoothForm I P ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : P → Type _)⟯ where
  toFun α := -(⟨fun x ↦ hΛ.sharpAt x (SmoothForm.degreeOneEquiv α x),
    hΛ.contMDiff_sharpAt.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff⟩ :
    Cₛ^∞⟮I; E, (TangentSpace I : P → Type _)⟯)
  map_add' α β := by
    ext x; change -(hΛ.sharpAt x (SmoothForm.degreeOneEquiv (α + β) x)) =
      -(hΛ.sharpAt x _) + -(hΛ.sharpAt x _)
    rw [map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add, neg_add]
  map_smul' c α := by
    ext x; change -(hΛ.sharpAt x (SmoothForm.degreeOneEquiv (c • α) x)) = c • -(hΛ.sharpAt x _)
    rw [map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul, smul_neg]
@[simp, grind =] theorem biderivSharp_apply (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I P ℝ 1) (x : P) :
    biderivSharp hΛ α x = biderivSharpAt hΛ x (SmoothForm.degreeOneEquiv α x) := by rfl
/-- Smooth almost Poisson Hamiltonian vector field `X_H` defined by `X_H(F) = Λ(F, H)`. -/
def almostPoissonHamVF (hΛ : Λ.IsAlternatingBiderivation) :
    C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : P → Type _)⟯ where
  toFun H := -TauCeti.derivationEquivSmoothVectorField (hΛ.rightDerivation H)
  map_add' H₁ H₂ := by
    rw [show hΛ.rightDerivation (H₁ + H₂) = hΛ.rightDerivation H₁ + hΛ.rightDerivation H₂ from
      Derivation.ext fun _ ↦ by simp [LinearMap.IsAlternatingBiderivation.rightDerivation_apply],
      map_add, neg_add]
  map_smul' r H := by
    rw [show hΛ.rightDerivation (r • H) = r • hΛ.rightDerivation H from Derivation.ext fun _ ↦ by
      simp [LinearMap.IsAlternatingBiderivation.rightDerivation_apply],
      LinearMapClass.map_smul_of_tower, smul_neg, RingHom.id_apply]
theorem almostPoissonHamVF_def (hΛ : Λ.IsAlternatingBiderivation) (H : C^∞⟮I, P; ℝ⟯) :
    almostPoissonHamVF hΛ H =
      -TauCeti.derivationEquivSmoothVectorField (hΛ.rightDerivation H) := by rfl
@[simp, grind =] theorem almostPoissonHamVF_apply (hΛ : Λ.IsAlternatingBiderivation)
    (H : C^∞⟮I, P; ℝ⟯) (x : P) :
    almostPoissonHamVF hΛ H x = -(hΛ.rightDerivation H).vectorField x := by
  rw [almostPoissonHamVF_def, ContMDiffSection.coe_neg, Pi.neg_apply,
    Derivation.derivationEquivSmoothVectorField_apply_apply]
theorem almostPoissonHamVF_eq_biderivSharpAt (hΛ : Λ.IsAlternatingBiderivation)
    (H : C^∞⟮I, P; ℝ⟯) (x : P) :
    almostPoissonHamVF hΛ H x = biderivSharpAt hΛ x (mvfderiv I H x) := by
  rw [almostPoissonHamVF_apply, biderivSharpAt_def, neg_apply, hΛ.sharpAt_mvfderiv]
theorem almostPoissonHamVF_eq_biderivSharp (hΛ : Λ.IsAlternatingBiderivation)
    (H : C^∞⟮I, P; ℝ⟯) :
    almostPoissonHamVF hΛ H = biderivSharp hΛ (mextDerivₗ I 0 (SmoothForm.ofFunction H)) := by
  ext x; rw [almostPoissonHamVF_eq_biderivSharpAt, biderivSharp_apply]; congr 1; ext v
  rw [SmoothForm.degreeOneEquiv_apply_apply_vec, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]; rfl
theorem mvfderiv_almostPoissonHamVF (hΛ : Λ.IsAlternatingBiderivation)
    (H F : C^∞⟮I, P; ℝ⟯) (x : P) : mvfderiv I F x (almostPoissonHamVF hΛ H x) = Λ F H x := by
  rw [almostPoissonHamVF_apply, map_neg, Derivation.mvfderiv_vectorField,
    hΛ.rightDerivation_apply, hΛ.skew H F, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
theorem mvfderiv_almostPoissonHamVF_self (hΛ : Λ.IsAlternatingBiderivation) (H : C^∞⟮I, P; ℝ⟯)
    (x : P) : mvfderiv I H x (almostPoissonHamVF hΛ H x) = 0 := by
  rw [mvfderiv_almostPoissonHamVF, hΛ.apply_self, ContMDiffMap.coe_zero, Pi.zero_apply]
/-- Conservation of energy along integral curves of an almost Poisson Hamiltonian vector field. -/
theorem almostPoissonHamVF_energy_conserved (hΛ : Λ.IsAlternatingBiderivation) (H : C^∞⟮I, P; ℝ⟯)
    {γ : ℝ → P} (hγ : IsMIntegralCurve γ (almostPoissonHamVF hΛ H)) (t₀ t : ℝ) :
    H (γ t) = H (γ t₀) :=
  (hγ.isMIntegralCurveOn Set.univ).apply_eq_of_mvfderiv_apply_eq_zero isPreconnected_univ
    (fun u _ ↦ H.contMDiff.mdifferentiableAt (by simp))
    (fun u _ ↦ mvfderiv_almostPoissonHamVF_self hΛ H (γ u)) (Set.mem_univ t₀) (Set.mem_univ t)
end AlmostPoisson
section PoissonSpecialization
@[simp] theorem jacobiBracketOf_zero_reeb {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Λ : A →ₗ[R] A →ₗ[R] A) : jacobiBracketOf Λ (0 : Derivation R A A) = Λ := by ext f g; simp
theorem isJacobiBracket_jacobiBracketOf_zero_iff {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {Λ : A →ₗ[R] A →ₗ[R] A} (hΛ : Λ.IsAlternatingBiderivation) :
    (jacobiBracketOf Λ (0 : Derivation R A A)).IsJacobiBracket ↔ Λ.IsPoissonBracket := by
  rw [jacobiBracketOf_zero_reeb, LinearMap.isPoissonBracket_iff_isJacobiBracket_apply_one_left]
  exact ⟨fun hJ ↦ ⟨hJ, hΛ.apply_one_left⟩, fun h ↦ h.1⟩
/-- For a Poisson bracket `B`, `paperJacobiHamVF` agrees with `almostPoissonHamVF`. -/
theorem paperJacobiHamVF_of_isPoissonBracket
    {B : C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯}
    (hB : B.IsPoissonBracket) (H : C^∞⟮I, P; ℝ⟯) :
    paperJacobiHamVF hB.isJacobiBracket H = almostPoissonHamVF hB.isAlternatingBiderivation H ∧
      paperJacobiHamVF hB.isJacobiBracket H = -hB.hamiltonianVectorField H := by
  have hright : hB.isJacobiBracket.jacobiHamiltonianVectorField H =
      hB.hamiltonianVectorField H := by
    ext x; apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, P; ℝ⟯)
    simp [tangentToPointDerivation_apply, hB.apply_one_right]
  refine ⟨?_, by rw [paperJacobiHamVF_def, hright]⟩; ext x
  rw [paperJacobiHamVF_apply, hright, almostPoissonHamVF_apply,
    LinearMap.IsPoissonBracket.hamiltonianVectorField_def,
    Derivation.derivationEquivSmoothVectorField_apply_apply]
  congr 2; exact Derivation.ext fun F ↦ by
    rw [hB.hamiltonianDerivation_apply, LinearMap.IsAlternatingBiderivation.rightDerivation_apply]
end PoissonSpecialization
end SmoothJacobiAndPoisson

/-! ### Abstract Lie–Poisson Dynamics (Appendix A.3) -/

/-- Left adjoint action `ad_ξ η = [ξ, η]` on a Lie algebra `𝔤`. -/
def lieAdjoint {𝔤 : Type*} [Bracket 𝔤 𝔤] (x y : 𝔤) : 𝔤 := ⁅x, y⁆
@[simp, grind =] theorem lieAdjoint_apply {𝔤 : Type*} [Bracket 𝔤 𝔤] (x y : 𝔤) :
    lieAdjoint x y = ⁅x, y⁆ := by rfl
theorem lieAdjoint_eq_ad (R : Type*) [CommRing R] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    (x y : 𝔤) : lieAdjoint x y = LieAlgebra.ad R 𝔤 x y := by rfl
section Algebraic
variable {R 𝔤 𝔥 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [LieRing 𝔥] [LieAlgebra R 𝔥]
/-- Right coadjoint action `⟨ad*_ξ ρ, η⟩ = ⟨ρ, [ξ, η]⟩` on `Module.Dual R 𝔤`. -/
def lieCoadjoint : 𝔤 →ₗ[R] Module.Dual R 𝔤 →ₗ[R] Module.Dual R 𝔤 where
  toFun x := { toFun := fun ρ ↦ ρ.comp (LieAlgebra.ad R 𝔤 x),
               map_add' := fun _ _ ↦ by ext y; simp, map_smul' := fun _ _ ↦ by ext y; simp }
  map_add' _ _ := by ext ρ y; simp
  map_smul' _ _ := by ext ρ y; simp
theorem lieCoadjoint_def (x : 𝔤) (ρ : Module.Dual R 𝔤) :
    lieCoadjoint x ρ = ρ.comp (LieAlgebra.ad R 𝔤 x) := by rfl
@[simp, grind =] theorem lieCoadjoint_apply (x : 𝔤) (ρ : Module.Dual R 𝔤) (y : 𝔤) :
    lieCoadjoint x ρ y = ρ ⁅x, y⁆ := by rfl
theorem lieCoadjoint_lie (x y : 𝔤) (ρ : Module.Dual R 𝔤) :
    lieCoadjoint ⁅x, y⁆ ρ =
      lieCoadjoint y (lieCoadjoint x ρ) - lieCoadjoint x (lieCoadjoint y ρ) := by
  ext z; simp only [lieCoadjoint_apply, LinearMap.sub_apply, lie_lie, map_sub]
/-- Pointwise Lie–Poisson bracket `{F, H}_{𝔤*}(ρ) = ⟨ρ, [dF, dH]⟩`. -/
def liePoissonBracketAt (ρ : Module.Dual R 𝔤) (dF dH : 𝔤) : R := ρ ⁅dF, dH⁆
@[simp, grind =] theorem liePoissonBracketAt_apply (ρ : Module.Dual R 𝔤) (dF dH : 𝔤) :
    liePoissonBracketAt ρ dF dH = ρ ⁅dF, dH⁆ := by rfl
theorem liePoissonBracketAt_skew (ρ : Module.Dual R 𝔤) (dF dH : 𝔤) :
    liePoissonBracketAt ρ dF dH = -liePoissonBracketAt ρ dH dF := by
  simp only [liePoissonBracketAt_apply, ← lie_skew dF dH, map_neg]
theorem dualMap_lieCoadjoint (φ : 𝔤 →ₗ⁅R⁆ 𝔥) (ξ : 𝔤) (ρ : Module.Dual R 𝔥) :
    φ.toLinearMap.dualMap (lieCoadjoint (φ ξ) ρ) = lieCoadjoint ξ (φ.toLinearMap.dualMap ρ) := by
  ext η; simp only [LinearMap.dualMap_apply, lieCoadjoint_apply, LieHom.coe_toLinearMap,
    LieHom.map_lie]
end Algebraic
section VariationalEvolution
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
/-- Variational derivative `δF/δρ = dF` of `F : Module.Dual ℝ 𝔤 → ℝ` at `ρ`. -/
def HasVariationalDerivAt (F : Module.Dual ℝ 𝔤 → ℝ) (ρ : Module.Dual ℝ 𝔤) (dF : 𝔤) : Prop :=
  ∀ ν : Module.Dual ℝ 𝔤, HasDerivAt (fun t : ℝ ↦ F (ρ + t • ν)) (ν dF) 0
@[simp, grind =] theorem hasVariationalDerivAt_iff (F : Module.Dual ℝ 𝔤 → ℝ)
    (ρ : Module.Dual ℝ 𝔤) (dF : 𝔤) : HasVariationalDerivAt F ρ dF ↔
      ∀ ν : Module.Dual ℝ 𝔤, HasDerivAt (fun t : ℝ ↦ F (ρ + t • ν)) (ν dF) 0 := Iff.rfl
theorem hasVariationalDerivAt_eval (ξ : 𝔤) (ρ : Module.Dual ℝ 𝔤) :
    HasVariationalDerivAt (fun μ : Module.Dual ℝ 𝔤 ↦ μ ξ) ρ ξ := fun ν ↦
  (((hasDerivAt_id' (0 : ℝ)).mul_const (ν ξ)).const_add (ρ ξ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp) |>.congr_deriv (one_mul (ν ξ))
/-- Lie–Poisson evolution: `ρ̇(t₀) = -ad*_{dH} ρ(t₀)` gives `d/dt ⟨ρ(t), ξ⟩ = {ξ, dH}(ρ(t₀))`. -/
theorem hasDerivAt_eval_of_liePoissonEq {ρ : ℝ → Module.Dual ℝ 𝔤} {dH : 𝔤} {t₀ : ℝ}
    (hρ : ∀ η : 𝔤, HasDerivAt (fun t ↦ ρ t η) (-lieCoadjoint dH (ρ t₀) η) t₀) (ξ : 𝔤) :
    HasDerivAt (fun t ↦ ρ t ξ) (liePoissonBracketAt (ρ t₀) ξ dH) t₀ := by
  have h := hρ ξ; rw [lieCoadjoint_apply, ← map_neg, ← lie_skew dH ξ, neg_neg] at h; exact h
/-- Finite-dimensional Lie–Poisson evolution for `F(μ) = f (μ ∘ b)` along `ρ̇ = -ad*_{dH} ρ`. -/
theorem hasVariationalDerivAt_and_hasDerivAt_of_liePoissonEq [FiniteDimensional ℝ 𝔤]
    {f : (Fin (Module.finrank ℝ 𝔤) → ℝ) → ℝ} {L : (Fin (Module.finrank ℝ 𝔤) → ℝ) →L[ℝ] ℝ}
    {ρ : ℝ → Module.Dual ℝ 𝔤} {dH : 𝔤} {t₀ : ℝ}
    (hf : HasFDerivAt f L (fun i ↦ ρ t₀ (Module.finBasis ℝ 𝔤 i)))
    (hρ : ∀ η : 𝔤, HasDerivAt (fun t ↦ ρ t η) (-lieCoadjoint dH (ρ t₀) η) t₀) :
    let b := Module.finBasis ℝ 𝔤; let dF : 𝔤 := ∑ i, L (Pi.single i 1) • b i
    HasVariationalDerivAt (fun μ ↦ f (fun i ↦ μ (b i))) (ρ t₀) dF ∧
      HasDerivAt (fun t ↦ f (fun i ↦ ρ t (b i))) (liePoissonBracketAt (ρ t₀) dF dH) t₀ := by
  intro b dF
  have hL (w : Fin (Module.finrank ℝ 𝔤) → ℝ) : L w = ∑ i, w i * L (Pi.single i 1) := by
    simpa [map_sum, map_smul, smul_eq_mul] using congrArg L
      (show w = ∑ i, w i • Pi.single i (1 : ℝ) from by ext j; simp [Pi.single_apply])
  refine ⟨fun ν ↦ ?_, ?_⟩
  · have hc : HasDerivAt (fun t : ℝ ↦ fun i ↦ (ρ t₀ + t • ν) (b i)) (fun i ↦ ν (b i)) 0 :=
      hasDerivAt_pi.mpr fun i ↦ by
        simpa [one_mul] using ((hasDerivAt_id' 0).mul_const (ν (b i))).const_add (ρ t₀ (b i))
    refine ((by simpa using hf : HasFDerivAt f L _).comp_hasDerivAt 0 hc).congr_deriv ?_
    rw [hL]; simp only [dF, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · refine (hf.comp_hasDerivAt t₀ (hasDerivAt_pi.mpr fun i ↦ hρ (b i))).congr_deriv ?_
    rw [hL, liePoissonBracketAt_apply, sum_lie, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_lie, map_smul, lieCoadjoint_apply, ← map_neg, ← lie_skew dH (b i), neg_neg,
        smul_eq_mul]; ring
end VariationalEvolution
section VectorFieldAdjoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H₀ : Type*} [TopologicalSpace H₀] {I : ModelWithCorners ℝ E H₀}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₀ M] [IsManifold I ∞ M]
/-- In `NegLieBracket (LieAlgebroid.tangent I M).Sections`, `ad_X Y` equals `-[X, Y]_{JL}`. -/
theorem ad_negLieBracket_sections_apply
    (X Y : NegLieBracket (LieAlgebroid.tangent I M).Sections) (x : M) :
    (LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _
        (LieAlgebra.ad ℝ (NegLieBracket (LieAlgebroid.tangent I M).Sections) X Y)) x =
      -mlieBracket I ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X))
        ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ Y)) x := by
  rw [LieAlgebra.ad_apply, NegLieBracket.equiv_lie, map_neg, ContMDiffSection.coe_neg,
    Pi.neg_apply, LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
end VectorFieldAdjoint
/-! ### Section 2.1: Symplectic Manifolds and Dynamics -/
section SymplecticFoundations
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- On a `2n`-dimensional manifold, `σ` is nondegenerate iff `σ^n` vanishes nowhere. -/
theorem isNondegenerate_iff_wedgePow_apply_ne_zero [FiniteDimensional ℝ E] {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) (σ : SmoothTwoForm I M) :
    σ.IsNondegenerate ↔ ∀ x : M, (SmoothForm.wedgePow σ n).1 x ≠ 0 := by
  rw [σ.isNondegenerate_iff_volumeForm_apply_ne_zero hn]; refine forall_congr' fun x ↦ ?_
  rw [σ.volumeForm_apply, SmoothForm.wedgePow_apply, smul_ne_zero_iff]
  exact and_iff_right (by positivity)
/-- Signed symplectic volume form `((-1)^(n(n-1)/2) / n!) Ω^n`. -/
def symplecticSignedVolume (σ : SmoothTwoForm I M) (n : ℕ) : SmoothForm I M ℝ (2 * n) :=
  ((-1 : ℝ) ^ (n * (n - 1) / 2)) • σ.volumeForm n
theorem symplecticSignedVolume_def (σ : SmoothTwoForm I M) (n : ℕ) :
    symplecticSignedVolume σ n = ((-1 : ℝ) ^ (n * (n - 1) / 2)) • σ.volumeForm n := by rfl
@[simp, grind =] theorem symplecticSignedVolume_apply (σ : SmoothTwoForm I M) (n : ℕ) (x : M) :
    (symplecticSignedVolume σ n).1 x =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) • (σ.1 x).wedgePow n := by
  rw [symplecticSignedVolume_def, Submodule.coe_smul, Pi.smul_apply, σ.volumeForm_apply,
    smul_smul]
theorem symplecticSignedVolume_apply_ne_zero [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) (x : M) :
    (symplecticSignedVolume σ n).1 x ≠ 0 := by
  rw [symplecticSignedVolume_def, Submodule.coe_smul, Pi.smul_apply, smul_ne_zero_iff]
  exact ⟨pow_ne_zero _ (by norm_num), hσ.volumeForm_apply_ne_zero hn x⟩
/-- A smooth two-form `σ` is exact symplectic if it is symplectic and `σ = -dθ` for some `θ`. -/
def IsExactSymplectic (σ : SmoothTwoForm I M) : Prop :=
  σ.IsSymplectic ∧ ∃ θ : SmoothForm I M ℝ 1, σ = -mextDerivₗ I 1 θ
@[simp, grind =] theorem isExactSymplectic_iff (σ : SmoothTwoForm I M) :
    IsExactSymplectic σ ↔ σ.IsSymplectic ∧ ∃ θ : SmoothForm I M ℝ 1, σ = -mextDerivₗ I 1 θ :=
  Iff.rfl
/-- Symplectic flat map `♭^s : X(M) → Γ¹(M)` given by contraction `X ↦ ι_X σ`. -/
def sympFlat (σ : SmoothTwoForm I M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] SmoothForm I M ℝ 1 := σ.interiorₗ
theorem sympFlat_def (σ : SmoothTwoForm I M) : sympFlat σ = σ.interiorₗ := by rfl
/-- Pointwise symplectic sharp map `♯^s_x : T^*_x M →L[ℝ] T_x M`. -/
def sympSharpAt {σ : SmoothTwoForm I M} (_hσ : σ.IsNondegenerate) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x := (σ.flat x).inverse
theorem sympSharpAt_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M) :
    sympSharpAt hσ x = (σ.flat x).inverse := by rfl
/-- Canonical symplectic Poisson bivector `Λ^s_x(α, β) = σ_x(♯^s_x α, ♯^s_x β)`. -/
def sympBivectorAt {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  SmoothBundleForm.eval₂ σ x (sympSharpAt hσ x α) (sympSharpAt hσ x β)
theorem sympBivectorAt_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : sympBivectorAt hσ x α β =
      SmoothBundleForm.eval₂ σ x (sympSharpAt hσ x α) (sympSharpAt hσ x β) := by rfl
theorem sympBivectorAt_skew {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : sympBivectorAt hσ x α β = -sympBivectorAt hσ x β α := by
  rw [sympBivectorAt_def, sympBivectorAt_def, SmoothBundleForm.eval₂_swap]
/-- A diffeomorphism `φ : M ≃ₘ⟮I, I⟯ M` is symplectic for `σ` if `φ^* σ = σ`. -/
def IsSymplecticDiffeo (σ : SmoothTwoForm I M) (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  SmoothForm.mpullback φ φ.contMDiff σ = σ
@[simp, grind =] theorem isSymplecticDiffeo_iff (σ : SmoothTwoForm I M) (φ : M ≃ₘ⟮I, I⟯ M) :
    IsSymplecticDiffeo σ φ ↔ SmoothForm.mpullback φ φ.contMDiff σ = σ := Iff.rfl
theorem isSymplecticDiffeo_refl (σ : SmoothTwoForm I M) :
    IsSymplecticDiffeo σ (Diffeomorph.refl I M ∞) := by
  change SmoothForm.mpullback id contMDiff_id σ = σ
  rw [SmoothForm.mpullback_id, LinearMap.id_apply]
theorem IsSymplecticDiffeo.trans {σ : SmoothTwoForm I M} {φ ψ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsSymplecticDiffeo σ φ) (hψ : IsSymplecticDiffeo σ ψ) :
    IsSymplecticDiffeo σ (φ.trans ψ) := by
  change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) σ = σ
  rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff, hψ, hφ]
theorem IsSymplecticDiffeo.symm {σ : SmoothTwoForm I M} {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsSymplecticDiffeo σ φ) : IsSymplecticDiffeo σ φ.symm :=
  SmoothForm.mpullback_symm_eq_of_mpullback_eq hφ
section FiniteDimSymplectic
variable [FiniteDimensional ℝ E]
/-- Symplectic sharp isomorphism `♯^s : Γ¹(M) → X(M)` inverse to `sympFlat`. -/
def sympSharp {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  hσ.interiorEquiv.symm.toLinearMap
theorem sympSharp_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    sympSharp hσ = hσ.interiorEquiv.symm.toLinearMap := by rfl
@[simp] theorem sympFlat_sympSharp {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) : sympFlat σ (sympSharp hσ α) = α :=
  hσ.interiorₗ_interiorEquiv_symm α
@[simp] theorem sympSharp_sympFlat {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : sympSharp hσ (sympFlat σ X) = X := by
  rw [sympSharp_def, sympFlat_def, LinearEquiv.coe_coe, ← hσ.interiorEquiv_apply,
    hσ.interiorEquiv.symm_apply_apply]
@[simp, grind =] theorem sympSharp_apply {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) (x : M) :
    sympSharp hσ α x = sympSharpAt hσ x (SmoothForm.degreeOneEquiv α x) := by
  rw [sympSharp_def, LinearEquiv.coe_coe, hσ.interiorEquiv_symm_apply, sympSharpAt_def]
theorem sympSharpAt_pairing {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    SmoothBundleForm.eval₂ σ x (sympSharpAt hσ x α) v = α v := by
  rw [← σ.flat_apply, sympSharpAt_def]
  exact congrArg (· v) ((hσ.isInvertible_flat x).self_apply_inverse α)
@[simp, grind =] theorem sympBivectorAt_apply {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : sympBivectorAt hσ x α β =
      α (sympSharpAt hσ x β) := by rw [sympBivectorAt_def, sympSharpAt_pairing]
/-- Agreement between `sympBivectorAt` and the Poisson bivector of `symplecticPoissonBracket`. -/
theorem sympBivectorAt_eq_poissonBivectorAt [T2Space M] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    (σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed
        hσ.isNondegenerate).isAlternatingBiderivation.bivectorAt x α β =
      sympBivectorAt hσ.isNondegenerate x α β := by
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  obtain ⟨g, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) β
  rw [LinearMap.IsAlternatingBiderivation.bivectorAt_mvfderiv,
    TauCeti.SmoothTwoForm.symplecticPoissonBracket_apply, σ.poissonBracket_def,
    sympBivectorAt_def, sympSharpAt_def]
  simp_rw [σ.hamiltonianVectorField_def]
theorem biderivSharpAt_symplectic_eq_sympSharpAt [T2Space M] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    biderivSharpAt (σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed
        hσ.isNondegenerate).isAlternatingBiderivation x α =
      sympSharpAt hσ.isNondegenerate x α := by
  apply (hσ.isNondegenerate.isInvertible_flat x).injective; ext v
  rw [σ.flat_apply, SmoothBundleForm.eval₂_swap, ← σ.flat_apply, biderivSharpAt_apply_pair,
    sympBivectorAt_eq_poissonBivectorAt hσ, sympBivectorAt_apply, σ.flat_apply,
    SmoothBundleForm.eval₂_swap, neg_neg, sympSharpAt_pairing, σ.flat_apply, sympSharpAt_pairing]
theorem biderivSharp_symplectic_eq_sympSharp [T2Space M] [BoundarylessManifold I M]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic) (α : SmoothForm I M ℝ 1) :
    biderivSharp (σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed
        hσ.isNondegenerate).isAlternatingBiderivation α = sympSharp hσ.isNondegenerate α := by
  ext x; rw [biderivSharp_apply, sympSharp_apply, biderivSharpAt_symplectic_eq_sympSharpAt hσ]
/-- Smooth symplectic Hamiltonian vector field `X_H^s` of `H : C^∞⟮I, M; ℝ⟯`. -/
def sympHamVF {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : C^∞⟮I, M; ℝ⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨σ.hamiltonianVectorField H,
    hσ.contMDiff_hamiltonianVectorField le_rfl (H.contMDiff.of_le (by simp))⟩
theorem sympHamVF_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : C^∞⟮I, M; ℝ⟯) :
    sympHamVF hσ H = ⟨σ.hamiltonianVectorField H,
      hσ.contMDiff_hamiltonianVectorField le_rfl (H.contMDiff.of_le (by simp))⟩ := by rfl
@[simp, grind =] theorem sympHamVF_apply {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) : sympHamVF hσ H x = σ.hamiltonianVectorField H x := by rfl
private lemma isHamiltonianVectorField_sympHamVF {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (H : C^∞⟮I, M; ℝ⟯) : σ.IsHamiltonianVectorField
      (fun y ↦ (SmoothForm.ofFunction H).1 y 0) (sympHamVF hσ H) := by
  rw [SmoothForm.ofFunction_apply_zero,
    show ⇑(sympHamVF hσ H) = σ.hamiltonianVectorField H from funext (sympHamVF_apply hσ H)]
  exact hσ.isHamiltonianVectorField_hamiltonianVectorField H
theorem interior_sympHamVF {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (H : C^∞⟮I, M; ℝ⟯) :
    σ.interiorₗ (sympHamVF hσ H) = mextDerivₗ I 0 (SmoothForm.ofFunction H) :=
  (σ.isHamiltonianVectorField_iff_interiorₗ_eq).mp (isHamiltonianVectorField_sympHamVF hσ H)
theorem sympHamVF_eq_sympSharp {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (H : C^∞⟮I, M; ℝ⟯) :
    sympHamVF hσ H = sympSharp hσ (mextDerivₗ I 0 (SmoothForm.ofFunction H)) := by
  rw [← interior_sympHamVF hσ H]; exact (sympSharp_sympFlat hσ (sympHamVF hσ H)).symm
theorem sympHamVF_mem_symplecticVectorFields {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (H : C^∞⟮I, M; ℝ⟯) : sympHamVF hσ H ∈ σ.symplecticVectorFields :=
  σ.mem_symplecticVectorFields_of_isHamiltonianVectorField
    (isHamiltonianVectorField_sympHamVF hσ H)
theorem mlieDerivForm_sympHamVF_eq_zero {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (H : C^∞⟮I, M; ℝ⟯) : mlieDerivForm (sympHamVF hσ.isNondegenerate H) σ.1 = 0 :=
  (σ.mem_symplecticVectorFields_iff_mlieDerivForm_eq_zero hσ.isClosed).mp
    (sympHamVF_mem_symplecticVectorFields hσ.isNondegenerate H)
theorem sympPoissonBracket_eq_eval₂ {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F H : C^∞⟮I, M; ℝ⟯) (x : M) : σ.poissonBracket F H x =
      SmoothBundleForm.eval₂ σ x (sympHamVF hσ F x) (sympHamVF hσ H x) := by
  rw [σ.poissonBracket_def, sympHamVF_apply, sympHamVF_apply]
theorem sympPoissonBracket_eq_mvfderiv {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F H : C^∞⟮I, M; ℝ⟯) (x : M) : σ.poissonBracket F H x = mvfderiv I F x (sympHamVF hσ H x) :=
  hσ.poissonBracket_eq_mvfderiv F H x
omit [FiniteDimensional ℝ E] in
theorem sympPoissonBracket_eq_sympBivectorAt {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    σ.poissonBracket F H x = sympBivectorAt hσ x (mvfderiv I F x) (mvfderiv I H x) := by
  rw [σ.poissonBracket_def, sympBivectorAt_def, sympSharpAt_def]
  simp_rw [σ.hamiltonianVectorField_def]
/-- Lie bracket of symplectic Hamiltonian vector fields: `[X_H^s, X_F^s] = -X_{{H, F}^s}^s`. -/
theorem mlieBracket_sympHamVF {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (H F : C^∞⟮I, M; ℝ⟯) (x : M) :
    mlieBracket I (sympHamVF hσ.isNondegenerate H) (sympHamVF hσ.isNondegenerate F) x =
      -σ.hamiltonianVectorField (σ.poissonBracket H F) x := by
  have hfn G : ⇑(sympHamVF hσ.isNondegenerate G) = σ.hamiltonianVectorField G :=
    funext (sympHamVF_apply hσ.isNondegenerate G)
  rw [hfn H, hfn F, hσ.isNondegenerate.hamiltonianVectorField_poissonBracket hσ.isClosed
    (H.contMDiff.of_le (by simp)) (F.contMDiff.of_le (by simp)), Pi.neg_apply, neg_neg]
/-- Lie algebra homomorphism `(C^∞(M), {·, ·}^s) → (X_s(M), -[·, ·])` sending `H` to `X_H^s`. -/
def sympHamLieHom (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    σ.PoissonLieAlgebra hσ →ₗ⁅ℝ⁆ NegLieBracket (σ.symplecticLieSubalgebra hσ.isClosed) where
  toFun H := (NegLieBracket.equiv ℝ _).symm (-σ.negHamiltonianLieHom hσ H)
  map_add' _ _ := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [map_add, LinearEquiv.apply_symm_apply, neg_add]
  map_smul' r H := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply, map_smul, smul_neg]
  map_lie' {H F} := by
    apply (NegLieBracket.equiv ℝ _).injective
    simp only [NegLieBracket.equiv_lie, LinearEquiv.apply_symm_apply, LieHom.map_lie, lie_neg,
      neg_lie, neg_neg]
theorem sympHamLieHom_eq_neg_negHamiltonianLieHom (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (H : σ.PoissonLieAlgebra hσ) : NegLieBracket.equiv ℝ _ (sympHamLieHom σ hσ H) =
      -σ.negHamiltonianLieHom hσ H := (NegLieBracket.equiv ℝ _).apply_symm_apply _
@[simp, grind =] theorem sympHamLieHom_apply (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (H : σ.PoissonLieAlgebra hσ) (x : M) :
    (LieAlgebroid.tangent I M).sectionsEquiv ((NegLieBracket.equiv ℝ _ (sympHamLieHom σ hσ H) :
        σ.symplecticLieSubalgebra hσ.isClosed) : (LieAlgebroid.tangent I M).Sections) x =
      σ.hamiltonianVectorField (σ.poissonLieAlgebraEquiv hσ H) x := by
  rw [sympHamLieHom_eq_neg_negHamiltonianLieHom, NegMemClass.coe_neg, map_neg,
    ContMDiffSection.coe_neg, Pi.neg_apply, σ.negHamiltonianLieHom_apply, neg_neg]
/-- Lie subalgebra `X_{s-ham}(M)` of Hamiltonian vector fields inside `NegLieBracket`. -/
def sympHamLieSubalgebra (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    LieSubalgebra ℝ (NegLieBracket (σ.symplecticLieSubalgebra hσ.isClosed)) :=
  (sympHamLieHom σ hσ).range
theorem const_mem_ker_sympHamLieHom (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (c : ℝ) :
    (σ.poissonLieAlgebraEquiv hσ).symm (ContMDiffMap.const c) ∈ (sympHamLieHom σ hσ).ker := by
  rw [LieHom.mem_ker, ← (NegLieBracket.equiv ℝ _).injective.eq_iff, map_zero,
    sympHamLieHom_eq_neg_negHamiltonianLieHom, neg_eq_zero, ← LieHom.mem_ker,
    σ.mem_ker_negHamiltonianLieHom_iff]
  exact fun x ↦ by rw [LinearEquiv.apply_symm_apply]; exact mvfderiv_const c
/-- On a connected symplectic manifold, the kernel of `sympHamLieHom` is the constants. -/
theorem mem_ker_sympHamLieHom_iff_const [ConnectedSpace M] (σ : SmoothTwoForm I M)
    (hσ : σ.IsSymplectic) (H : σ.PoissonLieAlgebra hσ) : H ∈ (sympHamLieHom σ hσ).ker ↔
      ∃ c : ℝ, σ.poissonLieAlgebraEquiv hσ H = ContMDiffMap.const c := by
  rw [LieHom.mem_ker, ← (NegLieBracket.equiv ℝ _).injective.eq_iff, map_zero,
    sympHamLieHom_eq_neg_negHamiltonianLieHom, neg_eq_zero, ← LieHom.mem_ker,
    σ.mem_ker_negHamiltonianLieHom_iff]
  refine ⟨fun hzero ↦ ?_, fun ⟨c, hc⟩ x ↦ by rw [hc]; exact mvfderiv_const c⟩
  rcases isEmpty_or_nonempty M with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, ContMDiffMap.ext fun x ↦ (he.false x).elim⟩
  · exact ⟨σ.poissonLieAlgebraEquiv hσ H x₀, ContMDiffMap.ext fun x ↦
      ((σ.poissonLieAlgebraEquiv hσ H).contMDiff.mdifferentiable
        (by simp)).apply_eq_of_mfderiv_eq_zero
        (fun y ↦ by rw [← mvfderiv_eq_zero_iff]; exact hzero y) x x₀⟩
end FiniteDimSymplectic
end SymplecticFoundations
section CotangentCanonical
variable {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
theorem cotangent_symplecticForm_eq_neg_dLiouville :
    TauCeti.CotangentBundle.symplecticForm I Q =
      -mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q) :=
  TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ
theorem cotangent_isExactSymplectic :
    IsExactSymplectic (TauCeti.CotangentBundle.symplecticForm I Q) :=
  ⟨TauCeti.CotangentBundle.isSymplectic_symplecticForm,
    ⟨TauCeti.CotangentBundle.liouvilleForm I Q, cotangent_symplecticForm_eq_neg_dLiouville⟩⟩
end CotangentCanonical
/-- Linear equivalence identifying `EuclideanSpace ℝ (Fin n)²` with `(Fin n → ℝ)²`. -/
def darbouxCoordEquiv (n : ℕ) : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ]
    ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.prodCongr
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
@[simp, grind =] theorem darbouxCoordEquiv_apply (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : darbouxCoordEquiv n u =
      (EuclideanSpace.equiv (Fin n) ℝ u.1, EuclideanSpace.equiv (Fin n) ℝ u.2) := by rfl
/-- Standard Darboux symplectic form `∑ i, dq^i ∧ dp_i` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def darbouxSymplecticForm (n : ℕ) : SymplecticForm ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport (darbouxCoordEquiv n)
theorem darbouxSymplecticForm_def (n : ℕ) : darbouxSymplecticForm n =
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport
      (darbouxCoordEquiv n) := by rfl
@[simp, grind =] theorem darbouxSymplecticForm_apply (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    darbouxSymplecticForm n u v = ∑ i : Fin n, (u.1 i * v.2 i - u.2 i * v.1 i) := by
  rw [darbouxSymplecticForm_def, SymplecticForm.transport_apply, stdSymplecticForm_apply]
  change (∑ i, (EuclideanSpace.equiv (Fin n) ℝ).symm v.2 i *
      (EuclideanSpace.equiv (Fin n) ℝ).symm u.1 i) -
    ∑ i, (EuclideanSpace.equiv (Fin n) ℝ).symm v.1 i *
      (EuclideanSpace.equiv (Fin n) ℝ).symm u.2 i = _
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
    change v.2 i * u.1 i - v.1 i * u.2 i = u.1 i * v.2 i - u.2 i * v.1 i; ring
/-- Standard Darboux symplectic two-form on `(Fin n → ℝ) × (Fin n → ℝ)` as a `SmoothTwoForm`. -/
def stdSymplectic (n : ℕ) :
    SmoothTwoForm 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (darbouxSymplecticForm n).constSmooth
theorem stdSymplectic_def (n : ℕ) : stdSymplectic n = (darbouxSymplecticForm n).constSmooth := by
  rfl
theorem stdSymplectic_isSymplectic (n : ℕ) : (stdSymplectic n).IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth (darbouxSymplecticForm n)
private lemma darboux_vec_decomp {n : ℕ} (w : (Fin n → ℝ) × (Fin n → ℝ)) :
    w = ∑ i : Fin n, (w.1 i • ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) +
      w.2 i • ((0, Pi.single i (1 : ℝ)) : (Fin n → ℝ) × (Fin n → ℝ))) := by
  ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
/-- Coordinate formula for `♯^s` on `(Fin n → ℝ) × (Fin n → ℝ)`: `♯^s(α) = (α_p, -α_q)`. -/
theorem stdSymplectic_sharp_apply (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ))
    (α : TangentSpace 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) x →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (sympSharpAt (stdSymplectic_isSymplectic n).isNondegenerate x α) =
      (fun i : Fin n ↦ α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1)),
       fun i : Fin n ↦ -α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
         (Pi.single i 1, 0))) := by
  have hnd := (stdSymplectic_isSymplectic n).isNondegenerate
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let rhs : (Fin n → ℝ) × (Fin n → ℝ) :=
    (fun i ↦ α (e.symm (0, Pi.single i 1)), fun i ↦ -α (e.symm (Pi.single i 1, 0)))
  suffices h : sympSharpAt hnd x α = e.symm rhs by rw [h, e.apply_symm_apply]
  apply (hnd.isInvertible_flat x).injective; ext w
  rw [sympSharpAt_def, (hnd.isInvertible_flat x).self_apply_inverse, (stdSymplectic n).flat_apply,
    stdSymplectic_def, SymplecticForm.fromTangentSpace_constSmooth_apply, e.apply_symm_apply,
    darbouxSymplecticForm_apply]
  conv_lhs => rw [← e.symm_apply_apply w, darboux_vec_decomp (e w)]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, rhs, neg_mul, sub_neg_eq_add]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Coordinate formula for the Hamiltonian vector field: `X_H^s(q, p) = (∂H/∂p, -∂H/∂q)`. -/
theorem stdSymplectic_hamiltonianVectorField_apply (n : ℕ) (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((stdSymplectic n).hamiltonianVectorField H x) =
      (fun i : Fin n ↦ fderiv ℝ H x (0, Pi.single i (1 : ℝ)),
       fun i : Fin n ↦ -fderiv ℝ H x (Pi.single i (1 : ℝ), 0)) := by
  have h := stdSymplectic_sharp_apply n x (mvfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) H x)
  rw [sympSharpAt_def, ← (stdSymplectic n).hamiltonianVectorField_def H x] at h
  refine h.trans (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;> simp [mvfderiv_eq_fderiv]
/-- Coordinate formula for the canonical Poisson bracket on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem stdSymplectic_poissonBracket_apply (n : ℕ) (F H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : (stdSymplectic n).poissonBracket F H x =
      ∑ i : Fin n, (fderiv ℝ F x (Pi.single i 1, 0) * fderiv ℝ H x (0, Pi.single i 1) -
        fderiv ℝ F x (0, Pi.single i 1) * fderiv ℝ H x (Pi.single i 1, 0)) := by
  rw [(stdSymplectic_isSymplectic n).isNondegenerate.poissonBracket_eq_mvfderiv,
    mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    stdSymplectic_hamiltonianVectorField_apply]
  change fderiv ℝ F x _ = _
  conv_lhs => rw [darboux_vec_decomp (fun i ↦ fderiv ℝ H x (0, Pi.single i 1),
    fun i ↦ -fderiv ℝ H x (Pi.single i 1, 0))]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring
/-- Hamilton's equations along an integral curve `γ` of `X_H^s` on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem stdSymplectic_integralCurve_equations (n : ℕ) (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    {γ : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hγ : IsMIntegralCurve γ ((stdSymplectic n).hamiltonianVectorField H)) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s ↦ (γ s).1 i) (fderiv ℝ H (γ t) (0, Pi.single i (1 : ℝ))) t ∧
      HasDerivAt (fun s ↦ (γ s).2 i) (-fderiv ℝ H (γ t) (Pi.single i (1 : ℝ), 0)) t := by
  have hode := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    (hγ.isMIntegralCurveOn Set.univ) t (Set.mem_univ t)).hasDerivAt Filter.univ_mem
  have hq : HasDerivAt (fun s ↦ (γ s).1 i)
      (((stdSymplectic n).hamiltonianVectorField H (γ t)).1 i) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hode
  have hp : HasDerivAt (fun s ↦ (γ s).2 i)
      (((stdSymplectic n).hamiltonianVectorField H (γ t)).2 i) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hode
  have hvf : ((stdSymplectic n).hamiltonianVectorField H (γ t) : (Fin n → ℝ) × (Fin n → ℝ)) = _ :=
    stdSymplectic_hamiltonianVectorField_apply n H (γ t)
  rw [hvf] at hq hp; exact ⟨hq, hp⟩
end Papers.arxiv_2308_10336
end
