module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Hamidine, Mahamane Saminou Ali,
   "Riemann-Poisson and K\"ahler-Poisson complex manifolds and structures", arXiv:2307.12739v1,
   https://arxiv.org/abs/2307.12739v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12739.ContravariantConnection
public import Papers.arxiv_2307_12739.HermitianKahler

import PaperLib.Geometry.Manifold.CartanCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Kähler-Poisson Structures and Refutations of Theorem 4.2

Definitions, non-vacuity witness (`isClassicalKahlerPoisson_complex_std`), and refutations
of Theorem 4.2 (`main.tex:529-538`, `arXiv:2307.12739`):
1. `theorem_4_2_riemannPoisson_not_hermitian`: `(ℂ, dx² + 2 dy², ∂_x ∧ ∂_y)` is complex
   Riemann-Poisson (with nonzero $J$-invariant $(1,1)$-Poisson bracket) yet `g` is not Hermitian,
   refuting Theorem 4.2 under both classical Kähler-Poisson and contravariant Kähler-Poisson
   notions.
2. `theorem_4_2_hermitian_riemannPoisson_not_classicalKahler`: `ℂ × ℂ` with warped Hermitian
   metric `(1 + x₂²)(dx₁² + dy₁²) + (dx₂² + dy₂²)` and `∂_{x₁} ∧ ∂_{y₁}` is complex
   Riemann-Poisson with Hermitian `g` and nonzero $J$-invariant $(1,1)$-Poisson bracket, yet its
   fundamental 2-form is not closed (not Kähler).
-/

public section
noncomputable section

open Bundle FiberBundle Manifold TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2307_12739

/-! ### Riemannian, Hermitian Riemannian, and Classical Kähler-Poisson Predicates -/

section Predicates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth nondegenerate metric `g` is Riemannian if `g_x(v, v) > 0` for all `x` and `v ≠ 0`. -/
def IsRiemannianMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v

/-- Characterization of `IsRiemannianMetric`. -/
@[simp] theorem isRiemannianMetric_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsRiemannianMetric g ↔ ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < g x v v := by rfl
end Predicates

section HermitianKahlerPredicates
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A Riemannian metric `g` on a complex manifold `M` is Hermitian if it is `J_M`-invariant. -/
def IsHermitianRiemannianMetric (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)) :
    Prop :=
  IsRiemannianMetric g ∧ ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
    g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = g x u v

/-- Characterization of `IsHermitianRiemannianMetric`. -/
@[simp] theorem isHermitianRiemannianMetric_iff
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)) :
    IsHermitianRiemannianMetric E g ↔ IsRiemannianMetric g ∧
      ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
        g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
          (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = g x u v := by rfl

/-- The fundamental 2-form `σ_x(u, v) = g_x(J_x u, v)` of a Hermitian metric `g` is Hermitian. -/
theorem isHermitian_of_fundamentalForm
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)}
    (hg : IsHermitianRiemannianMetric E g) {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      σ.eval₂ x u v = g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v) :
    σ.IsHermitian E := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [SmoothTwoForm.isHermitian_iff]
  exact ⟨SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
      rw [hσ x (J x u) (J x v), hσ x u v, hg.2 x (J x u) v],
    SmoothTwoForm.tames_iff.mpr fun x u hu ↦ by
      rw [hσ x u (J x u), hg.2 x u u]; exact hg.1 x u hu⟩

section ClassicalKahlerPoisson
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold 𝓘(ℝ, E) M]
  {B : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- A complex Riemann-Poisson manifold `(M, π, g)` is classically Kähler-Poisson if `g` is a
Hermitian Riemannian metric whose fundamental 2-form `σ_x(u, v) = g_x(J_x u, v)` is Kähler. -/
def IsClassicalKahlerPoisson (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)) : Prop :=
  IsPseudoRiemannPoisson hB g ∧ IsHermitianRiemannianMetric E g ∧
    ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, (∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      σ.eval₂ x u v = g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v) ∧
      σ.IsKahler E

/-- Characterization of `IsClassicalKahlerPoisson`. -/
@[simp] theorem isClassicalKahlerPoisson_iff (hB : B.IsPoissonBracket)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)) :
    IsClassicalKahlerPoisson E hB g ↔
      IsPseudoRiemannPoisson hB g ∧ IsHermitianRiemannianMetric E g ∧
        ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, (∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
          σ.eval₂ x u v = g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v) ∧
          σ.IsKahler E := by rfl

/-- Given an explicit fundamental 2-form `σ` for `g`, `IsClassicalKahlerPoisson` reduces to
`IsPseudoRiemannPoisson`, `IsHermitianRiemannianMetric`, and `σ.IsKahler E`. -/
theorem isClassicalKahlerPoisson_iff_of_fundamentalForm (hB : B.IsPoissonBracket)
    {g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := M)} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
      σ.eval₂ x u v = g x (SmoothAlmostComplexStructure.ofComplexManifold E M x u) v) :
    IsClassicalKahlerPoisson E hB g ↔
      IsPseudoRiemannPoisson hB g ∧ IsHermitianRiemannianMetric E g ∧ σ.IsKahler E := by
  refine ⟨fun ⟨hRP, hH, σ', hσ', hK⟩ ↦ ⟨hRP, hH, ?_⟩, fun ⟨hRP, hH, hK⟩ ↦ ⟨hRP, hH, σ, hσ, hK⟩⟩
  have heq : σ' = σ := Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, hσ', hσ]
  rwa [← heq]
end ClassicalKahlerPoisson
end HermitianKahlerPredicates

/-! ### Private Model-Space Helpers -/

section ModelSpaceHelpers
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ofComplexManifold_complex (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ z v : ℂ) =
      Complex.I * NormedSpace.fromTangentSpace (𝕜 := ℝ) z v :=
  SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ) (M := ℂ) z v
private lemma ofComplexManifold_prod (z : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) z v : ℂ × ℂ) =
      (Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).1,
        Complex.I * (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v).2) :=
  (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) z v).trans
    (Prod.ext rfl rfl)
private def constTangentSection (v : E) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯ :=
  ⟨fun x ↦ (v : TangentSpace 𝓘(ℝ, E) x), fun x ↦ (contMDiffAt_section_iff (IB := 𝓘(ℝ, E)) x).mpr <|
    (contMDiffAt_const (c := v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)⟩

variable [FiniteDimensional ℝ E]
private lemma fderiv_smoothCoord (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    fderiv ℝ (b.smoothCoord i) x = (b.coord i).toContinuousLinearMap := by
  rw [show (b.smoothCoord i : E → ℝ) = ((b.coord i).toContinuousLinearMap : E → ℝ) from
    funext (b.smoothCoord_apply i)]; exact (b.coord i).toContinuousLinearMap.fderiv
private lemma basis_smoothCoord_mextDeriv_apply (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    SmoothForm.degreeOneEquiv (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (b.smoothCoord i))) x =
      (b.coord i).toContinuousLinearMap := by
  ext v; rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, mvfderiv_eq_fderiv_apply,
    fderiv_smoothCoord]; rfl

private lemma degreeOneEquiv_sum_smul_dx [Fintype ι] (b : Module.Basis ι ℝ E)
    (c : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) (u : TangentSpace 𝓘(ℝ, E) x) :
    SmoothForm.degreeOneEquiv
      (∑ k : ι, c k • mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (b.smoothCoord k))) x u =
      ∑ k : ι, c k x * b.repr (u : E) k := by
  simp only [map_sum]
  rw [← ContMDiffSection.evalLinearMap_apply (𝕜 := ℝ) (I := 𝓘(ℝ, E))
    (F := E →L[ℝ] ℝ) (n := ∞) (V := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x, map_sum]
  simp only [ContMDiffSection.evalLinearMap_apply, FunLike.coe_sum]; rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply, smul_apply,
    basis_smoothCoord_mextDeriv_apply, smul_eq_mul]; rfl

private lemma isPseudoRiemannPoisson_of_basis [Finite ι] (b : Module.Basis ι ℝ E)
    {B : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hB : B.IsPoissonBracket) (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := E))
    (shVec : ι → E → E)
    (hsh : ∀ k x (w : E), g x (shVec k x : TangentSpace 𝓘(ℝ, E) x) w = b.coord k w)
    (hderiv_g : ∀ (i j k : ι) (h : C^∞⟮𝓘(ℝ, E), E; ℝ⟯),
      (∀ x, h x = b.coord j (shVec k x)) → B (b.smoothCoord i) h = 0)
    (hB_const : ∀ j k : ι,
      ∃ c : ℝ, B (b.smoothCoord j) (b.smoothCoord k) = algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ c) :
    IsPseudoRiemannPoisson hB g := by
  have : Fintype ι := Fintype.ofFinite ι
  let gStar := g.cometric; let D := leviCivitaContravariant hB gStar
  let dx (i : ι) := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (b.smoothCoord i))
  have hL0 : ∀ (L : SmoothForm 𝓘(ℝ, E) E ℝ 1 →ₗ[C^∞⟮𝓘(ℝ, E), E; ℝ⟯] C^∞⟮𝓘(ℝ, E), E; ℝ⟯),
      (∀ i : ι, L (dx i) = 0) → ∀ γ, L γ = 0 := fun L hL γ ↦ by
    have hγ : γ = ∑ i : ι, SmoothForm.evalVectorField γ (constTangentSection (b i)) • dx i := by
      apply SmoothForm.degreeOneEquiv.injective; refine ContMDiffSection.ext fun x ↦ ?_; ext v
      let v' : E := v; let f : E →L[ℝ] ℝ := SmoothForm.degreeOneEquiv γ x
      rw [degreeOneEquiv_sum_smul_dx]; change f v' = _; nth_rw 1 [← b.sum_repr v']; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, SmoothForm.evalVectorField_apply, mul_comm]
      simp only [constTangentSection]; rfl
    rw [hγ, map_sum]; simp [hL]
  have hdg (i j k : ι) : anchorDeriv hB (dx i) (gStar.eval (dx j) (dx k)) = 0 := by
    rw [anchorDeriv_mextDeriv_ofFunction]; refine hderiv_g i j k _ fun x ↦ ?_
    rw [CotangentNondegenerateMetric.eval_apply, ContMDiffNondegenerateMetric.cometric_apply,
      ((g.eq_sharp_iff x (shVec k x : TangentSpace 𝓘(ℝ, E) x)
        (SmoothForm.degreeOneEquiv (dx k) x).toLinearMap).mpr fun w ↦ by
          rw [basis_smoothCoord_mextDeriv_apply]; exact hsh k x w).symm,
      basis_smoothCoord_mextDeriv_apply]; rfl
  have hkosz (i j : ι) : hB.oneFormKoszulBracket (dx i) (dx j) = 0 := by
    rw [hB.oneFormKoszulBracket_mextDeriv_ofFunction]; obtain ⟨c, hc⟩ := hB_const i j; rw [hc]
    apply SmoothForm.degreeOneEquiv.injective; ext x v
    rw [SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, map_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply, zero_apply, mvfderiv_eq_fderiv_apply]
    change fderiv ℝ (fun _ : E ↦ c) x (v : E) = 0; rw [fderiv_const_apply]; rfl
  have hcov (i j : ι) : D.covDeriv (dx i) (dx j) = 0 := by
    apply SmoothForm.degreeOneEquiv.injective; refine ContMDiffSection.ext fun x ↦ ?_
    apply (gStar.flat x).injective; ext v; let v' : E →L[ℝ] ℝ := v
    let γ := ∑ k : ι, (algebraMap ℝ C^∞⟮𝓘(ℝ, E), E; ℝ⟯ (v' (b k))) • dx k
    have hγx : SmoothForm.degreeOneEquiv γ x = v := by
      ext u; let u' : E := u; rw [degreeOneEquiv_sum_smul_dx]
      change ∑ k : ι, v' (b k) * b.repr u' k = v' u'; nth_rw 2 [← b.sum_repr u']; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
    have heval0 : gStar.eval (D.covDeriv (dx i) (dx j)) γ = 0 := by
      rw [eval_leviCivitaContravariant, ← koszulRhsLinear_apply]
      refine hL0 (koszulRhsLinear hB gStar (dx i) (dx j)) (fun k ↦ ?_) γ
      rw [koszulRhsLinear_apply]
      have hz (α : SmoothForm 𝓘(ℝ, E) E ℝ 1) : gStar.eval 0 α = 0 := by
        ext y; simp [CotangentNondegenerateMetric.eval_apply]
      simp [koszulRhs_def, hdg, hkosz, hz]
    simpa only [CotangentNondegenerateMetric.flat_apply_apply,
      CotangentNondegenerateMetric.eval_apply, hγx, map_zero, ContMDiffSection.coe_zero,
      Pi.zero_apply, zero_apply, LinearMap.zero_apply, ContMDiffMap.coe_zero] using
        congrArg (· x) heval0
  have h0 (i j k : ι) : covDerivBivector D (dx i) (dx j) (dx k) = 0 := by
    rw [covDerivBivector_def, hcov i j, hcov i k, hB.oneFormPairing_mextDeriv_ofFunction]
    obtain ⟨c, hc⟩ := hB_const j k
    rw [hc, anchorDeriv_algebraMap_right, map_zero, LinearMap.zero_apply, map_zero]; simp
  have hlin (F : SmoothForm 𝓘(ℝ, E) E ℝ 1 → C^∞⟮𝓘(ℝ, E), E; ℝ⟯)
      (ha : ∀ α β, F (α + β) = F α + F β) (hs : ∀ f α, F (f • α) = f * F α)
      (hb : ∀ i, F (dx i) = 0) : ∀ α, F α = 0 :=
    hL0 ⟨⟨F, ha⟩, fun f α ↦ by simpa [smul_eq_mul] using hs f α⟩ hb
  have h1 (j k) := hlin (fun ξ ↦ covDerivBivector D ξ (dx j) (dx k))
    (fun _ _ ↦ covDerivBivector_add_first ..) (fun _ _ ↦ covDerivBivector_smul_first ..)
    (fun i ↦ h0 i j k)
  have h2 (k α) := hlin (fun ξ ↦ covDerivBivector D α ξ (dx k))
    (fun _ _ ↦ covDerivBivector_add_second ..) (fun _ _ ↦ covDerivBivector_smul_second ..)
    (fun j ↦ h1 j k α)
  rw [isPseudoRiemannPoisson_iff, isRiemannPoisson_iff]; intro α β
  exact hlin (fun ξ ↦ covDerivBivector D α β ξ) (fun _ _ ↦ covDerivBivector_add_third ..)
    (fun _ _ ↦ covDerivBivector_smul_third ..) (fun k ↦ h2 k α β)
end ModelSpaceHelpers

/-! ### Complex Plane: Non-Vacuity Witness and Disproof 1 of Theorem 4.2 -/

section ComplexPlaneExamples

/-- Standard Darboux Poisson bracket `{f, g} = ∂_x f · ∂_y g - ∂_y f · ∂_x g` on `ℂ`. -/
def complexDarbouxBracket :
    C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ :=
  LinearMap.wedgeBiderivation (lineDerivation ℝ Complex.I) (lineDerivation ℝ (1 : ℂ))

/-- Pointwise evaluation formula for `complexDarbouxBracket`. -/
@[simp] theorem complexDarbouxBracket_apply (f g : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯) (z : ℂ) :
    complexDarbouxBracket f g z =
      fderiv ℝ f z 1 * fderiv ℝ g z Complex.I - fderiv ℝ f z Complex.I * fderiv ℝ g z 1 := by
  change LinearMap.wedgeBiderivation (lineDerivation ℝ Complex.I) (lineDerivation ℝ (1 : ℂ)) f g z
    = _
  rw [LinearMap.wedgeBiderivation_apply]; simp [lineDerivation_apply_apply]

/-- `complexDarbouxBracket` is a Poisson bracket on `ℂ`. -/
theorem isPoissonBracket_complexDarbouxBracket : complexDarbouxBracket.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (commute_lineDerivation _ _)

/-- `complexDarbouxBracket` is nonzero (`{x, y} = 1`). -/
theorem complexDarbouxBracket_ne_zero : complexDarbouxBracket ≠ 0 := fun h0 ↦ by
  have h1 : complexDarbouxBracket (Complex.basisOneI.smoothCoord 0)
      (Complex.basisOneI.smoothCoord 1) 0 = 1 := by
    rw [complexDarbouxBracket_apply, fderiv_smoothCoord, fderiv_smoothCoord]; simp
  rw [h0] at h1; simp at h1

private def diagComplexBilin (a c : ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  a • Complex.reCLM.smulRight Complex.reCLM + c • Complex.imCLM.smulRight Complex.imCLM
private lemma diagComplexBilin_apply (a c : ℝ) (u v : ℂ) :
    diagComplexBilin a c u v = a * (u.re * v.re) + c * (u.im * v.im) := by
  simp [diagComplexBilin, smul_eq_mul]
private lemma diagComplexBilin_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {u : ℂ} (hu : u ≠ 0) :
    0 < diagComplexBilin a c u u := by
  rw [diagComplexBilin_apply]; have h := Complex.normSq_pos.mpr hu; rw [Complex.normSq_apply] at h
  by_cases hre : u.re = 0
  · rw [hre] at h ⊢; nlinarith
  · nlinarith [mul_self_pos.mpr hre, mul_self_nonneg u.im]
private def diagComplexMetric (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := ℂ) :=
  constNondegenerateMetric (diagComplexBilin a c)
    ⟨fun u v ↦ by change diagComplexBilin a c u v = diagComplexBilin a c v u
                  simp only [diagComplexBilin_apply]; ring⟩
    ⟨fun u hu ↦ by_contra fun hne ↦ (diagComplexBilin_pos ha hc hne).ne' (hu u),
     fun v hv ↦ by_contra fun hne ↦ (diagComplexBilin_pos ha hc hne).ne' (hv v)⟩
private lemma isPseudoRiemannPoisson_diagComplexMetric {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IsPseudoRiemannPoisson isPoissonBracket_complexDarbouxBracket
      (diagComplexMetric a c ha hc) := by
  let b := Complex.basisOneI
  refine isPseudoRiemannPoisson_of_basis b isPoissonBracket_complexDarbouxBracket
    (diagComplexMetric a c ha hc)
    (fun k _ ↦ if k = 0 then (a⁻¹ : ℝ) • (1 : ℂ) else (c⁻¹ : ℝ) • Complex.I) ?_ ?_ ?_
  · intro k _ w
    change diagComplexBilin a c (if k = 0 then (a⁻¹ : ℝ) • (1 : ℂ) else (c⁻¹ : ℝ) • Complex.I) w = _
    fin_cases k <;> simp [diagComplexBilin_apply, b, ha.ne', hc.ne']
  · intro _ j k h hh; ext z
    rw [complexDarbouxBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      show (h : ℂ → ℝ) = fun _ ↦ _ from funext hh]; simp [fderiv_const_apply]
  · intro j k
    refine ⟨if j = 0 ∧ k = 1 then 1 else if j = 1 ∧ k = 0 then -1 else 0,
      ContMDiffMap.ext fun _ ↦ ?_⟩
    rw [complexDarbouxBracket_apply, fderiv_smoothCoord, fderiv_smoothCoord]
    fin_cases j <;> fin_cases k <;> simp [b]

/-- Standard Euclidean Riemannian metric `g(u, v) = u.re * v.re + u.im * v.im` on `ℂ`. -/
def stdComplexMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := ℂ) :=
  diagComplexMetric 1 1 zero_lt_one zero_lt_one

/-- Pointwise evaluation formula for `stdComplexMetric`. -/
@[simp] theorem stdComplexMetric_apply (z u v : ℂ) :
    stdComplexMetric z u v = u.re * v.re + u.im * v.im := by
  change diagComplexBilin 1 1 u v = _; simp [diagComplexBilin_apply]

/-- `stdComplexMetric` is a Hermitian Riemannian metric on `ℂ`. -/
theorem isHermitianRiemannianMetric_stdComplexMetric :
    IsHermitianRiemannianMetric ℂ stdComplexMetric := by
  refine ⟨fun _ _ hv ↦ diagComplexBilin_pos zero_lt_one zero_lt_one hv, fun z u v ↦ ?_⟩
  change stdComplexMetric z _ _ = stdComplexMetric z
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u) (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
  rw [ofComplexManifold_complex, ofComplexManifold_complex]
  simp only [stdComplexMetric_apply, Complex.I_mul_re, Complex.I_mul_im]; ring

/-- **Non-vacuity witness**: `ℂ` with `stdComplexMetric` and nonzero `complexDarbouxBracket` is a
genuine classical Kähler-Poisson manifold. -/
theorem isClassicalKahlerPoisson_complex_std :
    IsClassicalKahlerPoisson ℂ isPoissonBracket_complexDarbouxBracket stdComplexMetric ∧
      complexDarbouxBracket ≠ 0 := by
  refine ⟨⟨isPseudoRiemannPoisson_diagComplexMetric zero_lt_one zero_lt_one,
    isHermitianRiemannianMetric_stdComplexMetric, complexPlaneKahlerForm, fun z u v ↦ ?_,
    isKahler_complexPlaneKahlerForm⟩, complexDarbouxBracket_ne_zero⟩
  let u' : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z u
  let v' : ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
  rw [complexPlaneKahlerForm_eval₂]; change u'.re * v'.im - u'.im * v'.re = stdComplexMetric z _ v'
  rw [ofComplexManifold_complex]
  simp only [stdComplexMetric_apply, Complex.I_mul_re, Complex.I_mul_im]; ring

/-- Flat anisotropic non-Hermitian Riemannian metric `dx² + 2 dy²` on `ℂ`. -/
def anisotropicMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ)) (M := ℂ) :=
  diagComplexMetric 1 2 zero_lt_one zero_lt_two

/-- Pointwise evaluation formula for `anisotropicMetric`. -/
@[simp] theorem anisotropicMetric_apply (z u v : ℂ) :
    anisotropicMetric z u v = u.re * v.re + 2 * (u.im * v.im) := by
  change diagComplexBilin 1 2 u v = _; simp [diagComplexBilin_apply]

/-- `anisotropicMetric` is a Riemannian metric on `ℂ`. -/
theorem isRiemannianMetric_anisotropicMetric : IsRiemannianMetric anisotropicMetric :=
  fun _ _ hv ↦ diagComplexBilin_pos zero_lt_one zero_lt_two hv

/-- `(ℂ, complexDarbouxBracket, anisotropicMetric)` is a complex Riemann-Poisson manifold. -/
theorem isPseudoRiemannPoisson_anisotropicMetric :
    IsPseudoRiemannPoisson isPoissonBracket_complexDarbouxBracket anisotropicMetric :=
  isPseudoRiemannPoisson_diagComplexMetric zero_lt_one zero_lt_two

/-- `anisotropicMetric` is not Hermitian on `ℂ` (`g(i, i) = 2 ≠ 1 = g(1, 1)`). -/
theorem not_isHermitianRiemannianMetric_anisotropicMetric :
    ¬ IsHermitianRiemannianMetric ℂ anisotropicMetric := fun hH ↦ by
  let e₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (1 : ℂ); have h1 := hH.2 (0 : ℂ) e₁ e₁
  change anisotropicMetric 0 _ _ = anisotropicMetric 0 (1 : ℂ) (1 : ℂ) at h1
  rw [ofComplexManifold_complex] at h1
  change anisotropicMetric (0 : ℂ) (Complex.I * (1 : ℂ)) (Complex.I * (1 : ℂ)) =
    anisotropicMetric (0 : ℂ) (1 : ℂ) (1 : ℂ) at h1
  simp only [anisotropicMetric_apply, mul_one, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im] at h1; norm_num at h1

/-- **Disproof 1 of Theorem 4.2 (`main.tex:529-538`, `arXiv:2307.12739`)**:
On `ℂ`, `dx² + 2 dy²` with `complexDarbouxBracket` is complex Riemann-Poisson yet not Hermitian. -/
theorem theorem_4_2_riemannPoisson_not_hermitian :
    IsRiemannianMetric anisotropicMetric ∧ complexDarbouxBracket ≠ 0 ∧
      IsPseudoRiemannPoisson isPoissonBracket_complexDarbouxBracket anisotropicMetric ∧
      ¬ IsHermitianRiemannianMetric ℂ anisotropicMetric :=
  ⟨isRiemannianMetric_anisotropicMetric, complexDarbouxBracket_ne_zero,
    isPseudoRiemannPoisson_anisotropicMetric, not_isHermitianRiemannianMetric_anisotropicMetric⟩
end ComplexPlaneExamples

/-! ### Warped Hermitian Riemann-Poisson Manifold on `ℂ × ℂ` (Disproof 2 of Theorem 4.2) -/

section WarpedC2Counterexample

/-- Strictly positive smooth warping factor `w(z₁, z₂) = 1 + (Re z₂)²` on `ℂ × ℂ`. -/
def warpFactor : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun z ↦ 1 + z.2.re ^ 2,
    (contDiff_const.add (((Complex.reCLM.comp (.snd ℝ ℂ ℂ)).contDiff).pow 2)).contMDiff⟩

/-- Pointwise evaluation of `warpFactor`. -/
@[simp] theorem warpFactor_apply (z : ℂ × ℂ) : warpFactor z = 1 + z.2.re ^ 2 := by rfl

private def warpedHermitianBilin (z : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ (1 + z.2.re ^ 2) * (u.1.re * v.1.re + u.1.im * v.1.im) +
            (u.2.re * v.2.re + u.2.im * v.2.im)
          map_add' := fun _ _ ↦ by simp; ring
          map_smul' := fun _ _ ↦ by simp; ring }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp; ring }
private lemma warpedHermitian_pos (z u : ℂ × ℂ) (hu : u ≠ 0) : 0 < warpedHermitianBilin z u u := by
  change 0 < (1 + z.2.re ^ 2) * (u.1.re * u.1.re + u.1.im * u.1.im) +
    (u.2.re * u.2.re + u.2.im * u.2.im)
  have hw : 0 < 1 + z.2.re ^ 2 := by positivity
  by_cases hu1 : u.1 = 0
  · have h2p := Complex.normSq_pos.mpr fun hu2 ↦ hu (Prod.ext hu1 hu2)
    rw [Complex.normSq_apply] at h2p; nlinarith [mul_self_nonneg u.1.re, mul_self_nonneg u.1.im]
  · have h1p := Complex.normSq_pos.mpr hu1
    rw [Complex.normSq_apply] at h1p; nlinarith [mul_self_nonneg u.2.re, mul_self_nonneg u.2.im]

/-- Globally smooth warped Hermitian Riemannian metric
`g_{(z₁, z₂)}((u₁, u₂), (v₁, v₂)) = (1 + (Re z₂)²)(u₁·v₁) + (u₂·v₂)` on `ℂ × ℂ`. -/
def warpedHermitianMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℂ × ℂ)) (M := ℂ × ℂ) where
  toContMDiffSection :=
    ⟨fun z ↦ (warpedHermitianBilin z :
        TangentSpace 𝓘(ℝ, ℂ × ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ) z →L[ℝ] ℝ), by
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℂ × ℂ)) (F := ℂ × ℂ)
        (V := TangentSpace 𝓘(ℝ, ℂ × ℂ)) (G := (ℂ × ℂ) →L[ℝ] ℝ)
        (W := fun y : ℂ × ℂ ↦ TangentSpace 𝓘(ℝ, ℂ × ℂ) y →L[ℝ] ℝ)
        (fun z ↦ warpedHermitianBilin z)).mpr fun X hX ↦ ?_
      refine (TauCeti.Manifold.contMDiff_hom_iff (I := 𝓘(ℝ, ℂ × ℂ)) (F := ℂ × ℂ)
        (V := TangentSpace 𝓘(ℝ, ℂ × ℂ)) (G := ℝ) (W := Bundle.Trivial (ℂ × ℂ) ℝ)
        (fun z ↦ warpedHermitianBilin z (X z))).mpr fun Y hY z₀ ↦ ?_
      rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply]
      have pr (f : (ℂ × ℂ) →L[ℝ] ℝ) {Z : Π z : ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ) z}
          (hZ : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ × ℂ).prod 𝓘(ℝ, ℂ × ℂ)) ∞ (T% Z)) :=
        f.contDiff.contMDiff.contMDiffAt.comp z₀
          (((contMDiffAt_section_iff (IB := 𝓘(ℝ, ℂ × ℂ)) z₀).mp (hZ z₀)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ by simp; rfl))
      let r1 := Complex.reCLM.comp (.fst ℝ ℂ ℂ); let i1 := Complex.imCLM.comp (.fst ℝ ℂ ℂ)
      let r2 := Complex.reCLM.comp (.snd ℝ ℂ ℂ); let i2 := Complex.imCLM.comp (.snd ℝ ℂ ℂ)
      exact ((warpFactor.contMDiff z₀).mul
        (((pr r1 hX).mul (pr r1 hY)).add ((pr i1 hX).mul (pr i1 hY)))).add
        (((pr r2 hX).mul (pr r2 hY)).add ((pr i2 hX).mul (pr i2 hY)))⟩
  symm z := ⟨fun u v ↦ by
    let u' : ℂ × ℂ := u; let v' : ℂ × ℂ := v
    change (1 + z.2.re ^ 2) * (u'.1.re * v'.1.re + u'.1.im * v'.1.im) +
      (u'.2.re * v'.2.re + u'.2.im * v'.2.im) =
      (1 + z.2.re ^ 2) * (v'.1.re * u'.1.re + v'.1.im * u'.1.im) +
      (v'.2.re * u'.2.re + v'.2.im * u'.2.im); ring⟩
  nondegenerate z :=
    ⟨fun u hu ↦ by_contra fun hne ↦ (warpedHermitian_pos z u hne).ne' (hu u),
     fun v hv ↦ by_contra fun hne ↦ (warpedHermitian_pos z v hne).ne' (hv v)⟩

/-- Pointwise evaluation formula for `warpedHermitianMetric`. -/
@[simp] theorem warpedHermitianMetric_apply (z u v : ℂ × ℂ) :
    warpedHermitianMetric z u v =
      (1 + z.2.re ^ 2) * (u.1.re * v.1.re + u.1.im * v.1.im) +
        (u.2.re * v.2.re + u.2.im * v.2.im) := by rfl

/-- `warpedHermitianMetric` is a globally smooth Hermitian Riemannian metric on `ℂ × ℂ`. -/
theorem isHermitianRiemannianMetric_warpedHermitianMetric :
    IsHermitianRiemannianMetric (ℂ × ℂ) warpedHermitianMetric := by
  refine ⟨fun z _ hu ↦ warpedHermitian_pos z _ hu, fun z u v ↦ ?_⟩
  change warpedHermitianMetric z _ _ = warpedHermitianMetric z
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u) (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v)
  rw [ofComplexManifold_prod, ofComplexManifold_prod]
  simp only [warpedHermitianMetric_apply, Complex.I_mul_re, Complex.I_mul_im]; ring

/-- Nonzero constant real `(1,1)`-Poisson bracket `∂_{x₁} f · ∂_{y₁} g - ∂_{y₁} f · ∂_{x₁} g`
supported on the first factor of `ℂ × ℂ`. -/
def firstFactorDarbouxBracket :
    C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; ℝ⟯ :=
  LinearMap.wedgeBiderivation
    (lineDerivation ℝ ((Complex.I : ℂ), (0 : ℂ))) (lineDerivation ℝ ((1 : ℂ), (0 : ℂ)))

/-- Pointwise evaluation formula for `firstFactorDarbouxBracket`. -/
@[simp] theorem firstFactorDarbouxBracket_apply (f g : C^∞⟮𝓘(ℝ, ℂ × ℂ), ℂ × ℂ; ℝ⟯) (z : ℂ × ℂ) :
    firstFactorDarbouxBracket f g z =
      fderiv ℝ f z (1, 0) * fderiv ℝ g z (Complex.I, 0) -
        fderiv ℝ f z (Complex.I, 0) * fderiv ℝ g z (1, 0) := by
  change LinearMap.wedgeBiderivation
    (lineDerivation ℝ ((Complex.I : ℂ), (0 : ℂ))) (lineDerivation ℝ ((1 : ℂ), (0 : ℂ))) f g z = _
  rw [LinearMap.wedgeBiderivation_apply]; simp [lineDerivation_apply_apply]

/-- `firstFactorDarbouxBracket` is a Poisson bracket on `ℂ × ℂ`. -/
theorem isPoissonBracket_firstFactorDarbouxBracket : firstFactorDarbouxBracket.IsPoissonBracket :=
  LinearMap.isPoissonBracket_wedgeBiderivation _ _ (commute_lineDerivation _ _)

private lemma bProd_coord_apply (i : Fin 2 ⊕ Fin 2) (w : ℂ × ℂ) :
    (Complex.basisOneI.prod Complex.basisOneI).coord i w =
      match i with | Sum.inl 0 => w.1.re | Sum.inl 1 => w.1.im
                   | Sum.inr 0 => w.2.re | Sum.inr 1 => w.2.im := by
  rcases i with i | i <;> fin_cases i
  · exact congrFun (Complex.coe_basisOneI_repr w.1) 0
  · exact congrFun (Complex.coe_basisOneI_repr w.1) 1
  · exact congrFun (Complex.coe_basisOneI_repr w.2) 0
  · exact congrFun (Complex.coe_basisOneI_repr w.2) 1

/-- `firstFactorDarbouxBracket` is nonzero (`{x₁, y₁} = 1`). -/
theorem firstFactorDarbouxBracket_ne_zero : firstFactorDarbouxBracket ≠ 0 := fun h0 ↦ by
  let b := Complex.basisOneI.prod Complex.basisOneI
  have h1 : firstFactorDarbouxBracket (b.smoothCoord (Sum.inl 0))
      (b.smoothCoord (Sum.inl 1)) (0, 0) = 1 := by
    rw [firstFactorDarbouxBracket_apply, fderiv_smoothCoord, fderiv_smoothCoord]
    change b.coord (Sum.inl 0) (1, 0) * b.coord (Sum.inl 1) (Complex.I, 0) -
      b.coord (Sum.inl 0) (Complex.I, 0) * b.coord (Sum.inl 1) (1, 0) = 1
    rw [bProd_coord_apply, bProd_coord_apply, bProd_coord_apply, bProd_coord_apply]; norm_num
  rw [h0] at h1; simp at h1

/-- `(ℂ × ℂ, firstFactorDarbouxBracket, warpedHermitianMetric)` is complex Riemann-Poisson. -/
theorem isPseudoRiemannPoisson_warpedHermitianMetric :
    IsPseudoRiemannPoisson isPoissonBracket_firstFactorDarbouxBracket warpedHermitianMetric := by
  let b := Complex.basisOneI.prod Complex.basisOneI
  let shVec : Fin 2 ⊕ Fin 2 → ℂ × ℂ → ℂ × ℂ
    | Sum.inl 0, z => (⟨(1 + z.2.re ^ 2)⁻¹, 0⟩, 0)
    | Sum.inl 1, z => (⟨0, (1 + z.2.re ^ 2)⁻¹⟩, 0)
    | Sum.inr 0, _ => (0, 1) | Sum.inr 1, _ => (0, Complex.I)
  refine isPseudoRiemannPoisson_of_basis b isPoissonBracket_firstFactorDarbouxBracket
    warpedHermitianMetric shVec ?_ ?_ ?_
  · intro k z w
    have hr : (1 + z.2.re ^ 2) * (1 + z.2.re ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    change warpedHermitianMetric z (shVec k z) w = b.coord k w
    rw [warpedHermitianMetric_apply, bProd_coord_apply]
    rcases k with k | k <;> fin_cases k <;>
      simp [shVec, ← mul_assoc, hr]
  · intro _ j k h hh
    ext z; rw [firstFactorDarbouxBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
    have hkill (u : ℂ) : fderiv ℝ h z (u, 0) = 0 := by
      have hge (w : ℂ × ℂ) : h w = if j = k then
          (match j with | Sum.inl _ => (1 + w.2.re ^ 2)⁻¹ | Sum.inr _ => 1) else 0 := by
        rw [hh w, bProd_coord_apply]
        rcases j with j | j <;> rcases k with k | k <;> fin_cases j <;> fin_cases k <;>
          simp [shVec]
      by_cases hjk : j = k
      · subst hjk; rcases j with j | j
        · have hφ : DifferentiableAt ℝ (fun y : ℂ ↦ (1 + y.re ^ 2)⁻¹) z.2 := DifferentiableAt.inv
            ((differentiableAt_const (1 : ℝ)).add (Complex.reCLM.differentiableAt.pow 2))
            (by positivity)
          have hcomp : HasFDerivAt (fun w : ℂ × ℂ ↦ (1 + w.2.re ^ 2)⁻¹)
              ((fderiv ℝ (fun y : ℂ ↦ (1 + y.re ^ 2)⁻¹) z.2).comp (.snd ℝ ℂ ℂ)) z :=
            hφ.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
          rw [show (h : ℂ × ℂ → ℝ) = fun w ↦ (1 + w.2.re ^ 2)⁻¹ from
            funext fun w ↦ by simpa using hge w, hcomp.fderiv]; simp
        · rw [show (h : ℂ × ℂ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun w ↦ by simpa using hge w,
            fderiv_const_apply]; rfl
      · rw [show (h : ℂ × ℂ → ℝ) = fun _ ↦ (0 : ℝ) from funext fun w ↦ by simp [hge w, hjk],
          fderiv_const_apply]; rfl
    rw [hkill 1, hkill Complex.I]; ring
  · intro j k
    refine ⟨if j = Sum.inl 0 ∧ k = Sum.inl 1 then 1
      else if j = Sum.inl 1 ∧ k = Sum.inl 0 then -1 else 0, ContMDiffMap.ext fun _ ↦ ?_⟩
    rw [firstFactorDarbouxBracket_apply, fderiv_smoothCoord, fderiv_smoothCoord]
    change b.coord j (1, 0) * b.coord k (Complex.I, 0) -
      b.coord j (Complex.I, 0) * b.coord k (1, 0) = _
    rw [bProd_coord_apply, bProd_coord_apply, bProd_coord_apply, bProd_coord_apply]
    rcases j with j | j <;> rcases k with k | k <;> fin_cases j <;> fin_cases k <;> simp

private def sympBilin₁ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (Complex.reCLM.comp (.fst ℝ ℂ ℂ)).smulRight (Complex.imCLM.comp (.fst ℝ ℂ ℂ)) -
    (Complex.imCLM.comp (.fst ℝ ℂ ℂ)).smulRight (Complex.reCLM.comp (.fst ℝ ℂ ℂ))
private def sympBilin₂ : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  (Complex.reCLM.comp (.snd ℝ ℂ ℂ)).smulRight (Complex.imCLM.comp (.snd ℝ ℂ ℂ)) -
    (Complex.imCLM.comp (.snd ℝ ℂ ℂ)).smulRight (Complex.reCLM.comp (.snd ℝ ℂ ℂ))

/-- Fundamental 2-form `(1 + (Re z₂)²) dx₁ ∧ dy₁ + dx₂ ∧ dy₂` of `warpedHermitianMetric`. -/
def warpedHermitianForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.funSMulₗ warpFactor (SmoothTwoForm.const sympBilin₁) + SmoothTwoForm.const sympBilin₂

private lemma warpedHermitianForm_eval₂ (z : ℂ × ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    warpedHermitianForm.eval₂ z u v =
      (1 + z.2.re ^ 2) * sympBilin₁ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) +
        sympBilin₂ (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z v) := by
  rw [warpedHermitianForm, SmoothBundleForm.eval₂_add, SmoothBundleForm.eval₂_apply,
    SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, warpFactor_apply]
  rw [← SmoothBundleForm.eval₂_apply,
    SmoothTwoForm.const_apply sympBilin₁ (fun w ↦ by simp [sympBilin₁]; ring),
    SmoothTwoForm.const_apply sympBilin₂ (fun w ↦ by simp [sympBilin₂]; ring)]

/-- `warpedHermitianForm` satisfies `σ_z(u, v) = g_z(J_z u, v)` for `warpedHermitianMetric`. -/
theorem warpedHermitianForm_eval₂_eq_metric (z : ℂ × ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ × ℂ) z) :
    warpedHermitianForm.eval₂ z u v =
      warpedHermitianMetric z
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) z u) v := by
  let u' : ℂ × ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z u
  let v' : ℂ × ℂ := NormedSpace.fromTangentSpace (𝕜 := ℝ) z v
  rw [warpedHermitianForm_eval₂]
  change (1 + z.2.re ^ 2) * sympBilin₁ u' v' + sympBilin₂ u' v' =
    warpedHermitianMetric z (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) z u) v'
  rw [ofComplexManifold_prod, warpedHermitianMetric_apply]
  simp [sympBilin₁, sympBilin₂]; ring

/-- `warpedHermitianForm` is a globally smooth Hermitian fundamental 2-form on `ℂ × ℂ`. -/
theorem isHermitian_warpedHermitianForm : warpedHermitianForm.IsHermitian (ℂ × ℂ) :=
  isHermitian_of_fundamentalForm (ℂ × ℂ) isHermitianRiemannianMetric_warpedHermitianMetric
    warpedHermitianForm_eval₂_eq_metric

/-- Explicit exterior derivative: `dσ_{(0,1)}((1, 0), (i, 0), (0, 1)) = 2 ≠ 0`. -/
theorem mextDeriv_warpedHermitianForm_apply :
    mextDeriv warpedHermitianForm.1 ((0 : ℂ), (1 : ℂ))
      ![((1 : ℂ), (0 : ℂ)), (Complex.I, (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] = 2 := by
  set z₀ : ℂ × ℂ := (0, 1)
  set v : Fin 3 → ℂ × ℂ := ![((1 : ℂ), (0 : ℂ)), (Complex.I, (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]
  let L : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (.snd ℝ ℂ ℂ)
  let Φ : (ℂ × ℂ) → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := warpedHermitianForm.1
  have hd : DifferentiableAt ℝ Φ z₀ :=
    ((isSmoothForm_modelSpace_iff.mp warpedHermitianForm.isSmoothForm).differentiable (by simp)) z₀
  have hre₂ : HasFDerivAt (fun y : ℂ × ℂ ↦ y.2.re) L z₀ := L.hasFDerivAt
  have hf : HasFDerivAt (fun y : ℂ × ℂ ↦ 1 + y.2.re * y.2.re) (z₀.2.re • L + z₀.2.re • L) z₀ :=
    (hre₂.fun_mul hre₂).const_add (1 : ℝ)
  have hterm (w₁ w₂ h : ℂ × ℂ) : fderiv ℝ (fun y : ℂ × ℂ ↦ Φ y ![w₁, w₂]) z₀ h =
      (2 * h.2.re) * sympBilin₁ w₁ w₂ := by
    have hfun : (fun y : ℂ × ℂ ↦ Φ y ![w₁, w₂]) = fun y : ℂ × ℂ ↦
        (1 + y.2.re * y.2.re) * sympBilin₁ w₁ w₂ + sympBilin₂ w₁ w₂ := funext fun y ↦ by
      let u₁ : TangentSpace 𝓘(ℝ, ℂ × ℂ) y := w₁; let u₂ : TangentSpace 𝓘(ℝ, ℂ × ℂ) y := w₂
      refine (SmoothBundleForm.eval₂_apply warpedHermitianForm y u₁ u₂).symm.trans ?_
      rw [warpedHermitianForm_eval₂, sq]; rfl
    rw [hfun]
    have h1 : HasFDerivAt (fun y : ℂ × ℂ ↦ (1 + y.2.re * y.2.re) * sympBilin₁ w₁ w₂)
        ((sympBilin₁ w₁ w₂) • (z₀.2.re • L + z₀.2.re • L)) z₀ := by
      simpa only [mul_comm] using hf.const_mul (sympBilin₁ w₁ w₂)
    rw [(h1.add_const (sympBilin₂ w₁ w₂)).fderiv]; simp [L, z₀, smul_eq_mul]; ring
  have hrm0 : (0 : Fin 3).removeNth v = ![(Complex.I, (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] := by
    funext i; fin_cases i <;> rfl
  have hrm1 : (1 : Fin 3).removeNth v = ![((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] := by
    funext i; fin_cases i <;> rfl
  have hrm2 : (2 : Fin 3).removeNth v = ![((1 : ℂ), (0 : ℂ)), (Complex.I, (0 : ℂ))] := by
    funext i; fin_cases i <;> rfl
  refine (congrArg (fun A : (ℂ × ℂ) [⋀^Fin 3]→L[ℝ] ℝ ↦ A v)
    (mextDeriv_eq_extDeriv Φ z₀)).trans ((extDeriv_apply hd v).trans ?_)
  rw [Fin.sum_univ_three]
  simp [hrm0, hrm1, hrm2, v, hterm, sympBilin₁]

/-- `warpedHermitianForm` is not closed (`dσ ≠ 0`), hence not Kähler on `ℂ × ℂ`. -/
theorem not_isKahler_warpedHermitianForm : ¬ warpedHermitianForm.IsKahler (ℂ × ℂ) := fun hK ↦ by
  have hzero := (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).mp hK.isClosed (0, 1)
  have hne : mextDeriv warpedHermitianForm.1 ((0 : ℂ), (1 : ℂ))
      ![((1 : ℂ), (0 : ℂ)), (Complex.I, (0 : ℂ)), ((0 : ℂ), (1 : ℂ))] = 0 := by
    simpa using congrArg
      (fun A : TangentSpace 𝓘(ℝ, ℂ × ℂ) ((0 : ℂ), (1 : ℂ)) [⋀^Fin 3]→L[ℝ] ℝ ↦
        A ![((1 : ℂ), (0 : ℂ)), (Complex.I, (0 : ℂ)), ((0 : ℂ), (1 : ℂ))]) hzero
  rw [mextDeriv_warpedHermitianForm_apply] at hne; norm_num at hne

/-- **Disproof 2 of Theorem 4.2 (`main.tex:529-538`, `arXiv:2307.12739`)**:
Even when `g` is a globally smooth Hermitian Riemannian metric and `π` is a nonzero constant
`(1,1)`-Poisson tensor on `ℂ × ℂ`, `(ℂ × ℂ, π, g)` can be complex Riemann-Poisson without its
fundamental 2-form being closed (hence not classical Kähler-Poisson). -/
theorem theorem_4_2_hermitian_riemannPoisson_not_classicalKahler :
    ConnectedSpace (ℂ × ℂ) ∧ firstFactorDarbouxBracket ≠ 0 ∧
      IsHermitianRiemannianMetric (ℂ × ℂ) warpedHermitianMetric ∧
      IsPseudoRiemannPoisson isPoissonBracket_firstFactorDarbouxBracket warpedHermitianMetric ∧
      ¬ warpedHermitianForm.IsKahler (ℂ × ℂ) ∧
      ¬ IsClassicalKahlerPoisson (ℂ × ℂ)
          isPoissonBracket_firstFactorDarbouxBracket warpedHermitianMetric :=
  ⟨inferInstance, firstFactorDarbouxBracket_ne_zero,
    isHermitianRiemannianMetric_warpedHermitianMetric,
    isPseudoRiemannPoisson_warpedHermitianMetric, not_isKahler_warpedHermitianForm,
    fun hKP ↦ not_isKahler_warpedHermitianForm
      ((isClassicalKahlerPoisson_iff_of_fundamentalForm (ℂ × ℂ)
        isPoissonBracket_firstFactorDarbouxBracket warpedHermitianForm_eval₂_eq_metric).mp hKP).2.2⟩
end WarpedC2Counterexample
end Papers.arxiv_2307_12739
end
