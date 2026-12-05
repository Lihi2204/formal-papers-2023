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

public import Papers.arxiv_2308_10336.CosymplecticManifolds

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Localized

/-! # Cosymplectic Poisson Bracket, Casimir Functions, and Darboux Model

Formalizes the Poisson bracket `{·, ·}^{cs}`, symplectization Poisson morphism, Poisson bridge,
non-constant Casimir functions `φ(t)`, and Darboux coordinate formulas for `τ`, `Ω`, `♯^{cs}`,
`♯_{Λ^{cs}}`, and `{·, ·}^{cs}` from Section 2.2 of `arXiv:2308.10336`. -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CosymplecticGeometry
open scoped ContDiff Manifold Topology

section CosymplecticPoissonSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (S : CosymplecticStructure I M n)

/-- Cosymplectic Poisson bracket `{F, H}^{cs}(x) = Ω_x(♯^{cs}(dF_x), ♯^{cs}(dH_x))`. -/
def cosymplecticPoissonBracket [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun F :=
    { toFun := fun H ↦
        SmoothForm.evalVectorField (SmoothTwoForm.interiorₗ S.twoForm (S.grad hn F)) (S.grad hn H)
      map_add' := fun H₁ H₂ ↦ ContMDiffMap.ext fun x ↦ by
        simp only [SmoothForm.evalVectorField_apply, ContMDiffMap.coe_add, Pi.add_apply,
          S.grad_apply hn, gradAt_add S hn, map_add]
      map_smul' := fun c H ↦ ContMDiffMap.ext fun x ↦ by
        simp only [SmoothForm.evalVectorField_apply, ContMDiffMap.coe_smul, Pi.smul_apply,
          RingHom.id_apply, S.grad_apply hn, gradAt_smul S hn, map_smul, smul_eq_mul] }
  map_add' F₁ F₂ := LinearMap.ext fun H ↦ ContMDiffMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ContMDiffMap.coe_add,
      Pi.add_apply, SmoothForm.evalVectorField_apply, SmoothTwoForm.degreeOneEquiv_interiorₗ,
      S.grad_apply hn, gradAt_add S hn, map_add, add_apply,
      SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]
  map_smul' c F := LinearMap.ext fun H ↦ ContMDiffMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ContMDiffMap.coe_smul,
      Pi.smul_apply, RingHom.id_apply, SmoothForm.evalVectorField_apply,
      SmoothTwoForm.degreeOneEquiv_interiorₗ, S.grad_apply hn, gradAt_smul S hn, map_smul,
      smul_apply, smul_eq_mul, SmoothTwoForm.flat_apply,
      SmoothBundleForm.eval₂_apply]

@[simp, grind =] theorem cosymplecticPoissonBracket_apply [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cosymplecticPoissonBracket S hn F H x =
      SmoothBundleForm.eval₂ S.twoForm x (S.sharpAt x (mvfderiv I F x))
        (S.sharpAt x (mvfderiv I H x)) := by
  change SmoothForm.evalVectorField
    (SmoothTwoForm.interiorₗ S.twoForm (S.grad hn F)) (S.grad hn H) x = _
  rw [SmoothForm.evalVectorField_apply, SmoothTwoForm.degreeOneEquiv_interiorₗ,
    SmoothTwoForm.flat_apply, S.grad_apply hn, S.grad_apply hn, gradAt_eq_sharpAt S hn,
    gradAt_eq_sharpAt S hn]

theorem cosymplecticPoissonBracket_eq_cosympBivectorAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cosymplecticPoissonBracket S hn F H x =
      cosympBivectorAt S x (mvfderiv I F x) (mvfderiv I H x) := by
  rw [cosymplecticPoissonBracket_apply, cosympBivectorAt_def]

theorem cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cosymplecticPoissonBracket S hn F H x =
      mvfderiv I F x (S.hamiltonianVectorField hn H x) := by
  rw [cosymplecticPoissonBracket_eq_cosympBivectorAt,
    cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn,
    S.hamiltonianVectorField_apply hn, hamiltonianVectorFieldAt_eq_cosympSharpLambdaAt S hn]

theorem cosymplecticPoissonBracket_eq_vectorFieldDerivation [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) :
    cosymplecticPoissonBracket S hn F H =
      vectorFieldDerivation (S.hamiltonianVectorField hn H) F :=
  ContMDiffMap.ext fun x ↦
    (cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField S hn F H x).trans
      (ContMDiffSection.vectorFieldDerivation_apply_apply _ _ _).symm

theorem cosymplecticPoissonBracket_eq_eval₂_hamiltonianVectorField [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cosymplecticPoissonBracket S hn F H x =
      SmoothBundleForm.eval₂ S.twoForm x (S.hamiltonianVectorField hn F x)
        (S.hamiltonianVectorField hn H x) := by
  rw [cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField,
    SmoothBundleForm.eval₂_apply, S.hamiltonianVectorField_apply hn,
    S.hamiltonianVectorField_apply hn, S.twoForm_hamiltonianVectorFieldAt hn F x,
    S.oneForm_hamiltonianVectorFieldAt hn H x, mul_zero, sub_zero]

/-- `cosymplecticPoissonBracket` is a Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem isPoissonBracket_cosymplecticPoissonBracket [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) :
    (cosymplecticPoissonBracket S hn).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun F ↦ ContMDiffMap.ext fun x ↦ ?_, fun F G H ↦ ContMDiffMap.ext fun x ↦ ?_,
    fun F G H ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · rw [cosymplecticPoissonBracket_apply, SmoothBundleForm.eval₂_self, ContMDiffMap.coe_zero,
      Pi.zero_apply]
  · let sndM : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
    let hω := (cosymplecticSymplectization S).isPoissonBracket_symplecticPoissonBracket
      (isClosed_cosymplecticSymplectization S) (isNondegenerate_cosymplecticSymplectization S hn)
    have hcomp (A B : C^∞⟮I, M; ℝ⟯) :
        (cosymplecticSymplectization S).symplecticPoissonBracket
            (isNondegenerate_cosymplecticSymplectization S hn) (A.comp sndM) (B.comp sndM) =
          (cosymplecticPoissonBracket S hn A B).comp sndM :=
      ContMDiffMap.ext fun p ↦ by
        rw [SmoothTwoForm.symplecticPoissonBracket_apply,
          cosymplecticSymplectization_poissonBracket_comp_snd S hn, ContMDiffMap.comp_apply,
          cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField,
          S.hamiltonianVectorField_apply hn]; rfl
    have hjac := congrArg (· (0, x)) (hω.jacobi (F.comp sndM) (G.comp sndM) (H.comp sndM))
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply] at hjac ⊢
    rw [hcomp G H, hcomp H F, hcomp F G, hcomp F _, hcomp G _, hcomp H _] at hjac; exact hjac
  · simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      cosymplecticPoissonBracket_eq_cosympBivectorAt,
      cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn]
    have hmul : mvfderiv I (⇑G * ⇑H) x = G x • mvfderiv I H x + H x • mvfderiv I G x :=
      mvfderiv_mul (G.contMDiff.mdifferentiableAt (by simp))
        (H.contMDiff.mdifferentiableAt (by simp))
    rw [hmul, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- Symplectization projection `π = Prod.snd : ℝ × M → M` is a smooth Poisson morphism. -/
theorem isPoissonSmoothMap_snd_cosymplecticSymplectization [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) :
    LinearMap.IsPoissonSmoothMap (cosymplecticPoissonBracket S hn)
      ((cosymplecticSymplectization S).symplecticPoissonBracket
        (isNondegenerate_cosymplecticSymplectization S hn))
      (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯) := by
  rw [LinearMap.isPoissonSmoothMap_iff]; intro F H; ext p
  rw [SmoothTwoForm.symplecticPoissonBracket_apply,
    cosymplecticSymplectization_poissonBracket_comp_snd S hn, ContMDiffMap.comp_apply,
    cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField,
    S.hamiltonianVectorField_apply hn]; rfl

section PoissonBridge
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

theorem cosympBivectorAt_eq_poissonBivectorAt (hn : Module.finrank ℝ E = 2 * n + 1) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    (isPoissonBracket_cosymplecticPoissonBracket S hn).isAlternatingBiderivation.bivectorAt x α β =
      cosympBivectorAt S x α β := by
  obtain ⟨F, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  obtain ⟨H, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) β
  rw [LinearMap.IsAlternatingBiderivation.bivectorAt_mvfderiv,
    cosymplecticPoissonBracket_eq_cosympBivectorAt]

theorem biderivSharpAt_cosymplectic_eq_cosympSharpLambdaAt (hn : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    biderivSharpAt (isPoissonBracket_cosymplecticPoissonBracket S hn).isAlternatingBiderivation x
        α =
      cosympSharpLambdaAt S x α := by
  apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    biderivSharpAt_apply_pair, cosympBivectorAt_eq_poissonBivectorAt S hn,
    cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn]

theorem hamiltonianVectorField_cosymplecticPoissonBracket (hn : Module.finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    (isPoissonBracket_cosymplecticPoissonBracket S hn).hamiltonianVectorField H x =
      -S.hamiltonianVectorField hn H x := by
  apply tangentToPointDerivation_injective x; ext (F : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    LinearMap.IsPoissonBracket.mvfderiv_hamiltonianVectorField, map_neg]
  have hskew := congrArg (· x) ((isPoissonBracket_cosymplecticPoissonBracket S hn).skew H F)
  rw [ContMDiffMap.coe_neg, Pi.neg_apply] at hskew
  rw [hskew, cosymplecticPoissonBracket_eq_mvfderiv_hamiltonianVectorField]

end PoissonBridge

/-- Any function whose differential is everywhere proportional to `τ` lies in the Poisson center. -/
theorem mem_poissonCenter_of_forall_mvfderiv_eq_smul_oneForm [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) {F : C^∞⟮I, M; ℝ⟯}
    (hF : ∀ x : M, ∃ c : ℝ, mvfderiv I F x = c • SmoothForm.degreeOneEquiv S.oneForm x) :
    F ∈ (isPoissonBracket_cosymplecticPoissonBracket S hn).poissonCenter := by
  rw [(isPoissonBracket_cosymplecticPoissonBracket S hn).mem_poissonCenter_iff]
  intro G; apply ContMDiffMap.ext; intro x
  obtain ⟨c, hc⟩ := hF x
  rw [cosymplecticPoissonBracket_eq_cosympBivectorAt,
    cosympBivectorAt_eq_apply_cosympSharpLambdaAt S hn, hc, smul_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, oneForm_cosympSharpLambdaAt S hn x, smul_zero,
    ContMDiffMap.coe_zero, Pi.zero_apply]

theorem cosymplectization_time_mem_poissonCenter [FiniteDimensional ℝ E]
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (hn : Module.finrank ℝ E = 2 * n)
    (φ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    have hdim : Module.finrank ℝ (ℝ × E) = 2 * n + 1 := by
      simp only [Module.finrank_prod, Module.finrank_self, hn]; ring
    φ.comp (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; 𝓘(ℝ, ℝ), ℝ⟯) ∈
      (isPoissonBracket_cosymplecticPoissonBracket (cosymplectization σ hσ hn)
        hdim).poissonCenter := by
  intro hdim
  refine mem_poissonCenter_of_forall_mvfderiv_eq_smul_oneForm _ hdim fun p ↦ ⟨fderiv ℝ φ p.1 1, ?_⟩
  ext v
  let fstMap : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.fst
  have hc := mvfderiv_comp p (φ.contMDiff.mdifferentiableAt (by simp))
    (fstMap.contMDiff.mdifferentiableAt (by simp))
  change mvfderiv (𝓘(ℝ, ℝ).prod I) (⇑φ ∘ ⇑fstMap) p v = _
  rw [hc, ContinuousLinearMap.comp_apply]
  have hfst : (⇑fstMap : ℝ × M → ℝ) = Prod.fst := rfl
  rw [hfst, mfderiv_fst, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, smul_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    smul_eq_mul]
  let x1 : ℝ := NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
    ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace I p.2)) v)
  have hts : NormedSpace.fromTangentSpace (𝕜 := ℝ) (fstMap p)
      ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace I p.2)) v) =
      x1 • (1 : ℝ) := by
    change x1 = x1 * 1; rw [mul_one]
  change fderiv ℝ φ p.1 (NormedSpace.fromTangentSpace (𝕜 := ℝ) (fstMap p)
    ((ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace I p.2)) v)) = _
  rw [hts, map_smul, smul_eq_mul, mul_comm, cosymplectization_oneForm]
  refine congrArg (fderiv ℝ φ p.1 1 * ·) ?_
  rw [SmoothForm.mpullback_fst_apply, SmoothForm.realLineCoordForm_apply,
    Manifold.tangentSpaceProdEquiv_apply]
  simp only [x1, NormedSpace.fromTangentSpace_apply]; rfl

omit [IsManifold I ∞ M] in
theorem cosymplectization_fst_notMem_range_algebraMap [Nonempty M] :
    (ContMDiffMap.fst : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) ∉
      Set.range (algebraMap ℝ C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; ℝ⟯) := by
  rintro ⟨r, hr⟩; obtain ⟨x₀⟩ := ‹Nonempty M›
  have h0 := congrArg (· (0, x₀)) hr; have h1 := congrArg (· (1, x₀)) hr
  change r = 0 at h0; change r = 1 at h1; linarith

end CosymplecticPoissonSection

/-! ### Darboux Formulas for Musical Maps and Poisson Bracket -/

section DarbouxMusical

private lemma tangentSpace_darboux_decomp {n : ℕ} (x : DarbouxSpace n)
    (w : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    w = (∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i •
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0))) +
      (∑ i : Fin n, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i •
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0))) +
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.2 •
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 0, 1)) := by
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  rw [map_add, map_add, map_sum, map_sum, map_smul]
  simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]

@[simp] theorem stdCosymplectic_oneForm_apply (n : ℕ) (x : DarbouxSpace n)
    (w : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    (stdCosymplectic n).oneForm.1 x ![w] =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.2 := by
  let zFun : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ :=
    ⟨fun y ↦ y.2.2, ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).contMDiff⟩
  have hdz : mvfderiv 𝓘(ℝ, DarbouxSpace n) zFun x =
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap := by
    ext u; rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (⇑((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))) x _ = _
    rw [ContinuousLinearMap.fderiv]
  have hEv : (stdCosymplectic n).evolutionVectorFieldAt zFun x = (stdCosymplectic n).reebAt x := by
    rw [stdCosymplectic_evolutionVectorFieldAt, stdCosymplectic_reebAt]
    have hq (i : Fin n) :
        mvfderiv 𝓘(ℝ, DarbouxSpace n) zFun x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) = 0 := by
      rw [hdz, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]; rfl
    have hp (i : Fin n) :
        mvfderiv 𝓘(ℝ, DarbouxSpace n) zFun x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0)) = 0 := by
      rw [hdz, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]; rfl
    have hq' (i : Fin n) :
        mvfderiv 𝓘(ℝ, DarbouxSpace n) zFun x
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) = 0 := hq i
    have hp' (i : Fin n) :
        mvfderiv 𝓘(ℝ, DarbouxSpace n) zFun x
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) = 0 := hp i
    simp only [hq', hp', neg_zero]; rfl
  have h2 := (stdCosymplectic n).twoForm_evolutionVectorFieldAt (finrank_darbouxSpace n) zFun x w
  rw [hEv, (stdCosymplectic n).twoForm_reebAt_left (finrank_darbouxSpace n) x w,
    stdCosymplectic_reebAt, hdz] at h2
  have hw2 : (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap) w =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.2 := rfl
  have hr2 : (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap)
          ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) = 1 := rfl
  rw [hw2, hr2, one_mul] at h2
  linarith

@[simp] theorem stdCosymplectic_twoForm_apply (n : ℕ) (x : DarbouxSpace n)
    (v w : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :
    (stdCosymplectic n).twoForm.1 x ![v, w] =
      ∑ i : Fin n,
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).1 i *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).2.1 i -
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w).1 i *
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.1 i) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let L : DarbouxSpace n →L[ℝ] ℝ :=
    ∑ i : Fin n, ((e v).1 i • ((ContinuousLinearMap.proj (R := ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))) -
      (e v).2.1 i • ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))))
  let H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ := ⟨L, L.contMDiff⟩
  have hdH : ∀ u : TangentSpace 𝓘(ℝ, DarbouxSpace n) x,
      mvfderiv 𝓘(ℝ, DarbouxSpace n) H x u = L (e u) := fun u ↦ by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ (⇑L) x (e u) = L (e u); rw [L.fderiv]
  have hLval (z : DarbouxSpace n) :
      L z = ∑ i : Fin n, ((e v).1 i * z.2.1 i - (e v).2.1 i * z.1 i) := by
    simp only [L, FunLike.coe_sum, FunLike.coe_sub, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
      Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hEv : (stdCosymplectic n).evolutionVectorFieldAt H x =
      e.symm ((e v).1, (e v).2.1, 1) := by
    rw [stdCosymplectic_evolutionVectorFieldAt]
    apply e.injective; rw [e.apply_symm_apply]
    change (fun i ↦ mvfderiv _ H x (e.symm (0, Pi.single i 1, 0)),
      fun i ↦ -mvfderiv _ H x (e.symm (Pi.single i 1, 0, 0)), (1 : ℝ)) = _
    simp only [hdH, e.apply_symm_apply, hLval]
    ext i <;> simp [Pi.single_apply, mul_ite]
  have hdiff : v - (stdCosymplectic n).evolutionVectorFieldAt H x =
      ((e v).2.2 - 1) • (stdCosymplectic n).reebAt x := by
    have hreeb : e ((stdCosymplectic n).reebAt x) = (0, 0, 1) := by
      rw [stdCosymplectic_reebAt]; rfl
    rw [hEv]; apply e.injective
    rw [map_sub, map_smul, e.apply_symm_apply, hreeb]
    ext i <;> simp
  have hsplit : (![v, w] : Fin 2 → TangentSpace 𝓘(ℝ, DarbouxSpace n) x) =
      Function.update ![(stdCosymplectic n).evolutionVectorFieldAt H x, w] 0
        (((e v).2.2 - 1) • (stdCosymplectic n).reebAt x +
          (stdCosymplectic n).evolutionVectorFieldAt H x) := by
    ext i; fin_cases i
    · exact eq_add_of_sub_eq hdiff
    · rfl
  have h2 := (stdCosymplectic n).twoForm_evolutionVectorFieldAt (finrank_darbouxSpace n) H x w
  have hR : mvfderiv 𝓘(ℝ, DarbouxSpace n) H x ((stdCosymplectic n).reebAt x) = 0 := by
    have hreeb : e ((stdCosymplectic n).reebAt x) = (0, 0, 1) := by
      rw [stdCosymplectic_reebAt]; rfl
    rw [hdH, hreeb, hLval]; simp
  rw [hR, zero_mul, sub_zero, hdH] at h2
  have hadd := ((stdCosymplectic n).twoForm.1 x).map_update_add
    ![(stdCosymplectic n).evolutionVectorFieldAt H x, w] 0
    (((e v).2.2 - 1) • (stdCosymplectic n).reebAt x)
    ((stdCosymplectic n).evolutionVectorFieldAt H x)
  have hsm := ((stdCosymplectic n).twoForm.1 x).map_update_smul
    ![(stdCosymplectic n).reebAt x, w] 0 ((e v).2.2 - 1) ((stdCosymplectic n).reebAt x)
  have hu1 : Function.update ![(stdCosymplectic n).evolutionVectorFieldAt H x, w] 0
      (((e v).2.2 - 1) • (stdCosymplectic n).reebAt x) =
      Function.update ![(stdCosymplectic n).reebAt x, w] 0
        (((e v).2.2 - 1) • (stdCosymplectic n).reebAt x) := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![(stdCosymplectic n).reebAt x, w] 0 ((stdCosymplectic n).reebAt x) =
      ![(stdCosymplectic n).reebAt x, w] := by ext i; fin_cases i <;> rfl
  have hu3 : Function.update ![(stdCosymplectic n).evolutionVectorFieldAt H x, w] 0
      ((stdCosymplectic n).evolutionVectorFieldAt H x) =
      ![(stdCosymplectic n).evolutionVectorFieldAt H x, w] := by ext i; fin_cases i <;> rfl
  rw [hsplit, hadd, hu1, hsm, hu2, hu3, smul_eq_mul,
    (stdCosymplectic n).twoForm_reebAt_left (finrank_darbouxSpace n) x w, mul_zero, zero_add, h2,
    hLval]
  dsimp only [e]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Darboux coordinate formula for `♯^{cs}` (`\eqref{musical-local-cs}`). -/
theorem stdCosymplectic_sharpAt_apply (n : ℕ) (x : DarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, DarbouxSpace n) x →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x ((stdCosymplectic n).sharpAt x α) =
      (fun i : Fin n ↦ α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i : Fin n ↦ -α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       α ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x)) := by
  have hn := finrank_darbouxSpace n
  let rhs : TangentSpace 𝓘(ℝ, DarbouxSpace n) x :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (fun i ↦ α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i ↦ -α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       α ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x))
  have hrhs : NormedSpace.fromTangentSpace (𝕜 := ℝ) x rhs =
      (fun i ↦ α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i ↦ -α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       α ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x)) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply _
  suffices h : (stdCosymplectic n).sharpAt x α = rhs by rw [h, hrhs]
  apply (stdCosymplectic n).injective_flatAt hn x; ext w
  rw [(stdCosymplectic n).flatAt_sharpAt hn x α, (stdCosymplectic n).flatAt_apply,
    stdCosymplectic_twoForm_apply, stdCosymplectic_oneForm_apply, stdCosymplectic_oneForm_apply,
    hrhs]
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  conv_lhs => rw [tangentSpace_darboux_decomp x w]
  rw [map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
  simp only [map_smul, smul_eq_mul, mul_neg, sub_neg_eq_add]
  have h1 (i : Fin n) :
      α (e.symm (Pi.single i 1, 0, 0)) =
        α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := rfl
  have h2 (i : Fin n) :
      α (e.symm (0, Pi.single i 1, 0)) =
        α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := rfl
  have h3 :
      α (e.symm (0, 0, 1)) =
        α ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := rfl
  rw [Finset.sum_add_distrib]
  have s1 : (∑ i : Fin n, (e w).1 i * α (e.symm (Pi.single i 1, 0, 0))) =
      ∑ i : Fin n, (e w).1 i * α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]
  have s2 : (∑ i : Fin n, (e w).2.1 i * α (e.symm (0, Pi.single i 1, 0))) =
      ∑ i : Fin n, α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) * (e w).2.1 i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [h2 i, mul_comm]
  rw [s1, s2, h3]; ring

/-- Darboux coordinate formula for `♯_{Λ^{cs}}` (`\eqref{musical-local-cs}`). -/
theorem stdCosymplectic_cosympSharpLambdaAt_apply (n : ℕ) (x : DarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, DarbouxSpace n) x →L[ℝ] ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x (cosympSharpLambdaAt (stdCosymplectic n) x α) =
      (fun i : Fin n ↦ α ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       fun i : Fin n ↦ -α ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x),
       0) := by
  have h0 : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      ((0, 0, 1) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) = (0, 0, 1) := rfl
  rw [cosympSharpLambdaAt_apply, map_sub, map_smul, stdCosymplectic_reebAt,
    stdCosymplectic_sharpAt_apply, h0]
  ext i <;> simp

/-- Darboux coordinate formula for `{F, H}^{cs}` (`\eqref{Local-biV-Poisson-cs}`). -/
theorem stdCosymplectic_poissonBracket_apply (n : ℕ)
    (F H : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯) (x : DarbouxSpace n) :
    cosymplecticPoissonBracket (stdCosymplectic n) (finrank_darbouxSpace n) F H x =
      ∑ i : Fin n,
        (mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
            ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) *
            mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
            ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) -
          mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
            ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) *
            mvfderiv 𝓘(ℝ, DarbouxSpace n) H x
            ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x)) := by
  rw [cosymplecticPoissonBracket_eq_cosympBivectorAt,
    cosympBivectorAt_eq_apply_cosympSharpLambdaAt _ (finrank_darbouxSpace n)]
  conv_lhs => rw [tangentSpace_darboux_decomp x
    (cosympSharpLambdaAt (stdCosymplectic n) x (mvfderiv 𝓘(ℝ, DarbouxSpace n) H x))]
  rw [stdCosymplectic_cosympSharpLambdaAt_apply, map_add, map_add, map_sum, map_sum, map_smul,
    zero_smul, add_zero]
  simp only [map_smul, smul_eq_mul]
  have h1 (i : Fin n) :
      mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (Pi.single i 1, 0, 0)) =
        mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
          ((Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := rfl
  have h2 (i : Fin n) :
      mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, Pi.single i 1, 0)) =
        mvfderiv 𝓘(ℝ, DarbouxSpace n) F x
          ((0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, DarbouxSpace n) x) := rfl
  simp_rw [h1, h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change mvfderiv _ H x _ * mvfderiv _ F x _ + -mvfderiv _ H x _ * mvfderiv _ F x _ = _
  ring

theorem stdCosymplectic_time_mem_poissonCenter (n : ℕ) (φ : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    let zCoord : C^∞⟮𝓘(ℝ, DarbouxSpace n), DarbouxSpace n; ℝ⟯ :=
      ⟨fun x ↦ x.2.2, ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ))).contMDiff⟩
    φ.comp zCoord ∈
      (isPoissonBracket_cosymplecticPoissonBracket (stdCosymplectic n)
        (finrank_darbouxSpace n)).poissonCenter := by
  intro zCoord
  refine mem_poissonCenter_of_forall_mvfderiv_eq_smul_oneForm (stdCosymplectic n)
    (finrank_darbouxSpace n) fun x ↦ ⟨fderiv ℝ φ x.2.2 1, ?_⟩
  ext v
  have hc := mvfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp))
    (zCoord.contMDiff.mdifferentiableAt (by simp))
  change mvfderiv 𝓘(ℝ, DarbouxSpace n) (⇑φ ∘ ⇑zCoord) x v = _
  rw [hc, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, smul_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, stdCosymplectic_oneForm_apply, smul_eq_mul]
  have hz : mvfderiv 𝓘(ℝ, DarbouxSpace n) zCoord x v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.2 := by
    have hlin : (⇑zCoord : DarbouxSpace n → ℝ) =
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) := rfl
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hlin,
      ContinuousLinearMap.fderiv]; rfl
  have hts : NormedSpace.fromTangentSpace (𝕜 := ℝ) (zCoord x)
      (mvfderiv 𝓘(ℝ, DarbouxSpace n) zCoord x v) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.2 • (1 : ℝ) := by
    rw [hz]; change (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.2 =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2.2 * 1
    rw [mul_one]
  change fderiv ℝ φ x.2.2 (NormedSpace.fromTangentSpace (𝕜 := ℝ) (zCoord x)
    (mvfderiv 𝓘(ℝ, DarbouxSpace n) zCoord x v)) = _
  rw [hts, map_smul, smul_eq_mul, mul_comm]

end DarbouxMusical

end Papers.arxiv_2308_10336
end
