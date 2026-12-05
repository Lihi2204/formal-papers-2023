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

public import PaperLib.Geometry.Contact.Cosymplectic
public import PaperLib.Geometry.Manifold.CartanDivergence
public import Papers.arxiv_2308_10336.SymplecticAndJacobiFoundations

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-! # Cosymplectic Volume, Cosymplectization, Symplectization, and Musical Maps

Formalizes the geometry of cosymplectic manifolds from Section 2.2 of `arXiv:2308.10336`:
the signed cosymplectic volume form `cosymplecticSignedVolume`, bundled Reeb identities,
cosymplectization of symplectic manifolds, symplectization `ω = π^* Ω + π^* τ ∧ ds`, and the
smooth musical sharp maps `cosympSharp` (`♯^{cs}`) and `cosympSharpLambda` (`♯_{Λ^{cs}}`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CosymplecticGeometry
open scoped ContDiff Manifold Topology

section CosymplecticManifolds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma oneForm_interior_apply_zero (α : SmoothForm I M ℝ 1)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : Fin 0 → TangentSpace I x) :
    (α.interior X).1 x u = SmoothForm.evalVectorField α X x := by
  rw [SmoothForm.interior_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec]
  congr 2; ext i; fin_cases i

lemma twoForm_interior_eq_interiorₗ (σ : SmoothTwoForm I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    σ.interior X = SmoothTwoForm.interiorₗ σ X := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.interior_apply, SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply]

lemma ofFunction_zero : SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 :=
  Subtype.ext <| funext fun _ ↦ by ext _; simp [SmoothForm.coe_ofFunction]

lemma ofFunction_add (f g : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (f + g) = SmoothForm.ofFunction f + SmoothForm.ofFunction g :=
  Subtype.ext <| funext fun _ ↦ by ext _; simp [SmoothForm.coe_ofFunction]

lemma ofFunction_neg (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (-f) = -SmoothForm.ofFunction f :=
  Subtype.ext <| funext fun _ ↦ by ext _; simp [SmoothForm.coe_ofFunction]

lemma ofFunction_smul (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.ofFunction (c • f) = c • SmoothForm.ofFunction f :=
  Subtype.ext <| funext fun _ ↦ by ext _; simp [SmoothForm.coe_ofFunction]

lemma mextDerivₗ_ofFunction_one :
    mextDerivₗ I 0 (SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = 0 := by
  rw [← SmoothForm.extDerivDerivation_apply]; exact SmoothForm.extDerivDerivation.map_one_eq_zero

lemma wedge_castDegree_left {a b l : ℕ} (h : a = b) (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ l) :
    (SmoothForm.castDegree h φ).wedge ψ =
      SmoothForm.castDegree (congrArg (· + l) h) (φ.wedge ψ) := by
  subst h; rfl

lemma wedge_oneForm_self (τ : SmoothForm I M ℝ 1) : τ.wedge τ = 0 := by
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, SmoothForm.wedge_apply_one_one]; simp [mul_comm]

lemma wedge_oneForm_wedge_self (α τ : SmoothForm I M ℝ 1) : τ.wedge (α.wedge τ) = 0 := by
  have hcomm : τ.wedge α = -(α.wedge τ) := by
    apply Subtype.ext; funext y; ext w
    rw [SmoothForm.wedge_comm]; simp
  have h0 : (α.wedge τ).wedge τ = 0 := by
    apply Subtype.ext; funext y; ext w
    have ha := SmoothForm.wedge_assoc_apply α τ τ y w
    rw [wedge_oneForm_self, map_zero] at ha
    exact ha.trans rfl
  have h1 : (τ.wedge α).wedge τ = 0 := by
    rw [hcomm, map_neg, LinearMap.neg_apply, h0, neg_zero]
  apply Subtype.ext; funext x; ext v
  have ha := SmoothForm.wedge_assoc_apply τ α τ x (v ∘ Fin.cast (Nat.add_assoc 1 1 1).symm)
  have hv : (v ∘ Fin.cast (Nat.add_assoc 1 1 1).symm) ∘ Fin.cast (Nat.add_assoc 1 1 1) = v := by
    ext i; rfl
  rw [h1, hv] at ha
  exact ha.symm.trans rfl

lemma mextDerivₗ_smul_oneForm (f : C^∞⟮I, M; ℝ⟯) {α : SmoothForm I M ℝ 1} (hα : α.IsClosed) :
    mextDerivₗ I 1 (f • α) = (mextDerivₗ I 0 (SmoothForm.ofFunction f)).wedge α := by
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hs : ((f • α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) = fun y ↦ f y • α.1 y :=
    SmoothForm.coe_smul_contMDiffMap f α
  rw [hv, mextDerivₗ_apply, hs, mextDeriv_fun_smul_apply (f.contMDiff.mdifferentiableAt (by simp))
    (α.mdifferentiableAt x), (SmoothForm.isClosed_def α).mp hα, SmoothForm.wedge_apply_one_one,
    mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction]
  simp

lemma interior_wedge_oneForm (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α β : SmoothForm I M ℝ 1) :
    (α.wedge β).interior Y =
      SmoothForm.evalVectorField α Y • β - SmoothForm.evalVectorField β Y • α := by
  apply Subtype.ext; funext x; ext v
  have hv : Matrix.vecCons (Y x) v = ![Y x, v 0] := by ext i; fin_cases i <;> rfl
  have hv' : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [SmoothForm.interior_apply, hv, SmoothForm.wedge_apply_one_one, hv']
  simp [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec, mul_comm]

/-! ### Signed Cosymplectic Volume Form and Reeb Identities -/

section SignedVolumeAndReeb

variable {n : ℕ} (S : CosymplecticStructure I M n)

/-- Signed cosymplectic volume form `μ̄ = τ ∧ μ = ((-1)^(n(n-1)/2) / n!) τ ∧ Ωⁿ`. -/
def cosymplecticSignedVolume : SmoothForm I M ℝ (1 + 2 * n) :=
  S.oneForm.wedge (symplecticSignedVolume S.twoForm n)

theorem cosymplecticSignedVolume_def :
    cosymplecticSignedVolume S = S.oneForm.wedge (symplecticSignedVolume S.twoForm n) := by rfl

/-- Explicit wedge-power normalization `((-1)^(n(n-1)/2) / n!) • τ ∧ Ωⁿ`. -/
theorem cosymplecticSignedVolume_eq_smul_wedge_wedgePow :
    cosymplecticSignedVolume S =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) •
        S.oneForm.wedge (SmoothForm.wedgePow S.twoForm n) := by
  apply Subtype.ext; funext x; ext v
  simp only [cosymplecticSignedVolume_def, SmoothForm.coe_wedge, SmoothForm.smul_toRoughForm,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, RoughForm.wedge_def,
    RoughForm.wedgeWith_apply', symplecticSignedVolume_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right, SmoothForm.wedgePow_apply]

/-- Degree-reindexed top-degree cosymplectic volume form of degree `2 * n + 1`. -/
def cosymplecticVolumeTopForm : SmoothForm I M ℝ (2 * n + 1) :=
  SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) (cosymplecticSignedVolume S)

theorem cosymplecticVolumeTopForm_def : cosymplecticVolumeTopForm S =
    SmoothForm.castDegree (Nat.add_comm 1 (2 * n)) (cosymplecticSignedVolume S) := by rfl

theorem cosymplecticSignedVolume_apply_ne_zero
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (cosymplecticSignedVolume S).1 x ≠ 0 := by
  let _ := hn
  rw [cosymplecticSignedVolume_eq_smul_wedge_wedgePow, SmoothForm.smul_toRoughForm, Pi.smul_apply]
  exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
    ((CosymplecticGeometry.wedgePow_wedge_ne_zero_iff_wedge_wedgePow_ne_zero
      S.twoForm S.oneForm n x).mp
      ((isAlmostCosymplectic_def S.twoForm S.oneForm n).mp S.nondegenerate x))

theorem cosymplecticVolumeTopForm_apply_ne_zero
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    (cosymplecticVolumeTopForm S).1 x ≠ 0 := by
  intro h0; apply cosymplecticSignedVolume_apply_ne_zero S hn x; ext v
  have hv := congrArg (fun φ ↦ φ (v ∘ Fin.cast (Nat.add_comm (2 * n) 1))) h0
  rw [cosymplecticVolumeTopForm_def, SmoothForm.castDegree_apply_eval] at hv
  simpa [Function.comp_def] using hv

section ReebBundled

variable [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)

@[simp] theorem evalVectorField_oneForm_reeb :
    SmoothForm.evalVectorField S.oneForm (S.reeb hn) = 1 :=
  ContMDiffMap.ext fun x ↦ by
    rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      S.reeb_apply hn, S.oneForm_reebAt hn x, ContMDiffMap.coe_one, Pi.one_apply]

@[simp] theorem oneForm_interior_reeb :
    S.oneForm.interior (S.reeb hn) = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) := by
  apply Subtype.ext; funext x; ext u
  rw [oneForm_interior_apply_zero, evalVectorField_oneForm_reeb, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, ContMDiffMap.coe_one, Pi.one_apply]

@[simp] theorem twoForm_interiorₗ_reeb : SmoothTwoForm.interiorₗ S.twoForm (S.reeb hn) = 0 :=
  Subtype.ext <| funext fun x ↦ by
    ext v; rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, S.reeb_apply hn]
    have hv : Matrix.vecCons (S.reebAt x) v = ![S.reebAt x, v 0] := by
      ext i; fin_cases i <;> rfl
    rw [hv, S.twoForm_reebAt_left hn x (v 0)]; rfl

theorem eq_reeb_iff (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    X = S.reeb hn ↔ SmoothTwoForm.interiorₗ S.twoForm X = 0 ∧
      SmoothForm.evalVectorField S.oneForm X = 1 := by
  constructor
  · rintro rfl; exact ⟨twoForm_interiorₗ_reeb S hn, evalVectorField_oneForm_reeb S hn⟩
  · rintro ⟨hΩ, hτ⟩; ext x; rw [S.reeb_apply hn, S.eq_reebAt_iff hn]
    refine ⟨fun w ↦ ?_, ?_⟩
    · have hw := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x ![w]) hΩ
      simpa [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply] using hw
    · have hx := congrArg (· x) hτ
      simpa [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec] using hx

@[simp] theorem lieDeriv_reeb_oneForm : SmoothForm.lieDeriv (S.reeb hn) S.oneForm = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_oneForm,
    oneForm_interior_reeb]; exact mextDerivₗ_ofFunction_one

@[simp] theorem lieDeriv_reeb_twoForm : SmoothForm.lieDeriv (S.reeb hn) S.twoForm = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_twoForm,
    twoForm_interior_eq_interiorₗ, twoForm_interiorₗ_reeb, map_zero]

omit [FiniteDimensional ℝ E] in
private lemma lieDeriv_wedgePow_eq_zero_of_lieDeriv_twoForm {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : SmoothForm.lieDeriv X S.twoForm = 0) :
    SmoothForm.lieDeriv X (SmoothForm.wedgePow S.twoForm k) = 0 := by
  induction k with
  | zero =>
    rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    have hm : mextDerivₗ I 0 (SmoothForm.wedgePow S.twoForm 0) = 0 := by
      have h1 : SmoothForm.wedgePow S.twoForm 0 = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) :=
        Subtype.ext <| funext fun _ ↦ by
          ext _; simp [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
      rw [h1]; exact mextDerivₗ_ofFunction_one
    rw [hm, SmoothForm.interior_zero]
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, ih, hX, LinearMap.map_zero₂,
      map_zero, add_zero]

@[simp] theorem lieDeriv_reeb_cosymplecticSignedVolume :
    SmoothForm.lieDeriv (S.reeb hn) (cosymplecticSignedVolume S) = 0 := by
  rw [cosymplecticSignedVolume_eq_smul_wedge_wedgePow, map_smul, SmoothForm.lieDeriv_wedge,
    lieDeriv_reeb_oneForm, lieDeriv_wedgePow_eq_zero_of_lieDeriv_twoForm S _
      (lieDeriv_reeb_twoForm S hn),
    LinearMap.map_zero₂, map_zero, add_zero, smul_zero]

@[simp] theorem div_reeb_eq_zero :
    (cosymplecticVolumeTopForm S).div hn (cosymplecticVolumeTopForm_apply_ne_zero S hn)
      (S.reeb hn) = 0 := by
  refine SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ ?_
  rw [cosymplecticVolumeTopForm_def, SmoothForm.lieDeriv_castDegree,
    lieDeriv_reeb_cosymplecticSignedVolume, map_zero, zero_smul]

end ReebBundled
end SignedVolumeAndReeb

/-! ### Cosymplectization and Symplectization -/

private lemma mpullback_fst_realLineCoord_apply (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm).1 p ![v] =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).1 := by
  rw [SmoothForm.mpullback_fst_apply, SmoothForm.realLineCoordForm_apply]; rfl

private lemma mpullback_snd_oneForm_apply (α : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    (SmoothForm.mpullback Prod.snd contMDiff_snd α).1 p ![v] =
      α.1 p.2 ![(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).2] := by
  rw [SmoothForm.mpullback_snd_apply]
  congr 1; ext i; fin_cases i; rfl

private lemma mpullback_snd_twoForm_apply (σ : SmoothTwoForm I M) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    (SmoothForm.mpullback Prod.snd contMDiff_snd σ).1 p ![v, w] =
      σ.1 p.2 ![(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).2,
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p w).2] := by
  rw [SmoothForm.mpullback_snd_apply]
  congr 1; ext i; fin_cases i <;> rfl

section Cosymplectization

variable {n : ℕ} [FiniteDimensional ℝ E]

/-- Cosymplectization `(ℝ × M, pr₁^* dt, pr₂^* σ)` of a `2n`-dimensional symplectic manifold. -/
def cosymplectization (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (hn : Module.finrank ℝ E = 2 * n) :
    CosymplecticStructure (𝓘(ℝ, ℝ).prod I) (ℝ × M) n where
  twoForm := SmoothForm.mpullback Prod.snd contMDiff_snd σ
  oneForm := SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm
  closed_twoForm := hσ.isClosed.mpullback Prod.snd contMDiff_snd
  closed_oneForm := SmoothForm.isClosed_realLineCoordForm.mpullback Prod.fst contMDiff_fst
  nondegenerate := by
    have hdim : Module.finrank ℝ (ℝ × E) = 2 * n + 1 := by
      simp only [Module.finrank_prod, Module.finrank_self, hn]; ring
    rw [isAlmostCosymplectic_iff_ker hdim]; rintro ⟨t, x⟩
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) (t, x)
    let one₁ : TangentSpace 𝓘(ℝ, ℝ) (t, x).1 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t, x).1).symm 1
    refine ⟨⟨e.symm (one₁, (0 : TangentSpace I x)), ?_⟩, fun v hv hΩ ↦ ?_⟩
    · dsimp only [one₁]
      rw [mpullback_fst_realLineCoord_apply, e.apply_symm_apply,
        NormedSpace.fromTangentSpace_symm_apply]; exact one_ne_zero
    · rw [mpullback_fst_realLineCoord_apply] at hv
      have hv1 : (e v).1 = 0 :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t, x).1).injective (hv.trans (map_zero _).symm)
      have hv2 : (e v).2 = 0 := by
        refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hσ.isNondegenerate) x (e v).2
          fun w₂ ↦ ?_
        let w := e.symm (0, w₂)
        have hw : (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm).1
            (t, x) ![w] = 0 := by
          rw [mpullback_fst_realLineCoord_apply, e.apply_symm_apply]; simp
        have h0 := hΩ w hw
        rw [mpullback_snd_twoForm_apply, e.apply_symm_apply, ← SmoothBundleForm.eval₂_apply] at h0
        exact h0
      exact e.injective (by rw [map_zero]; exact Prod.ext hv1 hv2)

@[simp] theorem cosymplectization_twoForm (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (hn : Module.finrank ℝ E = 2 * n) :
    (cosymplectization σ hσ hn).twoForm = SmoothForm.mpullback Prod.snd contMDiff_snd σ := by
  rfl

@[simp] theorem cosymplectization_oneForm (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (hn : Module.finrank ℝ E = 2 * n) :
    (cosymplectization σ hσ hn).oneForm =
      SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm := by
  rfl

theorem cosymplectization_reebAt (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (hn : Module.finrank ℝ E = 2 * n) (p : ℝ × M) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
        (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p
          ((cosymplectization σ hσ hn).reebAt p)).1 = 1 ∧
      (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p
        ((cosymplectization σ hσ hn).reebAt p)).2 = 0 := by
  have hdim : Module.finrank ℝ (ℝ × E) = 2 * n + 1 := by
    simp only [Module.finrank_prod, Module.finrank_self, hn]; ring
  let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p
  let one₁ : TangentSpace 𝓘(ℝ, ℝ) p.1 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1
  have hreeb :
      (cosymplectization σ hσ hn).reebAt p = e.symm (one₁, (0 : TangentSpace I p.2)) := by
    refine Eq.symm <| ((cosymplectization σ hσ hn).eq_reebAt_iff hdim).mpr ⟨fun w ↦ ?_, ?_⟩
    · dsimp only [cosymplectization]
      rw [mpullback_snd_twoForm_apply, e.apply_symm_apply, ← SmoothBundleForm.eval₂_apply,
        ← SmoothForm.bilinFormAt_apply, map_zero]; rfl
    · dsimp only [cosymplectization]
      rw [mpullback_fst_realLineCoord_apply, e.apply_symm_apply]
      exact NormedSpace.fromTangentSpace_symm_apply p.1 1
  rw [hreeb, e.apply_symm_apply]
  exact ⟨NormedSpace.fromTangentSpace_symm_apply p.1 1, rfl⟩

end Cosymplectization

section Symplectization

variable {n : ℕ} (S : CosymplecticStructure I M n)

/-- Symplectization two-form `ω = π^* Ω + π^* τ ∧ ds` on `ℝ × M` (`π = Prod.snd`,
`s = Prod.fst`). -/
def cosymplecticSymplectization : SmoothTwoForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) :=
  SmoothForm.mpullback Prod.snd contMDiff_snd S.twoForm +
    (SmoothForm.mpullback Prod.snd contMDiff_snd S.oneForm).wedge
      (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm)

theorem cosymplecticSymplectization_def : cosymplecticSymplectization S =
    SmoothForm.mpullback Prod.snd contMDiff_snd S.twoForm +
      (SmoothForm.mpullback Prod.snd contMDiff_snd S.oneForm).wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm) := by rfl

@[grind =] theorem cosymplecticSymplectization_eval₂ (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod I) p) :
    SmoothBundleForm.eval₂ (cosymplecticSymplectization S) p v w =
      SmoothBundleForm.eval₂ S.twoForm p.2
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).2
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p w).2 +
        (S.oneForm.1 p.2 ![(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).2] *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
              (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p w).1 -
          S.oneForm.1 p.2 ![(Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p w).2] *
            NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1
              (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p v).1) := by
  rw [cosymplecticSymplectization_def, SmoothBundleForm.eval₂_apply, SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, mpullback_snd_twoForm_apply,
    ← SmoothBundleForm.eval₂_apply, SmoothForm.wedge_apply_one_one,
    mpullback_snd_oneForm_apply, mpullback_snd_oneForm_apply,
    mpullback_fst_realLineCoord_apply, mpullback_fst_realLineCoord_apply]

theorem isClosed_cosymplecticSymplectization : (cosymplecticSymplectization S).IsClosed := by
  refine (S.closed_twoForm.mpullback Prod.snd contMDiff_snd).add ?_
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  change mextDerivₗ (𝓘(ℝ, ℝ).prod I) (1 + 1) _ = 0
  rw [SmoothForm.mextDerivₗ_wedge,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
      (S.closed_oneForm.mpullback Prod.snd contMDiff_snd),
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp
      (SmoothForm.isClosed_realLineCoordForm.mpullback Prod.fst contMDiff_fst)]
  simp

theorem isNondegenerate_cosymplecticSymplectization [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) :
    (cosymplecticSymplectization S).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro p v hv
  let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p
  let one₁ : TangentSpace 𝓘(ℝ, ℝ) p.1 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm 1
  have hτv : S.oneForm.1 p.2 ![(e v).2] = 0 := by
    let w₀ := e.symm (one₁, (0 : TangentSpace I p.2))
    have h0 := hv w₀
    rw [cosymplecticSymplectization_eval₂, show Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
      (J := I) p w₀ = (one₁, 0) from e.apply_symm_apply _] at h0
    have hz : SmoothBundleForm.eval₂ S.twoForm p.2 (e v).2 0 = 0 := by
      rw [← SmoothForm.bilinFormAt_apply, map_zero]
    have hτ0 : S.oneForm.1 p.2 ![0] = 0 := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero]
    dsimp only [one₁] at h0
    rw [hz, zero_add, hτ0, zero_mul, sub_zero,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).apply_symm_apply 1, mul_one] at h0
    exact h0
  have hv1 : (e v).1 = 0 := by
    let w₁ := e.symm ((0 : TangentSpace 𝓘(ℝ, ℝ) p.1), S.reebAt p.2)
    have h0 := hv w₁
    have hτ0 : S.oneForm.1 p.2 ![S.reebAt p.2] = 1 := S.oneForm_reebAt hn p.2
    rw [cosymplecticSymplectization_eval₂, show Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
        (J := I) p w₁ = (0, S.reebAt p.2) from e.apply_symm_apply _,
      SmoothBundleForm.eval₂_apply, S.twoForm_reebAt_right hn p.2, zero_add, map_zero, mul_zero,
      hτ0, one_mul, zero_sub, neg_eq_zero] at h0
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).injective (h0.trans (map_zero _).symm)
  have hv2 : (e v).2 = 0 := by
    refine ((isAlmostCosymplectic_iff_ker hn S.twoForm S.oneForm).1 S.nondegenerate p.2).2
      (e v).2 hτv fun w hw ↦ ?_
    let w₂ := e.symm ((0 : TangentSpace 𝓘(ℝ, ℝ) p.1), w)
    have h0 := hv w₂
    rw [cosymplecticSymplectization_eval₂, show Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ))
        (J := I) p w₂ = (0, w) from e.apply_symm_apply _,
      SmoothBundleForm.eval₂_apply] at h0
    simp only [hw, map_zero, mul_zero, zero_mul, sub_self, add_zero] at h0
    exact h0
  exact e.injective (by rw [map_zero]; exact Prod.ext hv1 hv2)

theorem isSymplectic_cosymplecticSymplectization [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) :
    (cosymplecticSymplectization S).IsSymplectic :=
  ⟨isClosed_cosymplecticSymplectization S, isNondegenerate_cosymplecticSymplectization S hn⟩

theorem cosymplecticSymplectization_hamiltonianVectorField_comp_snd [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (p : ℝ × M) :
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p
    let rhs₁ : TangentSpace 𝓘(ℝ, ℝ) p.1 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).symm (-mvfderiv I H p.2 (S.reebAt p.2))
    e ((cosymplecticSymplectization S).hamiltonianVectorField
        (⇑(H.comp (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯))) p) =
      (rhs₁, S.hamiltonianVectorFieldAt H p.2) := by
  intro e rhs₁
  let σ : SmoothTwoForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) := cosymplecticSymplectization S
  have hnd := isNondegenerate_cosymplecticSymplectization S hn
  let sndM : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
  suffices h : σ.hamiltonianVectorField (⇑(H.comp sndM)) p =
      e.symm (rhs₁, S.hamiltonianVectorFieldAt H p.2) by
    rw [h, e.apply_symm_apply]
  apply (hnd.isInvertible_flat p).injective; ext w
  rw [σ.hamiltonianVectorField_def, (hnd.isInvertible_flat p).self_apply_inverse, σ.flat_apply,
    cosymplecticSymplectization_eval₂, e.apply_symm_apply]
  have hchain : mvfderiv (𝓘(ℝ, ℝ).prod I) (⇑(H.comp sndM)) p w =
      mvfderiv I H p.2 (e w).2 := by
    have hc := mvfderiv_comp p (H.contMDiff.mdifferentiableAt (by simp))
      (sndM.contMDiff.mdifferentiableAt (by simp))
    have hsnd : (⇑sndM : ℝ × M → M) = Prod.snd := rfl
    change mvfderiv (𝓘(ℝ, ℝ).prod I) (⇑H ∘ ⇑sndM) p w = _
    rw [hc, ContinuousLinearMap.comp_apply, hsnd, mfderiv_snd]
    dsimp only [e]; rw [Manifold.tangentSpaceProdEquiv_apply]; rfl
  have hrhs₁ : NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1 rhs₁ =
      -mvfderiv I H p.2 (S.reebAt p.2) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.1).apply_symm_apply _
  have htw : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) p w).2 = (e w).2 := rfl
  rw [hchain, SmoothBundleForm.eval₂_apply, S.twoForm_hamiltonianVectorFieldAt hn H p.2 (e w).2,
    S.oneForm_hamiltonianVectorFieldAt hn H p.2, zero_mul, zero_sub, htw]
  dsimp only; rw [hrhs₁]; ring

theorem cosymplecticSymplectization_poissonBracket_comp_snd [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (F H : C^∞⟮I, M; ℝ⟯) (p : ℝ × M) :
    let sndM : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯ := ContMDiffMap.snd
    (cosymplecticSymplectization S).poissonBracket (⇑(F.comp sndM)) (⇑(H.comp sndM)) p =
      mvfderiv I F p.2 (S.hamiltonianVectorFieldAt H p.2) := by
  intro sndM
  have hnd := isNondegenerate_cosymplecticSymplectization S hn
  rw [hnd.poissonBracket_eq_mvfderiv]
  have hc := mvfderiv_comp p (F.contMDiff.mdifferentiableAt (by simp))
    (sndM.contMDiff.mdifferentiableAt (by simp))
  have hsnd_eq : (⇑sndM : ℝ × M → M) = Prod.snd := rfl
  change mvfderiv (𝓘(ℝ, ℝ).prod I) (⇑F ∘ ⇑sndM) p _ = _
  rw [hc, ContinuousLinearMap.comp_apply, hsnd_eq, mfderiv_snd]
  have hsnd := congrArg Prod.snd
    (cosymplecticSymplectization_hamiltonianVectorField_comp_snd S hn H p)
  rw [Manifold.tangentSpaceProdEquiv_apply] at hsnd
  exact congrArg (mvfderiv I F p.2) hsnd

end Symplectization

/-! ### Cosymplectic Musical Mappings -/

section MusicalMaps

variable {n : ℕ} (S : CosymplecticStructure I M n)

/-- Pointwise evaluation `τ_x(♯^{cs}_x α) = α(R^τ_x)`. -/
theorem oneForm_sharpAt [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.oneForm.1 x ![S.sharpAt x α] = α (S.reebAt x) := by
  have h1 := congrArg (· (S.reebAt x)) (S.flatAt_sharpAt hn x α)
  rw [S.flatAt_apply, S.twoForm_reebAt_right hn x, S.oneForm_reebAt hn x, mul_one, zero_add] at h1
  exact h1

/-- Contraction `Ω_x(♯^{cs}_x α, w) = α w - α(R^τ_x) τ_x(w)`. -/
theorem twoForm_sharpAt [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (w : TangentSpace I x) :
    S.twoForm.1 x ![S.sharpAt x α, w] = α w - α (S.reebAt x) * S.oneForm.1 x ![w] := by
  have h1 := congrArg (· w) (S.flatAt_sharpAt hn x α)
  rw [S.flatAt_apply, oneForm_sharpAt S hn x α] at h1; linarith

lemma gradAt_add [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)
    (F G : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.gradAt (F + G) x = S.gradAt F x + S.gradAt G x := by
  apply S.injective_flatAt hn x
  rw [S.flatAt_gradAt hn, map_add, S.flatAt_gradAt hn, S.flatAt_gradAt hn]
  exact congrArg (·) (mvfderiv_add (F.contMDiff.mdifferentiableAt (by simp))
    (G.contMDiff.mdifferentiableAt (by simp)))

lemma gradAt_smul [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)
    (c : ℝ) (F : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.gradAt (c • F) x = c • S.gradAt F x := by
  apply S.injective_flatAt hn x
  rw [S.flatAt_gradAt hn, map_smul, S.flatAt_gradAt hn]
  exact mvfderiv_const_smul_field (I := I) (⇑F) x c

lemma gradAt_eq_sharpAt [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.gradAt H x = S.sharpAt x (mvfderiv I H x) := by
  apply S.injective_flatAt hn x; rw [S.flatAt_gradAt hn, S.flatAt_sharpAt hn]

/-- Cosymplectic Poisson bivector `Λ^{cs}_x(α, β) = Ω_x(♯^{cs}_x α, ♯^{cs}_x β)`. -/
def cosympBivectorAt (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  SmoothBundleForm.eval₂ S.twoForm x (S.sharpAt x α) (S.sharpAt x β)

theorem cosympBivectorAt_def (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cosympBivectorAt S x α β =
      SmoothBundleForm.eval₂ S.twoForm x (S.sharpAt x α) (S.sharpAt x β) := by rfl

theorem cosympBivectorAt_skew (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cosympBivectorAt S x α β = -cosympBivectorAt S x β α := by
  rw [cosympBivectorAt_def, cosympBivectorAt_def, SmoothBundleForm.eval₂_swap]

@[simp] theorem cosympBivectorAt_self (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    cosympBivectorAt S x α α = 0 :=
  SmoothBundleForm.eval₂_self S.twoForm x _

/-- Pointwise bivector sharp map `♯_{Λ^{cs}}(α) = ♯^{cs}(α) - α(R^τ) R^τ`. -/
def cosympSharpLambdaAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x where
  toFun α := S.sharpAt x α - α (S.reebAt x) • S.reebAt x
  map_add' α β := by simp only [map_add, add_apply, add_smul]; abel
  map_smul' c α := by simp only [map_smul, smul_apply, smul_eq_mul, smul_smul, smul_sub]; rfl
  cont := by fun_prop

@[simp, grind =] theorem cosympSharpLambdaAt_apply (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    cosympSharpLambdaAt S x α = S.sharpAt x α - α (S.reebAt x) • S.reebAt x := by rfl

theorem oneForm_cosympSharpLambdaAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.oneForm.1 x ![cosympSharpLambdaAt S x α] = 0 := by
  rw [cosympSharpLambdaAt_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    oneForm_sharpAt S hn x α, S.oneForm_reebAt hn x, smul_eq_mul, mul_one, sub_self]

theorem twoForm_cosympSharpLambdaAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) (α : TangentSpace I x →L[ℝ] ℝ)
    (w : TangentSpace I x) :
    S.twoForm.1 x ![cosympSharpLambdaAt S x α, w] =
      α w - α (S.reebAt x) * S.oneForm.1 x ![w] := by
  have hsub : ![S.sharpAt x α - α (S.reebAt x) • S.reebAt x, w] =
      Function.update ![S.sharpAt x α, w] 0 (S.sharpAt x α - α (S.reebAt x) • S.reebAt x) := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update (![S.sharpAt x α, w] : Fin 2 → TangentSpace I x) 0 (S.sharpAt x α) =
      ![S.sharpAt x α, w] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update (![S.sharpAt x α, w] : Fin 2 → TangentSpace I x) 0
      (α (S.reebAt x) • S.reebAt x) = ![α (S.reebAt x) • S.reebAt x, w] := by
    ext i; fin_cases i <;> rfl
  have hsm : (![α (S.reebAt x) • S.reebAt x, w] : Fin 2 → TangentSpace I x) =
      Function.update ![S.reebAt x, w] 0 (α (S.reebAt x) • S.reebAt x) := by
    ext i; fin_cases i <;> rfl
  have h3 : Function.update (![S.reebAt x, w] : Fin 2 → TangentSpace I x) 0 (S.reebAt x) =
      ![S.reebAt x, w] := by ext i; fin_cases i <;> rfl
  rw [cosympSharpLambdaAt_apply, hsub, (S.twoForm.1 x).map_update_sub, h1, h2, hsm,
    (S.twoForm.1 x).map_update_smul, h3, smul_eq_mul, S.twoForm_reebAt_left hn x w, mul_zero,
    sub_zero, twoForm_sharpAt S hn x α w]

/-- Pairing identity `β (♯_{Λ^{cs}} α) = Λ^{cs}(β, α)`. -/
@[grind =] theorem cosympSharpLambdaAt_pairing [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    β (cosympSharpLambdaAt S x α) = cosympBivectorAt S x β α := by
  have hβ := congrArg (· (cosympSharpLambdaAt S x α)) (S.flatAt_sharpAt hn x β)
  rw [S.flatAt_apply, oneForm_cosympSharpLambdaAt S hn x α, mul_zero, add_zero] at hβ
  have hneg : S.twoForm.1 x ![cosympSharpLambdaAt S x α, S.sharpAt x β] =
      -cosympBivectorAt S x β α := by
    rw [twoForm_cosympSharpLambdaAt S hn x α, oneForm_sharpAt S hn x β]
    have hα := congrArg (· (S.sharpAt x β)) (S.flatAt_sharpAt hn x α)
    rw [S.flatAt_apply, oneForm_sharpAt S hn x α, oneForm_sharpAt S hn x β] at hα
    rw [cosympBivectorAt_def, SmoothBundleForm.eval₂_swap, SmoothBundleForm.eval₂_apply]; linarith
  have hswap := SmoothBundleForm.eval₂_swap S.twoForm x (S.sharpAt x β) (cosympSharpLambdaAt S x α)
  rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply] at hswap
  linarith

theorem cosympBivectorAt_eq_apply_cosympSharpLambdaAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    cosympBivectorAt S x α β = α (cosympSharpLambdaAt S x β) :=
  (cosympSharpLambdaAt_pairing S hn x β α).symm

private lemma contMDiff_cosympFlatAt :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (S.flatAt x)) := by
  intro x₀
  let ηSec := SmoothForm.degreeOneEquiv S.oneForm
  have hΩ₀ := (contMDiffAt_hom_bundle (f := fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
    (SmoothTwoForm.flat S.twoForm x)).mp (SmoothTwoForm.contMDiff_flat S.twoForm x₀)).2
  have hη₀ := (contMDiffAt_hom_bundle (f := fun x : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (ηSec x)).mp (ηSec.contMDiff x₀)).2
  let e₁ := trivializationAt E (TangentSpace I) x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, (hΩ₀.add
    ((((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip.contDiff).comp_contMDiffAt
      hη₀).clm_apply hη₀)).congr_of_eventuallyEq ?_⟩
  filter_upwards [e₁.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)] with x hx
  ext v w
  simp only [Pi.add_apply, Function.comp_apply, add_apply]
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) (ϕ := S.flatAt x) hx hx (Set.mem_univ _),
    inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ)
      (ϕ := SmoothTwoForm.flat S.twoForm x) hx hx (Set.mem_univ _)]
  simp only [ηSec, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Trivial.fiberBundle_trivializationAt',
    Trivial.linearMapAt_trivialization, Trivial.continuousLinearMapAt_trivialization,
    LinearMap.id_coe, id_eq,
    Trivialization.symmL_apply (trivializationAt E (TangentSpace I) x₀) hx,
    S.flatAt_apply, SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

private lemma sharpAt_eq_inverse_flatAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    S.sharpAt x α = (S.flatAt x).inverse α :=
  S.injective_flatAt hn x
    (by rw [S.flatAt_sharpAt hn, (S.isInvertible_flatAt hn x).self_apply_inverse])

/-- Smooth cosymplectic musical sharp isomorphism `♯^{cs} : Γ¹(M) → X(M)`. -/
def cosympSharp [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun α :=
    { toFun := fun x ↦ S.sharpAt x (SmoothForm.degreeOneEquiv α x)
      contMDiff_toFun := by
        simp_rw [sharpAt_eq_inverse_flatAt S hn]
        exact ((contMDiff_cosympFlatAt S).clm_bundle_inverse
          (S.isInvertible_flatAt hn)).clm_bundle_apply
          (SmoothForm.degreeOneEquiv α).contMDiff }
  map_add' α β := ContMDiffSection.ext fun x ↦ by simp
  map_smul' c α := ContMDiffSection.ext fun x ↦ by simp

@[simp, grind =] theorem cosympSharp_apply [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (α : SmoothForm I M ℝ 1) (x : M) :
    cosympSharp S hn α x = S.sharpAt x (SmoothForm.degreeOneEquiv α x) := by rfl

@[simp] theorem flat_cosympSharp [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (α : SmoothForm I M ℝ 1) :
    S.flat (cosympSharp S hn α) = α := by
  apply SmoothForm.degreeOneEquiv.injective; ext x v
  rw [S.degreeOneEquiv_flat, cosympSharp_apply, S.flatAt_sharpAt hn]

@[simp] theorem cosympSharp_flat [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    cosympSharp S hn (S.flat X) = X := by
  ext x; rw [cosympSharp_apply, S.degreeOneEquiv_flat, S.sharpAt_flatAt hn]

/-- Smooth bundle map `♯_{Λ^{cs}} : Γ¹(M) → X(M)`. -/
def cosympSharpLambda [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 2 * n + 1) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun α := cosympSharp S hn α - SmoothForm.evalVectorField α (S.reeb hn) • S.reeb hn
  map_add' α β := by
    ext x
    simp only [map_add, SmoothForm.evalVectorField_add_left, add_smul,
      ContMDiffSection.coe_sub, ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply,
      ContMDiffSection.smul_apply]
    abel
  map_smul' c α := by
    ext x
    simp only [map_smul, SmoothForm.evalVectorField_smul_left, RingHom.id_apply,
      ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, ContMDiffMap.coe_smul, Pi.sub_apply,
      Pi.smul_apply, ContMDiffSection.smul_apply, smul_eq_mul, smul_smul, smul_sub]

@[simp, grind =] theorem cosympSharpLambda_apply [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (α : SmoothForm I M ℝ 1) (x : M) :
    cosympSharpLambda S hn α x = cosympSharpLambdaAt S x (SmoothForm.degreeOneEquiv α x) := by
  have hdef : cosympSharpLambda S hn α =
      cosympSharp S hn α - SmoothForm.evalVectorField α (S.reeb hn) • S.reeb hn := rfl
  rw [hdef, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply,
    cosympSharpLambdaAt_apply, cosympSharp_apply, SmoothForm.evalVectorField_apply, S.reeb_apply hn]

theorem hamiltonianVectorFieldAt_eq_cosympSharpLambdaAt [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    S.hamiltonianVectorFieldAt H x = cosympSharpLambdaAt S x (mvfderiv I H x) := by
  apply S.injective_flatAt hn x; ext w
  rw [S.flatAt_apply, S.twoForm_hamiltonianVectorFieldAt hn H x w,
    S.oneForm_hamiltonianVectorFieldAt hn H x, zero_mul, add_zero, S.flatAt_apply,
    oneForm_cosympSharpLambdaAt S hn x, zero_mul, add_zero, twoForm_cosympSharpLambdaAt S hn x]

/-- Equation `\eqref{Poisson-bra-coi-2--}`: `X_H^{cs} = ♯_{Λ^{cs}}(dH)`. -/
theorem hamiltonianVectorField_eq_cosympSharpLambda [FiniteDimensional ℝ E]
    (hn : Module.finrank ℝ E = 2 * n + 1) (H : C^∞⟮I, M; ℝ⟯) :
    S.hamiltonianVectorField hn H =
      cosympSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) := by
  ext x; rw [S.hamiltonianVectorField_apply hn,
    hamiltonianVectorFieldAt_eq_cosympSharpLambdaAt S hn, cosympSharpLambda_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

end MusicalMaps

end CosymplecticManifolds

end Papers.arxiv_2308_10336
end
