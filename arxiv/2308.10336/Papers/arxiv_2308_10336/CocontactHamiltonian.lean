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

public import Papers.arxiv_2308_10336.CocontactDiffeomorphisms

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-! # Cocontact Hamiltonian, Energy, and Strict Vector Fields

Formalizes the three dynamical vector fields of Section 3.3 of `arXiv:2308.10336`:
cocontact Hamiltonian (`X_H^{cc}`), energy (`E_H^{cc}`), and strict (`ξ_H^{cc}`) vector
fields, their intrinsic characterizations, Lie derivatives, volume divergences, and energy laws
(`\eqref{murat}`–`\eqref{L-xi-eta-cc-div}`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

/-! ### Smooth Form and Wedge Helpers -/

section WedgeHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mextDerivₗ_smul_oneForm_add (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (f • α) =
      (mextDerivₗ I 0 (SmoothForm.ofFunction f)).wedge α + f • mextDerivₗ I 1 α := by
  apply Subtype.ext; funext x; ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  have hs : ((f • α : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1) = fun y ↦ f y • α.1 y :=
    SmoothForm.coe_smul_contMDiffMap f α
  rw [hv, mextDerivₗ_apply, hs, mextDeriv_fun_smul_apply
    (f.contMDiff.mdifferentiableAt (by simp)) (α.mdifferentiableAt x),
    SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.wedge_apply_one_one, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
    mextDeriv_ofFunction, SmoothForm.smul_contMDiffMap_apply, mextDerivₗ_apply]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, smul_eq_mul,
    Matrix.cons_val_fin_one]

private lemma neg_smul_contMDiffMap {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ k) :
    (-f) • φ = -(f • φ) := by
  apply Subtype.ext; funext x; ext v; simp [SmoothForm.coe_smul_contMDiffMap]

private lemma wedge_castDegree_right {a b l : ℕ} (h : a = b) (φ : SmoothForm I M ℝ l)
    (ψ : SmoothForm I M ℝ a) :
    φ.wedge (SmoothForm.castDegree h ψ) =
      SmoothForm.castDegree (congrArg (l + ·) h) (φ.wedge ψ) := by
  subst h; rfl

private lemma castDegree_castDegree {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (φ : SmoothForm I M ℝ a) :
    SmoothForm.castDegree h₂ (SmoothForm.castDegree h₁ φ) =
      SmoothForm.castDegree (h₁.trans h₂) φ := by
  subst h₁ h₂; rfl

private lemma castDegree_smul_contMDiffMap {a b : ℕ} (h : a = b) (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ a) :
    SmoothForm.castDegree h (f • φ) = f • SmoothForm.castDegree h φ := by
  subst h; rfl

private lemma wedge_smul_contMDiffMap_right {a b : ℕ} (φ : SmoothForm I M ℝ a)
    (f : C^∞⟮I, M; ℝ⟯) (ψ : SmoothForm I M ℝ b) :
    φ.wedge (f • ψ) = f • (φ.wedge ψ) := by
  apply Subtype.ext; funext x; ext v
  simp only [SmoothForm.coe_wedge, SmoothForm.coe_smul_contMDiffMap,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right]

private lemma wedge_smul_contMDiffMap_left {a b : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (φ : SmoothForm I M ℝ a) (ψ : SmoothForm I M ℝ b) :
    (f • φ).wedge ψ = f • (φ.wedge ψ) := by
  apply Subtype.ext; funext x; ext v
  simp only [SmoothForm.coe_wedge, SmoothForm.coe_smul_contMDiffMap,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.pairedWedge_smul_left]

private lemma wedge_assoc_cast {a b c : ℕ} (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ b) (χ : SmoothForm I M ℝ c) :
    (φ.wedge ψ).wedge χ =
      SmoothForm.castDegree (Nat.add_assoc a b c).symm (φ.wedge (ψ.wedge χ)) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.castDegree_apply_eval, SmoothForm.wedge_assoc_apply]

private lemma wedge_assoc_cast' {a b c : ℕ} (φ : SmoothForm I M ℝ a)
    (ψ : SmoothForm I M ℝ b) (χ : SmoothForm I M ℝ c) :
    φ.wedge (ψ.wedge χ) =
      SmoothForm.castDegree (Nat.add_assoc a b c) ((φ.wedge ψ).wedge χ) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.castDegree_apply_eval]
  have ha := SmoothForm.wedge_assoc_apply φ ψ χ x (v ∘ Fin.cast (Nat.add_assoc a b c))
  have hv : (v ∘ Fin.cast (Nat.add_assoc a b c)) ∘ Fin.cast (Nat.add_assoc a b c).symm = v := by
    ext i; simp
  rw [hv] at ha
  exact ha.symm

private lemma wedge_comm_even_left {k b : ℕ} (φ : SmoothForm I M ℝ (2 * k))
    (ψ : SmoothForm I M ℝ b) :
    φ.wedge ψ = SmoothForm.castDegree (Nat.add_comm b (2 * k)) (ψ.wedge φ) := by
  apply Subtype.ext; funext x; ext v
  rw [SmoothForm.castDegree_apply_eval, SmoothForm.wedge_comm,
    Even.neg_one_pow ⟨k * b, by ring⟩, one_smul]

private lemma tau_wedge_smul_tau_wedge {k : ℕ} (τ : SmoothForm I M ℝ 1) (f : C^∞⟮I, M; ℝ⟯)
    (ψ : SmoothForm I M ℝ k) : τ.wedge ((f • τ).wedge ψ) = 0 := by
  have h1 : τ.wedge (f • τ) = 0 := by
    rw [wedge_smul_contMDiffMap_right, wedge_oneForm_self, smul_zero]
  rw [wedge_assoc_cast', h1, LinearMap.map_zero₂, map_zero]

private lemma oneForm_wedge_twoForm_wedge_self (τ : SmoothForm I M ℝ 1) (β : SmoothForm I M ℝ 2) :
    τ.wedge (β.wedge τ) = 0 := by
  have hcomm : τ.wedge β = SmoothForm.castDegree (Nat.add_comm 2 1) (β.wedge τ) := by
    apply Subtype.ext; funext y; ext w
    rw [SmoothForm.wedge_comm, Even.neg_one_pow ⟨1, rfl⟩, one_smul,
      SmoothForm.castDegree_apply_eval]
  have h0 : (β.wedge τ).wedge τ = 0 := by
    rw [wedge_assoc_cast, wedge_oneForm_self, map_zero]; rfl
  rw [wedge_assoc_cast', hcomm, wedge_castDegree_left, h0]; rfl

private lemma tau_wedge_eta_wedge_wedge {a b : ℕ} (τ η : SmoothForm I M ℝ 1)
    (A : SmoothForm I M ℝ a) (B : SmoothForm I M ℝ b) :
    τ.wedge (η.wedge (A.wedge B)) =
      SmoothForm.castDegree (by omega : ((1 + (1 + a)) + b) = 1 + (1 + (a + b)))
        ((τ.wedge (η.wedge A)).wedge B) := by
  rw [wedge_assoc_cast' η A B, wedge_castDegree_right, wedge_assoc_cast' τ (η.wedge A) B,
    castDegree_castDegree]

private lemma tau_wedge_eta_wedge_wedgePow_right {k : ℕ} (τ η : SmoothForm I M ℝ 1)
    (A B : SmoothForm I M ℝ 2) :
    τ.wedge (η.wedge ((SmoothForm.wedgePow A k).wedge B)) =
      SmoothForm.castDegree (by omega : 1 + (1 + (2 + 2 * k)) = 1 + (1 + (2 * k + 2)))
        (τ.wedge (η.wedge (B.wedge (SmoothForm.wedgePow A k)))) := by
  rw [wedge_comm_even_left (SmoothForm.wedgePow A k) B, wedge_castDegree_right,
    wedge_castDegree_right]

private lemma tau_wedge_eta_wedge_lieDeriv_wedgePow
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (τ η : SmoothForm I M ℝ 1)
    (σ : SmoothForm I M ℝ 2) (r : C^∞⟮I, M; ℝ⟯)
    (hL : τ.wedge (η.wedge (SmoothForm.lieDeriv X σ)) = (-r) • (τ.wedge (η.wedge σ)))
    (k : ℕ) :
    τ.wedge (η.wedge (SmoothForm.lieDeriv X (SmoothForm.wedgePow σ k))) =
      (-((k : ℝ) • r)) • (τ.wedge (η.wedge (SmoothForm.wedgePow σ k))) := by
  induction k with
  | zero =>
    have h1 : SmoothForm.wedgePow σ 0 = SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) :=
      Subtype.ext <| funext fun _ ↦ by
        ext _; simp [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply]
    rw [h1, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, mextDerivₗ_ofFunction_one,
      SmoothForm.interior_zero, map_zero, map_zero]
    simp
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.lieDeriv_wedge, map_add, map_add]
    have hterm1 :
        τ.wedge (η.wedge ((SmoothForm.lieDeriv X (SmoothForm.wedgePow σ k)).wedge σ)) =
        (-((k : ℝ) • r)) • τ.wedge (η.wedge ((SmoothForm.wedgePow σ k).wedge σ)) := by
      rw [tau_wedge_eta_wedge_wedge, ih, wedge_smul_contMDiffMap_left,
        castDegree_smul_contMDiffMap, ← tau_wedge_eta_wedge_wedge]
    have hterm2 :
        τ.wedge (η.wedge ((SmoothForm.wedgePow σ k).wedge (SmoothForm.lieDeriv X σ))) =
        (-r) • τ.wedge (η.wedge ((SmoothForm.wedgePow σ k).wedge σ)) := by
      rw [tau_wedge_eta_wedge_wedgePow_right, tau_wedge_eta_wedge_wedge, hL,
        wedge_smul_contMDiffMap_left, castDegree_smul_contMDiffMap,
        castDegree_smul_contMDiffMap, ← tau_wedge_eta_wedge_wedge,
        ← tau_wedge_eta_wedge_wedgePow_right]
    have hcoeff : -((k : ℝ) • r) + -r = -(((k + 1 : ℕ) : ℝ) • r) := by
      ext x
      simp only [Nat.cast_add, Nat.cast_one, ContMDiffMap.coe_add, ContMDiffMap.coe_neg,
        ContMDiffMap.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hterm1, hterm2, ← add_smul, hcoeff]

end WedgeHelpers

/-! ### Cocontact Hamiltonian, Energy, and Strict Vector Fields -/

section CocontactThreeVFs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (S : CocontactStructure I M n) (hn : finrank ℝ E = 2 * n + 2)

theorem reebTauDeriv_eq_vectorFieldDerivation :
    reebTauDeriv S hn = vectorFieldDerivation (S.reebTau hn) :=
  Derivation.ext fun F ↦ ContMDiffMap.ext fun x ↦ by
    rw [reebTauDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      S.reebTau_apply hn]

theorem reebEtaDeriv_eq_vectorFieldDerivation :
    reebEtaDeriv S hn = vectorFieldDerivation (S.reebEta hn) :=
  Derivation.ext fun F ↦ ContMDiffMap.ext fun x ↦ by
    rw [reebEtaDeriv_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      S.reebEta_apply hn]

omit [FiniteDimensional ℝ E] in
private lemma interior_twoForm_mextDeriv_eta_smul (f : C^∞⟮I, M; ℝ⟯)
    (R : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hR : SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) R = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (f • R) = 0 := by
  ext x v
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, ContMDiffSection.smul_apply]
  have hf := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x v) hR
  rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply] at hf
  have hv : Matrix.vecCons (f x • R x) v = Function.update (Matrix.vecCons (R x) v) 0 (f x • R x) :=
    by ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  have hv0 : Function.update (Matrix.vecCons (R x) v) 0 (R x) = Matrix.vecCons (R x) v := by
    ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
  rw [hv, ((mextDerivₗ I 1 S.eta).1 x).map_update_smul, hv0, hf]; simp

private lemma sharp_add (α β : SmoothForm I M ℝ 1) :
    S.sharp hn (α + β) = S.sharp hn α + S.sharp hn β := by
  rw [← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn,
    map_add]

private lemma sharp_smul (c : ℝ) (α : SmoothForm I M ℝ 1) :
    S.sharp hn (c • α) = c • S.sharp hn α := by
  rw [← S.flatEquiv_symm_apply hn, ← S.flatEquiv_symm_apply hn, map_smul]

@[simp] theorem interior_mextDeriv_eta_reebTau :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (S.reebTau hn) = 0 := by
  ext x v; rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, S.reebTau_apply hn]
  have hv : Matrix.vecCons (S.reebTauAt x) v = ![S.reebTauAt x, v 0] := by
    ext i; fin_cases i <;> rfl
  rw [hv, mextDerivₗ_apply, S.mextDeriv_eta_reebTauAt_left hn]; rfl

@[simp] theorem interior_mextDeriv_eta_reebEta :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (S.reebEta hn) = 0 := by
  ext x v; rw [SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, S.reebEta_apply hn]
  have hv : Matrix.vecCons (S.reebEtaAt x) v = ![S.reebEtaAt x, v 0] := by
    ext i; fin_cases i <;> rfl
  rw [hv, mextDerivₗ_apply, S.mextDeriv_eta_reebEtaAt_left hn]; rfl

/-- Cocontact Hamiltonian vector field `X_H^{cc} = ♯_{Λ^{cc}}(dH) - H R^η` (`\eqref{murat}`). -/
def cocontactHamVF : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun H :=
    cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • S.reebEta hn
  map_add' H₁ H₂ := by
    rw [ofFunction_add, map_add, map_add, add_smul]; abel
  map_smul' c H := by
    rw [ofFunction_smul, map_smul, map_smul, RingHom.id_apply, smul_assoc, smul_sub]

theorem cocontactHamVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactHamVF S hn H =
      cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) - H • S.reebEta hn := by
  rfl

theorem cocontactHamVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactHamVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebTauDeriv S hn H • S.reebTau hn -
        (reebEtaDeriv S hn H + H) • S.reebEta hn := by
  rw [cocontactHamVF_def, cocontactSharpLambda_def,
    SmoothForm.evalVectorField_mextDeriv_ofFunction,
    SmoothForm.evalVectorField_mextDeriv_ofFunction,
    ← reebEtaDeriv_eq_vectorFieldDerivation S hn,
    ← reebTauDeriv_eq_vectorFieldDerivation S hn, add_smul]
  abel

@[simp, grind =] theorem cocontactHamVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactHamVF S hn H x =
      cocontactSharpLambdaAt S x (mvfderiv I H x) - H x • S.reebEtaAt x := by
  rw [cocontactHamVF_def, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply,
    cocontactSharpLambda_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, S.reebEta_apply hn]

@[simp] theorem evalVectorField_tau_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactHamVF S hn H) = 0 := by
  ext x; rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    cocontactHamVF_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    tau_cocontactSharpLambdaAt S hn, S.tau_reebEtaAt hn, smul_eq_mul, mul_zero, sub_zero,
    ContMDiffMap.coe_zero, Pi.zero_apply]

@[simp] theorem evalVectorField_eta_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactHamVF S hn H) = -H := by
  ext x; rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    cocontactHamVF_apply, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub, map_smul,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    eta_cocontactSharpLambdaAt S hn, S.eta_reebEtaAt hn, smul_eq_mul, mul_one, zero_sub,
    ContMDiffMap.coe_neg, Pi.neg_apply]

theorem interior_mextDeriv_eta_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactHamVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactHamVF_eq_sharp, map_sub, map_sub,
    interior_twoForm_mextDeriv_eta_smul S (reebTauDeriv S hn H) (S.reebTau hn)
      (interior_mextDeriv_eta_reebTau S hn),
    interior_twoForm_mextDeriv_eta_smul S (reebEtaDeriv S hn H + H) (S.reebEta hn)
      (interior_mextDeriv_eta_reebEta S hn),
    sub_zero, sub_zero]
  apply SmoothForm.degreeOneEquiv.injective; ext x w
  simp only [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply, S.sharp_apply hn, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    mextDerivₗ_apply, mextDeriv_eta_sharpAt_left S hn, map_sub,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, ContMDiffSection.smul_apply, smul_apply, smul_eq_mul, reebEtaDeriv_apply,
    reebTauDeriv_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]
  ring

theorem eq_cocontactHamVF_iff (H : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    X = cocontactHamVF S hn H ↔
      SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) X =
        mextDerivₗ I 0 (SmoothForm.ofFunction H) -
          reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau ∧
      SmoothForm.evalVectorField S.eta X = -H ∧
      SmoothForm.evalVectorField S.tau X = 0 := by
  refine ⟨by rintro rfl; exact ⟨interior_mextDeriv_eta_cocontactHamVF S hn H,
    evalVectorField_eta_cocontactHamVF S hn H, evalVectorField_tau_cocontactHamVF S hn H⟩,
    fun ⟨hdη, hη, hτ⟩ ↦ ?_⟩
  ext x; apply S.injective_flatAt hn x; ext w
  rw [S.flatAt_apply]
  have hdηx := congrArg (fun α ↦ SmoothForm.degreeOneEquiv α x w) hdη
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
    SmoothBundleForm.eval₂_apply] at hdηx
  have hηx := congrArg (· x) hη
  have hτx := congrArg (· x) hτ
  simp only [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hηx hτx
  have hHd : S.flatAt x (cocontactHamVF S hn H x) w =
      (mvfderiv I H x w - reebEtaDeriv S hn H x * S.eta.1 x ![w] -
        reebTauDeriv S hn H x * S.tau.1 x ![w]) - H x * S.eta.1 x ![w] := by
    have hd := congrArg (fun α ↦ SmoothForm.degreeOneEquiv α x w)
      (interior_mextDeriv_eta_cocontactHamVF S hn H)
    have hη' := congrArg (· x) (evalVectorField_eta_cocontactHamVF S hn H)
    have hτ' := congrArg (· x) (evalVectorField_tau_cocontactHamVF S hn H)
    simp only [SmoothTwoForm.degreeOneEquiv_interiorₗ, SmoothTwoForm.flat_apply,
      SmoothBundleForm.eval₂_apply, map_sub, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_sub, Pi.sub_apply,
      sub_apply, ContMDiffSection.smul_apply, smul_apply,
      SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul] at hd
    simp only [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
      ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hη' hτ'
    rw [S.flatAt_apply, hd, hη', hτ']; ring
  rw [hHd, hdηx, hηx, hτx]
  simp only [map_sub, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, ContMDiffSection.smul_apply, smul_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
  ring

/-- Relationship `{F, H}^{cc} = X_H^{cc}(F) + F R^η(H)` (`\eqref{3-def--}`). -/
theorem vectorFieldDerivation_cocontactHamVF (F H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactHamVF S hn H) F =
      cocontactJacobiBracket S hn F H - F * reebEtaDeriv S hn H := by
  ext x
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactHamVF_apply, map_sub,
    map_smul, smul_eq_mul, ← reebEtaDeriv_apply S hn, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, cocontactJacobiBracket_apply, cocontactAPBideriv_apply,
    cocontactBivectorAt_eq_eval_sharpLambdaAt S hn]
  ring

@[simp] theorem vectorFieldDerivation_cocontactHamVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactHamVF S hn H) H = -(reebEtaDeriv S hn H * H) := by
  ext x
  rw [ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, Pi.neg_apply, Pi.mul_apply,
    vectorFieldDerivation_cocontactHamVF, ContMDiffMap.coe_sub, ContMDiffMap.coe_mul,
    Pi.sub_apply, Pi.mul_apply, cocontactJacobiBracket_apply,
    (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_self]
  rw [ContMDiffMap.coe_zero, Pi.zero_apply]
  ring

@[simp] theorem lieDeriv_cocontactHamVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactHamVF S hn H) S.tau = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau]
  have hi : S.tau.interior (cocontactHamVF S hn H) = 0 := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_tau_cocontactHamVF]; rfl
  rw [hi, map_zero]

theorem lieDeriv_cocontactHamVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactHamVF S hn H) S.eta =
      (-reebEtaDeriv S hn H) • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, twoForm_interior_eq_interiorₗ,
    interior_mextDeriv_eta_cocontactHamVF]
  have hi : S.eta.interior (cocontactHamVF S hn H) = SmoothForm.ofFunction (-H) := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_eta_cocontactHamVF]
    simp [SmoothForm.coe_ofFunction]
  rw [hi, ofFunction_neg, map_neg, neg_smul_contMDiffMap]; abel

theorem lieDeriv_cocontactHamVF_mextDeriv_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactHamVF S hn H) (mextDerivₗ I 1 S.eta) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebEtaDeriv S hn H))).wedge S.eta -
        reebEtaDeriv S hn H • mextDerivₗ I 1 S.eta -
        (mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau := by
  rw [← SmoothForm.mextDerivₗ_lieDeriv, lieDeriv_cocontactHamVF_eta, map_sub,
    mextDerivₗ_smul_oneForm_add, mextDerivₗ_smul_oneForm_add,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp S.closed_tau, smul_zero, add_zero,
    ofFunction_neg, map_neg, LinearMap.map_neg₂, neg_smul_contMDiffMap]
  abel

theorem isCocontactVF_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    IsCocontactVF S (cocontactHamVF S hn H) := by
  rw [isCocontactVF_iff]
  exact ⟨lieDeriv_cocontactHamVF_tau S hn H, reebEtaDeriv S hn H, reebTauDeriv S hn H,
    lieDeriv_cocontactHamVF_eta S hn H⟩

theorem isStrictCocontactVF_cocontactHamVF_iff (H : C^∞⟮I, M; ℝ⟯) :
    IsStrictCocontactVF S (cocontactHamVF S hn H) ↔ reebEtaDeriv S hn H = 0 := by
  rw [isStrictCocontactVF_iff]
  refine ⟨fun ⟨_, g, hg⟩ ↦ ContMDiffMap.ext fun x ↦ ?_, fun h0 ↦
    ⟨lieDeriv_cocontactHamVF_tau S hn H, reebTauDeriv S hn H, by
      rw [lieDeriv_cocontactHamVF_eta, h0, neg_zero, zero_smul, zero_sub,
        ← neg_smul_contMDiffMap]⟩⟩
  have hx := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x ![S.reebEtaAt x]) hg
  simp only [lieDeriv_cocontactHamVF_eta, sub_eq_add_neg, SmoothForm.add_toRoughForm,
    SmoothForm.neg_toRoughForm, SmoothForm.coe_smul_contMDiffMap, Pi.add_apply, Pi.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, S.eta_reebEtaAt hn x, S.tau_reebEtaAt hn x,
    mul_one, mul_zero, neg_zero, add_zero, ContMDiffMap.coe_neg] at hx
  exact neg_eq_zero.mp hx

/-- Lie derivative of `cocontactSignedVolume S` along `X_H^{cc}` (`\eqref{L-X-vol-cc}`). -/
theorem lieDeriv_cocontactHamVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactHamVF S hn H) (cocontactSignedVolume S) =
      (-((n + 1 : ℝ) • reebEtaDeriv S hn H)) • cocontactSignedVolume S := by
  have hηdη :
      S.tau.wedge (S.eta.wedge (SmoothForm.lieDeriv (cocontactHamVF S hn H)
        (mextDerivₗ I 1 S.eta))) =
      (-reebEtaDeriv S hn H) • S.tau.wedge (S.eta.wedge (mextDerivₗ I 1 S.eta)) := by
    rw [lieDeriv_cocontactHamVF_mextDeriv_eta, map_sub, map_sub, map_sub, map_sub, map_neg,
      map_neg, wedge_oneForm_wedge_self _ S.eta, map_zero, neg_zero, zero_sub]
    have h2 : S.tau.wedge (S.eta.wedge
        ((mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau)) = 0 := by
      rw [wedge_assoc_cast' S.eta, wedge_castDegree_right, oneForm_wedge_twoForm_wedge_self]
      rfl
    rw [h2, sub_zero, wedge_smul_contMDiffMap_right, wedge_smul_contMDiffMap_right,
      neg_smul_contMDiffMap]
  have hpow := tau_wedge_eta_wedge_lieDeriv_wedgePow (cocontactHamVF S hn H) S.tau S.eta
    (mextDerivₗ I 1 S.eta) (reebEtaDeriv S hn H) hηdη n
  have hvol :
      SmoothForm.lieDeriv (cocontactHamVF S hn H)
          (S.tau.wedge (S.eta.wedge (SmoothForm.wedgePow (mextDerivₗ I 1 S.eta) n))) =
        (-((n + 1 : ℝ) • reebEtaDeriv S hn H)) •
          (S.tau.wedge (S.eta.wedge (SmoothForm.wedgePow (mextDerivₗ I 1 S.eta) n))) := by
    have hLτ := lieDeriv_cocontactHamVF_tau S hn H
    have hLη := lieDeriv_cocontactHamVF_eta S hn H
    rw [SmoothForm.lieDeriv_wedge, hLτ, LinearMap.map_zero₂, zero_add, SmoothForm.lieDeriv_wedge,
      map_add, hLη, LinearMap.map_sub₂, map_sub, tau_wedge_smul_tau_wedge,
      sub_zero, wedge_smul_contMDiffMap_left, wedge_smul_contMDiffMap_right, hpow, ← add_smul]
    have hcoeff : -reebEtaDeriv S hn H + -((n : ℝ) • reebEtaDeriv S hn H) =
        -((n + 1 : ℝ) • reebEtaDeriv S hn H) := by
      ext x
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcoeff]
  have hsv : cocontactSignedVolume S =
      ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹) •
        SmoothForm.castDegree (by omega : 1 + (1 + 2 * n) = 2 * n + 2)
          (S.tau.wedge (S.eta.wedge (SmoothForm.wedgePow (mextDerivₗ I 1 S.eta) n))) := by
    apply Subtype.ext; funext x; ext v
    simp only [cocontactSignedVolume_def, cocontactVolumeForm_def, SmoothForm.smul_toRoughForm,
      Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      SmoothForm.castDegree_apply_eval]
    ring
  rw [hsv, map_smul, SmoothForm.lieDeriv_castDegree, hvol, castDegree_smul_contMDiffMap,
    smul_comm ((-1 : ℝ) ^ (n * (n - 1) / 2) * (n.factorial : ℝ)⁻¹)]

/-- Divergence of `X_H^{cc}` (`\eqref{div-X-H-cc}`): `div(X_H^{cc}) = -(n + 1) R^η(H)`. -/
@[simp] theorem div_cocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactHamVF S hn H) =
      -((n + 1 : ℝ) • reebEtaDeriv S hn H) :=
  SmoothForm.div_eq_of_lieDeriv_eq _ _ _ _ (lieDeriv_cocontactHamVF_cocontactSignedVolume S hn H)

/-- Cocontact energy vector field `E_H^{cc} = ♯_{Λ^{cc}}(dH)` (`\eqref{E-H-cc}`). -/
def cocontactEnergyVF : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun H := cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H))
  map_add' H₁ H₂ := by rw [ofFunction_add, map_add, map_add]
  map_smul' c H := by rw [ofFunction_smul, LinearMap.map_smul, LinearMap.map_smul]; rfl

theorem cocontactEnergyVF_def (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyVF S hn H =
      cocontactSharpLambda S hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) := by rfl

theorem cocontactEnergyVF_eq_cocontactHamVF_add (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyVF S hn H = cocontactHamVF S hn H + H • S.reebEta hn := by
  rw [cocontactEnergyVF_def, cocontactHamVF_def, sub_add_cancel]

theorem cocontactEnergyVF_eq_sharp (H : C^∞⟮I, M; ℝ⟯) :
    cocontactEnergyVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebEtaDeriv S hn H • S.reebEta hn - reebTauDeriv S hn H • S.reebTau hn := by
  rw [cocontactEnergyVF_def, cocontactSharpLambda_def,
    SmoothForm.evalVectorField_mextDeriv_ofFunction,
    SmoothForm.evalVectorField_mextDeriv_ofFunction,
    ← reebEtaDeriv_eq_vectorFieldDerivation S hn,
    ← reebTauDeriv_eq_vectorFieldDerivation S hn]

@[simp, grind =] theorem cocontactEnergyVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    cocontactEnergyVF S hn H x = cocontactSharpLambdaAt S x (mvfderiv I H x) := by
  rw [cocontactEnergyVF_def, cocontactSharpLambda_apply,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

@[simp] theorem evalVectorField_tau_cocontactEnergyVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (cocontactEnergyVF S hn H) = 0 := by
  rw [cocontactEnergyVF_eq_cocontactHamVF_add, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_cocontactHamVF, zero_add,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_tau_reebEta, mul_zero]

@[simp] theorem evalVectorField_eta_cocontactEnergyVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.eta (cocontactEnergyVF S hn H) = 0 := by
  rw [cocontactEnergyVF_eq_cocontactHamVF_add, SmoothForm.evalVectorField_add_right,
    evalVectorField_eta_cocontactHamVF, SmoothForm.evalVectorField_smul_contMDiffMap_right,
    evalVectorField_eta_reebEta, mul_one, neg_add_cancel]

theorem interior_mextDeriv_eta_cocontactEnergyVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (cocontactEnergyVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [cocontactEnergyVF_eq_cocontactHamVF_add, map_add,
    interior_twoForm_mextDeriv_eta_smul S H (S.reebEta hn) (interior_mextDeriv_eta_reebEta S hn),
    add_zero, interior_mextDeriv_eta_cocontactHamVF]

theorem vectorFieldDerivation_cocontactEnergyVF (F H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactEnergyVF S hn H) F = cocontactAPBideriv S hn F H := by
  ext x; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, cocontactEnergyVF_apply,
    cocontactAPBideriv_apply, cocontactBivectorAt_eq_eval_sharpLambdaAt S hn]

@[simp] theorem vectorFieldDerivation_cocontactEnergyVF_self (H : C^∞⟮I, M; ℝ⟯) :
    vectorFieldDerivation (cocontactEnergyVF S hn H) H = 0 := by
  rw [vectorFieldDerivation_cocontactEnergyVF,
    (isAlternatingBiderivation_cocontactAPBideriv S hn).apply_self]

theorem cocontactEnergyVF_energy_conserved (H : C^∞⟮I, M; ℝ⟯) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (cocontactEnergyVF S hn H)) (t₀ t : ℝ) :
    H (γ t) = H (γ t₀) :=
  (hγ.isMIntegralCurveOn Set.univ).apply_eq_of_mvfderiv_apply_eq_zero isPreconnected_univ
    (fun u _ ↦ H.contMDiff.mdifferentiableAt (by simp))
    (fun u _ ↦ by
      have h0 := congrArg (· (γ u)) (vectorFieldDerivation_cocontactEnergyVF_self S hn H)
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply] at h0
      exact h0)
    (Set.mem_univ t₀) (Set.mem_univ t)

@[simp] theorem lieDeriv_cocontactEnergyVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyVF S hn H) S.tau = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau]
  have hi : S.tau.interior (cocontactEnergyVF S hn H) = 0 := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_tau_cocontactEnergyVF]; rfl
  rw [hi, map_zero]

theorem lieDeriv_cocontactEnergyVF_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyVF S hn H) S.eta =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) -
        reebEtaDeriv S hn H • S.eta - reebTauDeriv S hn H • S.tau := by
  rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, twoForm_interior_eq_interiorₗ,
    interior_mextDeriv_eta_cocontactEnergyVF]
  have hi : S.eta.interior (cocontactEnergyVF S hn H) = 0 := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_eta_cocontactEnergyVF]; rfl
  rw [hi, map_zero, add_zero]

theorem lieDeriv_cocontactEnergyVF_mextDeriv_eta (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyVF S hn H) (mextDerivₗ I 1 S.eta) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebEtaDeriv S hn H))).wedge S.eta -
        reebEtaDeriv S hn H • mextDerivₗ I 1 S.eta -
        (mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau := by
  have hdd : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction H)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction H)
  rw [← SmoothForm.mextDerivₗ_lieDeriv, lieDeriv_cocontactEnergyVF_eta, map_sub, map_sub,
    hdd, zero_sub, mextDerivₗ_smul_oneForm_add, mextDerivₗ_smul_oneForm_add,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).mp S.closed_tau, smul_zero, add_zero]
  abel

@[simp] theorem div_cocontactEnergyVF (H : C^∞⟮I, M; ℝ⟯) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (cocontactEnergyVF S hn H) =
      -((n : ℝ) • reebEtaDeriv S hn H) := by
  rw [cocontactEnergyVF_eq_cocontactHamVF_add, SmoothForm.div_add, div_cocontactHamVF,
    SmoothForm.div_smul_contMDiffMap, div_reebEta_eq_zero, mul_zero, zero_add,
    ← reebEtaDeriv_eq_vectorFieldDerivation S hn]
  ext x; simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lieDeriv_cocontactEnergyVF_cocontactSignedVolume (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (cocontactEnergyVF S hn H) (cocontactSignedVolume S) =
      (-((n : ℝ) • reebEtaDeriv S hn H)) • cocontactSignedVolume S := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_cocontactEnergyVF]

/-- Strict cocontact Hamiltonian vector field `ξ_H^{cc} = ♯^{cc}(dH) - R^τ(H) R^τ - H R^η`
(`\eqref{X-qcc-ham}`). -/
def strictCocontactHamVF : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun H :=
    S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
      reebTauDeriv S hn H • S.reebTau hn - H • S.reebEta hn
  map_add' H₁ H₂ := by
    rw [ofFunction_add, map_add, sharp_add, map_add, add_smul, add_smul]; abel
  map_smul' c H := by
    rw [ofFunction_smul, LinearMap.map_smul, sharp_smul, (reebTauDeriv S hn).map_smul,
      RingHom.id_apply, smul_assoc, smul_assoc, smul_sub, smul_sub]

theorem strictCocontactHamVF_def (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactHamVF S hn H =
      S.sharp hn (mextDerivₗ I 0 (SmoothForm.ofFunction H)) -
        reebTauDeriv S hn H • S.reebTau hn - H • S.reebEta hn := by rfl

theorem strictCocontactHamVF_eq_cocontactHamVF_add (H : C^∞⟮I, M; ℝ⟯) :
    strictCocontactHamVF S hn H =
      cocontactHamVF S hn H + reebEtaDeriv S hn H • S.reebEta hn := by
  rw [strictCocontactHamVF_def, cocontactHamVF_eq_sharp, add_smul]; abel

theorem cocontactHamVF_eq_strictCocontactHamVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    cocontactHamVF S hn H = strictCocontactHamVF S hn H := by
  rw [strictCocontactHamVF_eq_cocontactHamVF_add, hH, zero_smul, add_zero]

@[simp, grind =] theorem strictCocontactHamVF_apply (H : C^∞⟮I, M; ℝ⟯) (x : M) :
    strictCocontactHamVF S hn H x =
      S.sharpAt x (mvfderiv I H x) -
        mvfderiv I H x (S.reebTauAt x) • S.reebTauAt x - H x • S.reebEtaAt x := by
  rw [strictCocontactHamVF_def, ContMDiffSection.coe_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    Pi.sub_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, S.sharp_apply hn,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, reebTauDeriv_apply, S.reebTau_apply hn,
    S.reebEta_apply hn]

@[simp] theorem evalVectorField_tau_strictCocontactHamVF (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.evalVectorField S.tau (strictCocontactHamVF S hn H) = 0 := by
  rw [strictCocontactHamVF_eq_cocontactHamVF_add, SmoothForm.evalVectorField_add_right,
    evalVectorField_tau_cocontactHamVF, zero_add,
    SmoothForm.evalVectorField_smul_contMDiffMap_right, evalVectorField_tau_reebEta, mul_zero]

@[simp] theorem evalVectorField_eta_strictCocontactHamVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.evalVectorField S.eta (strictCocontactHamVF S hn H) = -H := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH, evalVectorField_eta_cocontactHamVF]

theorem interior_mextDeriv_eta_strictCocontactHamVF {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothTwoForm.interiorₗ (mextDerivₗ I 1 S.eta) (strictCocontactHamVF S hn H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) - reebTauDeriv S hn H • S.tau := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH, interior_mextDeriv_eta_cocontactHamVF,
    hH, zero_smul, sub_zero]

theorem vectorFieldDerivation_strictCocontactHamVF_self {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    vectorFieldDerivation (strictCocontactHamVF S hn H) H = 0 := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH,
    vectorFieldDerivation_cocontactHamVF_self, hH, zero_mul, neg_zero]

@[simp] theorem lieDeriv_strictCocontactHamVF_tau (H : C^∞⟮I, M; ℝ⟯) :
    SmoothForm.lieDeriv (strictCocontactHamVF S hn H) S.tau = 0 := by
  rw [strictCocontactHamVF_eq_cocontactHamVF_add, SmoothForm.lieDeriv_add_field,
    lieDeriv_cocontactHamVF_tau, zero_add,
    SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau,
    SmoothForm.interior_smul_contMDiffMap_field]
  have hi : S.tau.interior (S.reebEta hn) = 0 := by
    apply Subtype.ext; funext x; ext u
    rw [oneForm_interior_apply_zero, evalVectorField_tau_reebEta]; rfl
  rw [hi, smul_zero, map_zero]

theorem lieDeriv_strictCocontactHamVF_eta {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.lieDeriv (strictCocontactHamVF S hn H) S.eta = -reebTauDeriv S hn H • S.tau := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH, lieDeriv_cocontactHamVF_eta, hH, neg_zero,
    zero_smul, zero_sub, ← neg_smul_contMDiffMap]

theorem lieDeriv_strictCocontactHamVF_mextDeriv_eta {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.lieDeriv (strictCocontactHamVF S hn H) (mextDerivₗ I 1 S.eta) =
      -(mextDerivₗ I 0 (SmoothForm.ofFunction (reebTauDeriv S hn H))).wedge S.tau := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH, lieDeriv_cocontactHamVF_mextDeriv_eta,
    hH, ofFunction_zero, map_zero, LinearMap.map_zero₂, neg_zero, zero_smul, sub_zero,
    zero_sub]

theorem div_strictCocontactHamVF {H : C^∞⟮I, M; ℝ⟯} (hH : reebEtaDeriv S hn H = 0) :
    (cocontactSignedVolume S).div hn (cocontactSignedVolume_apply_ne_zero S)
        (strictCocontactHamVF S hn H) = 0 := by
  rw [← cocontactHamVF_eq_strictCocontactHamVF S hn hH, div_cocontactHamVF, hH, smul_zero,
    neg_zero]

theorem lieDeriv_strictCocontactHamVF_cocontactSignedVolume {H : C^∞⟮I, M; ℝ⟯}
    (hH : reebEtaDeriv S hn H = 0) :
    SmoothForm.lieDeriv (strictCocontactHamVF S hn H) (cocontactSignedVolume S) = 0 := by
  rw [SmoothForm.lieDeriv_eq_div_smul _ hn (cocontactSignedVolume_apply_ne_zero S),
    div_strictCocontactHamVF S hn hH, zero_smul]

end CocontactThreeVFs

end Papers.arxiv_2308_10336
end
