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

public import Papers.arxiv_2308_10336.CocontactManifolds

import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-! # Cocontact Diffeomorphisms and Vector Field Lie Algebras

Formalizes the diffeomorphism groups and vector field Lie algebras in Section 3.3 of
`arXiv:2308.10336`: weakly cocontact diffeomorphisms `Diff_{cc}` (`\eqref{Diff-cc}`),
coquantomorphisms / strict cocontact diffeomorphisms `Diff_{qcc}` (`\eqref{Diff-qcc}`), and
their Lie algebras `X_{cc}` (`\eqref{X-cc}`) and `X_{qcc}` (`\eqref{X-qcc}`). -/

public section
noncomputable section

namespace Papers.arxiv_2308_10336

open Bundle Filter Manifold Module TauCeti VectorField CocontactGeometry
open scoped ContDiff Manifold Topology

section CocontactDiffeosAndVFs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (S : CocontactStructure I M n)

/-- Weakly cocontact diffeomorphism (`\eqref{Diff-cc}`): `φ^* τ = τ` and
`φ^* η = -h_φ η - g_φ τ`. -/
def IsCocontactDiffeo (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  SmoothForm.mpullback φ φ.contMDiff S.tau = S.tau ∧
    ∃ h g : C^∞⟮I, M; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff S.eta = (-h) • S.eta - g • S.tau

@[simp, grind =] theorem isCocontactDiffeo_iff (φ : M ≃ₘ⟮I, I⟯ M) :
    IsCocontactDiffeo S φ ↔
      SmoothForm.mpullback φ φ.contMDiff S.tau = S.tau ∧
        ∃ h g : C^∞⟮I, M; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff S.eta =
          (-h) • S.eta - g • S.tau :=
  Iff.rfl

theorem isCocontactDiffeo_refl : IsCocontactDiffeo S (Diffeomorph.refl I M ∞) := by
  refine ⟨?_, -1, 0, ?_⟩
  · change SmoothForm.mpullback id contMDiff_id S.tau = S.tau
    rw [SmoothForm.mpullback_id, LinearMap.id_apply]
  · change SmoothForm.mpullback id contMDiff_id S.eta = _
    rw [SmoothForm.mpullback_id, LinearMap.id_apply, neg_neg, one_smul, zero_smul, sub_zero]

private lemma mpullback_smul_contMDiffMap {k : ℕ} (φ : M ≃ₘ⟮I, I⟯ M)
    (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    SmoothForm.mpullback φ φ.contMDiff (f • α) =
      (f.comp φ.toContMDiffMap) • SmoothForm.mpullback φ φ.contMDiff α := by
  apply Subtype.ext; funext x; ext v
  simp only [SmoothForm.mpullback_apply, SmoothForm.smul_contMDiffMap_apply,
    ContMDiffMap.comp_apply]
  rfl

private lemma smoothForm_add_apply {k : ℕ} (α β : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) : (α + β).1 x v = α.1 x v + β.1 x v := by
  rw [SmoothForm.add_toRoughForm]
  rfl

private lemma smoothForm_sub_apply {k : ℕ} (α β : SmoothForm I M ℝ k) (x : M)
    (v : Fin k → TangentSpace I x) : (α - β).1 x v = α.1 x v - β.1 x v := by
  change ((α + -β : SmoothForm I M ℝ k) : RoughForm I M ℝ k) x v = α.1 x v - β.1 x v
  rw [SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm]
  rfl

theorem IsCocontactDiffeo.trans {φ ψ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsCocontactDiffeo S φ) (hψ : IsCocontactDiffeo S ψ) :
    IsCocontactDiffeo S (φ.trans ψ) := by
  rcases hφ with ⟨hφτ, h₁, g₁, hφη⟩; rcases hψ with ⟨hψτ, h₂, g₂, hψη⟩
  refine ⟨?_, -(h₂.comp φ.toContMDiffMap * h₁),
    g₂.comp φ.toContMDiffMap - h₂.comp φ.toContMDiffMap * g₁, ?_⟩
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.tau = S.tau
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hψτ, hφτ]
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.eta = _
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hψη, map_sub, mpullback_smul_contMDiffMap φ,
      mpullback_smul_contMDiffMap φ, hφτ, hφη]
    apply Subtype.ext; funext x; ext v
    simp only [smoothForm_sub_apply, SmoothForm.smul_contMDiffMap_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_neg, ContMDiffMap.coe_mul, ContMDiffMap.comp_apply,
      Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, smul_eq_mul]
    ring

theorem IsCocontactDiffeo.factor_ne_zero [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    {φ : M ≃ₘ⟮I, I⟯ M} (hφτ : SmoothForm.mpullback φ φ.contMDiff S.tau = S.tau)
    {h g : C^∞⟮I, M; ℝ⟯}
    (hφη : SmoothForm.mpullback φ φ.contMDiff S.eta = (-h) • S.eta - g • S.tau) (x : M) :
    h x ≠ 0 := by
  intro hx
  let w : TangentSpace I x := mfderiv I I φ.symm (φ x) (S.reebEtaAt (φ x))
  have hcomp : mfderiv I I φ x w = S.reebEtaAt (φ x) := by
    have hc := mfderiv_comp (φ x) (φ.contMDiff.mdifferentiableAt (by simp))
      (φ.symm.contMDiff.mdifferentiableAt (by simp))
    have hcomp_id : mfderiv I I (φ ∘ φ.symm) (φ x) = ContinuousLinearMap.id ℝ _ := by
      have hid : (φ ∘ φ.symm : M → M) = id := funext φ.apply_symm_apply
      rw [hid, mfderiv_id]
    have hinv := congrArg (fun L ↦ L (S.reebEtaAt (φ x))) (hc.symm.trans hcomp_id)
    simp [w] at hinv ⊢
  have hτw : S.tau.1 x ![w] = 0 := by
    have h1 := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x ![w]) hφτ
    rw [SmoothForm.mpullback_apply] at h1
    have hv : (fun i : Fin 1 ↦ mfderiv I I φ x (![w] i)) = ![S.reebEtaAt (φ x)] := by
      ext i; fin_cases i; exact hcomp
    rw [hv, S.tau_reebEtaAt hn (φ x)] at h1; exact h1.symm
  have hηw := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 x ![w]) hφη
  rw [SmoothForm.mpullback_apply] at hηw
  have hv : (fun i : Fin 1 ↦ mfderiv I I φ x (![w] i)) = ![S.reebEtaAt (φ x)] := by
    ext i; fin_cases i; exact hcomp
  rw [hv, S.eta_reebEtaAt hn (φ x)] at hηw
  simp only [smoothForm_sub_apply, SmoothForm.smul_contMDiffMap_apply,
    ContMDiffMap.coe_neg, Pi.neg_apply, smul_eq_mul, hx, neg_zero, zero_mul, hτw, mul_zero,
    sub_zero] at hηw
  exact one_ne_zero hηw

theorem IsCocontactDiffeo.symm [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    {φ : M ≃ₘ⟮I, I⟯ M} (hφ : IsCocontactDiffeo S φ) : IsCocontactDiffeo S φ.symm := by
  rcases hφ with ⟨hφτ, h, g, hφη⟩
  have hne : ∀ y, h (φ.symm y) ≠ 0 :=
    fun y ↦ IsCocontactDiffeo.factor_ne_zero S hn hφτ hφη (φ.symm y)
  have hc : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ h (φ.symm y)) := h.contMDiff.comp φ.symm.contMDiff
  have hg : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g (φ.symm y)) := g.contMDiff.comp φ.symm.contMDiff
  let h' : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ (h (φ.symm y))⁻¹, hc.inv₀ hne⟩
  let g' : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ g (φ.symm y) * (h (φ.symm y))⁻¹, hg.mul (hc.inv₀ hne)⟩
  refine ⟨SmoothForm.mpullback_symm_eq_of_mpullback_eq hφτ, h', g', ?_⟩
  have hpb := (SmoothForm.mpullback_symm_eq_of_mpullback_eq hφη).symm
  rw [map_sub, mpullback_smul_contMDiffMap φ.symm,
    mpullback_smul_contMDiffMap φ.symm,
    SmoothForm.mpullback_symm_eq_of_mpullback_eq hφτ] at hpb
  apply Subtype.ext; funext y; ext v
  have hy := congrArg (fun α : SmoothForm I M ℝ 1 ↦ α.1 y v) hpb
  have hh' : h' y = (h (φ.symm y))⁻¹ := rfl
  have hg' : g' y = g (φ.symm y) * (h (φ.symm y))⁻¹ := rfl
  simp only [smoothForm_sub_apply, SmoothForm.smul_contMDiffMap_apply,
    ContMDiffMap.coe_neg, ContMDiffMap.comp_apply, Pi.neg_apply, smul_eq_mul] at hy ⊢
  rw [hh', hg']
  change _ = -(h (φ.symm y))⁻¹ * S.eta.1 y v - g (φ.symm y) * (h (φ.symm y))⁻¹ * S.tau.1 y v
  have hzero : h (φ.symm y) *
      ((SmoothForm.mpullback φ.symm φ.symm.contMDiff S.eta).1 y v -
        (-(h (φ.symm y))⁻¹ * S.eta.1 y v -
          g (φ.symm y) * (h (φ.symm y))⁻¹ * S.tau.1 y v)) = 0 := by
    have hy' : S.eta.1 y v =
        -h (φ.symm y) * (SmoothForm.mpullback φ.symm φ.symm.contMDiff S.eta).1 y v -
          g (φ.symm y) * S.tau.1 y v := by
      simpa using hy
    field_simp [hne y]
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (hne y))

/-- Strict cocontact diffeomorphism (coquantomorphism, `\eqref{Diff-qcc}`):
`φ^* τ = τ` and `φ^* η = η - g_φ τ`. -/
def IsStrictCocontactDiffeo (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  SmoothForm.mpullback φ φ.contMDiff S.tau = S.tau ∧
    ∃ g : C^∞⟮I, M; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff S.eta = S.eta - g • S.tau

@[simp, grind =] theorem isStrictCocontactDiffeo_iff (φ : M ≃ₘ⟮I, I⟯ M) :
    IsStrictCocontactDiffeo S φ ↔
      SmoothForm.mpullback φ φ.contMDiff S.tau = S.tau ∧
        ∃ g : C^∞⟮I, M; ℝ⟯, SmoothForm.mpullback φ φ.contMDiff S.eta = S.eta - g • S.tau :=
  Iff.rfl

theorem IsStrictCocontactDiffeo.isCocontactDiffeo {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsStrictCocontactDiffeo S φ) : IsCocontactDiffeo S φ :=
  ⟨hφ.1, -1, hφ.2.imp fun g hg ↦ by rwa [neg_neg, one_smul]⟩

theorem isStrictCocontactDiffeo_refl : IsStrictCocontactDiffeo S (Diffeomorph.refl I M ∞) :=
  ⟨by change SmoothForm.mpullback id contMDiff_id S.tau = S.tau
      rw [SmoothForm.mpullback_id, LinearMap.id_apply],
   0, by change SmoothForm.mpullback id contMDiff_id S.eta = S.eta - (0 : C^∞⟮I, M; ℝ⟯) • S.tau
         rw [SmoothForm.mpullback_id, LinearMap.id_apply, zero_smul, sub_zero]⟩

theorem IsStrictCocontactDiffeo.trans {φ ψ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsStrictCocontactDiffeo S φ) (hψ : IsStrictCocontactDiffeo S ψ) :
    IsStrictCocontactDiffeo S (φ.trans ψ) := by
  rcases hφ with ⟨hφτ, g₁, hφη⟩; rcases hψ with ⟨hψτ, g₂, hψη⟩
  refine ⟨?_, g₁ + g₂.comp φ.toContMDiffMap, ?_⟩
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.tau = S.tau
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hψτ, hφτ]
  · change SmoothForm.mpullback (ψ ∘ φ) (ψ.contMDiff.comp φ.contMDiff) S.eta = _
    rw [← SmoothForm.mpullback_mpullback (I' := I) (M' := M) φ ψ φ.contMDiff ψ.contMDiff,
      hψη, map_sub, mpullback_smul_contMDiffMap φ, hφτ, hφη]
    apply Subtype.ext; funext x; ext v
    simp only [smoothForm_sub_apply, SmoothForm.smul_contMDiffMap_apply,
      ContMDiffMap.coe_add, ContMDiffMap.comp_apply, Pi.add_apply, smul_eq_mul]
    ring

theorem IsStrictCocontactDiffeo.symm {φ : M ≃ₘ⟮I, I⟯ M}
    (hφ : IsStrictCocontactDiffeo S φ) : IsStrictCocontactDiffeo S φ.symm := by
  rcases hφ with ⟨hφτ, g, hφη⟩
  refine ⟨SmoothForm.mpullback_symm_eq_of_mpullback_eq hφτ, -g.comp φ.symm.toContMDiffMap, ?_⟩
  have hpb := (SmoothForm.mpullback_symm_eq_of_mpullback_eq hφη).symm
  rw [map_sub, mpullback_smul_contMDiffMap φ.symm,
    SmoothForm.mpullback_symm_eq_of_mpullback_eq hφτ] at hpb
  have hsub := eq_add_of_sub_eq hpb.symm
  rw [hsub]
  apply Subtype.ext; funext x; ext v
  simp only [smoothForm_sub_apply, smoothForm_add_apply,
    SmoothForm.smul_contMDiffMap_apply, ContMDiffMap.coe_neg, ContMDiffMap.comp_apply,
    Pi.neg_apply, smul_eq_mul]
  ring

/-- Weakly cocontact vector field (`\eqref{X-cc}`): `L_X τ = 0` and
`L_X η = -h_X η - g_X τ`. -/
def IsCocontactVF (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : Prop :=
  SmoothForm.lieDeriv X S.tau = 0 ∧
    ∃ h g : C^∞⟮I, M; ℝ⟯, SmoothForm.lieDeriv X S.eta = (-h) • S.eta - g • S.tau

@[simp, grind =] theorem isCocontactVF_iff (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    IsCocontactVF S X ↔ SmoothForm.lieDeriv X S.tau = 0 ∧
      ∃ h g : C^∞⟮I, M; ℝ⟯, SmoothForm.lieDeriv X S.eta = (-h) • S.eta - g • S.tau :=
  Iff.rfl

theorem isCocontactVF_zero : IsCocontactVF S 0 :=
  ⟨SmoothForm.lieDeriv_zero_field S.tau, 0, 0, by simp [SmoothForm.lieDeriv_zero_field]⟩

/-- Strict cocontact vector field (`\eqref{X-qcc}`): `L_X τ = 0` and `L_X η = -g_X τ`. -/
def IsStrictCocontactVF (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : Prop :=
  SmoothForm.lieDeriv X S.tau = 0 ∧
    ∃ g : C^∞⟮I, M; ℝ⟯, SmoothForm.lieDeriv X S.eta = -g • S.tau

@[simp, grind =] theorem isStrictCocontactVF_iff (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) :
    IsStrictCocontactVF S X ↔
      SmoothForm.lieDeriv X S.tau = 0 ∧
        ∃ g : C^∞⟮I, M; ℝ⟯, SmoothForm.lieDeriv X S.eta = -g • S.tau :=
  Iff.rfl

theorem IsStrictCocontactVF.isCocontactVF {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : IsStrictCocontactVF S X) : IsCocontactVF S X :=
  ⟨hX.1, 0, hX.2.imp fun g hg ↦ by
    rw [neg_zero, zero_smul, zero_sub, hg]
    apply Subtype.ext; funext x; ext v
    simp only [SmoothForm.neg_toRoughForm, SmoothForm.coe_smul_contMDiffMap,
      ContMDiffMap.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_mul]⟩

section LieAlgebras

variable [FiniteDimensional ℝ E]

theorem IsCocontactVF.mlieBracket {X Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (hX : IsCocontactVF S X) (hY : IsCocontactVF S Y) :
    IsCocontactVF S ((LieAlgebroid.tangent I M).bracket X Y) := by
  rcases hX with ⟨hXτ, h₁, g₁, hXη⟩; rcases hY with ⟨hYτ, h₂, g₂, hYη⟩
  refine ⟨by rw [← SmoothForm.lieDeriv_lieDeriv_sub, hXτ, hYτ, map_zero, map_zero, sub_self],
    vectorFieldDerivation X h₂ - vectorFieldDerivation Y h₁,
    vectorFieldDerivation X g₂ - vectorFieldDerivation Y g₁ - h₂ * g₁ + h₁ * g₂, ?_⟩
  rw [← SmoothForm.lieDeriv_lieDeriv_sub, hXη, hYη, map_sub, map_sub,
    SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.lieDeriv_smul_contMDiffMap,
    SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.lieDeriv_smul_contMDiffMap,
    map_neg, map_neg, hXτ, hYτ, smul_zero, smul_zero, zero_add, zero_add, hXη, hYη]
  apply Subtype.ext; funext x; ext v
  simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
    SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_neg, ContMDiffMap.coe_add,
    ContMDiffMap.coe_mul, Pi.add_apply, Pi.neg_apply, Pi.mul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  ring

/-- Lie subalgebra `X_{cc}` of weakly cocontact vector fields inside `NegLieBracket`. -/
def cocontactVectorFieldsLieSubalgebra :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I M).Sections) where
  carrier := {X | IsCocontactVF S
    ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X))}
  zero_mem' := by simpa using isCocontactVF_zero S
  add_mem' := fun {X Y} ⟨hXτ, h₁, g₁, hXη⟩ ⟨hYτ, h₂, g₂, hYη⟩ ↦
    ⟨by simp [map_add, SmoothForm.lieDeriv_add_field, hXτ, hYτ], h₁ + h₂, g₁ + g₂, by
      simp only [map_add, SmoothForm.lieDeriv_add_field, hXη, hYη, neg_add, add_smul]
      abel⟩
  smul_mem' := fun c {X} ⟨hXτ, h₁, g₁, hXη⟩ ↦
    ⟨by rw [LinearEquiv.map_smul, LinearMapClass.map_smul_of_tower,
          SmoothForm.lieDeriv_smul_field, hXτ, smul_zero],
      c • h₁, c • g₁, by
      rw [LinearEquiv.map_smul, LinearMapClass.map_smul_of_tower,
        SmoothForm.lieDeriv_smul_field, hXη]
      apply Subtype.ext; funext x; ext v
      simp only [sub_eq_add_neg, SmoothForm.smul_toRoughForm, SmoothForm.add_toRoughForm,
        SmoothForm.neg_toRoughForm, SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_neg,
        ContMDiffMap.coe_smul, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.neg_apply, smul_eq_mul]
      ring⟩
  lie_mem' := fun {X Y} hX hY ↦ by
    have hbr := hX.mlieBracket S hY
    change IsCocontactVF S
      ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ ⁅X, Y⁆))
    rw [NegLieBracket.equiv_lie, map_neg, LieAlgebroid.sectionsEquiv_lie]
    exact ⟨by rw [SmoothForm.lieDeriv_neg_field, hbr.1, neg_zero],
      hbr.2.elim fun h ⟨g, hη⟩ ↦ ⟨-h, -g, by
        rw [SmoothForm.lieDeriv_neg_field, hη]
        apply Subtype.ext; funext x; ext v
        simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
          SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_neg, Pi.add_apply, Pi.neg_apply,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring⟩⟩

@[simp] theorem mem_cocontactVectorFieldsLieSubalgebra
    (X : NegLieBracket (LieAlgebroid.tangent I M).Sections) :
    X ∈ cocontactVectorFieldsLieSubalgebra S ↔
      IsCocontactVF S ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X)) :=
  Iff.rfl

/-- Lie subalgebra `X_{qcc}` of strict cocontact vector fields inside `NegLieBracket`. -/
def strictCocontactVectorFieldsLieSubalgebra :
    LieSubalgebra ℝ (NegLieBracket (LieAlgebroid.tangent I M).Sections) where
  carrier := {X | IsStrictCocontactVF S
    ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X))}
  zero_mem' := ⟨by simp [SmoothForm.lieDeriv_zero_field], 0,
    by simp [SmoothForm.lieDeriv_zero_field]⟩
  add_mem' := fun {X Y} ⟨hXτ, g₁, hXη⟩ ⟨hYτ, g₂, hYη⟩ ↦
    ⟨by simp [map_add, SmoothForm.lieDeriv_add_field, hXτ, hYτ], g₁ + g₂, by
      simp only [map_add, SmoothForm.lieDeriv_add_field, hXη, hYη, neg_add, add_smul]⟩
  smul_mem' := fun c {X} ⟨hXτ, g₁, hXη⟩ ↦
    ⟨by rw [LinearEquiv.map_smul, LinearMapClass.map_smul_of_tower,
          SmoothForm.lieDeriv_smul_field, hXτ, smul_zero],
      c • g₁, by
      rw [LinearEquiv.map_smul, LinearMapClass.map_smul_of_tower,
        SmoothForm.lieDeriv_smul_field, hXη]
      apply Subtype.ext; funext x; ext v
      simp only [SmoothForm.smul_toRoughForm, SmoothForm.coe_smul_contMDiffMap,
        ContMDiffMap.coe_neg, ContMDiffMap.coe_smul, Pi.smul_apply, Pi.neg_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring⟩
  lie_mem' := fun {X Y} ⟨hXτ, g₁, hXη⟩ ⟨hYτ, g₂, hYη⟩ ↦ by
    refine ⟨?_,
      -(vectorFieldDerivation
          ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X)) g₂ -
        vectorFieldDerivation
          ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ Y)) g₁), ?_⟩
    · change SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).sectionsEquiv
        (NegLieBracket.equiv ℝ _ ⁅X, Y⁆)) S.tau = 0
      rw [NegLieBracket.equiv_lie, map_neg, SmoothForm.lieDeriv_neg_field,
        LieAlgebroid.sectionsEquiv_lie, ← SmoothForm.lieDeriv_lieDeriv_sub, hXτ, hYτ, map_zero,
        map_zero, sub_self, neg_zero]
    · change SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).sectionsEquiv
        (NegLieBracket.equiv ℝ _ ⁅X, Y⁆)) S.eta = _
      rw [NegLieBracket.equiv_lie, map_neg, SmoothForm.lieDeriv_neg_field,
        LieAlgebroid.sectionsEquiv_lie, ← SmoothForm.lieDeriv_lieDeriv_sub, hXη, hYη,
        SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.lieDeriv_smul_contMDiffMap,
        map_neg, map_neg, hXτ, hYτ, smul_zero, smul_zero, zero_add, zero_add]
      apply Subtype.ext; funext x; ext v
      simp only [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
        SmoothForm.coe_smul_contMDiffMap, ContMDiffMap.coe_neg, ContMDiffMap.coe_add,
        Pi.neg_apply, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, neg_neg,
        ContMDiffSection.vectorFieldDerivation_apply_apply, smul_eq_mul]
      ring

@[simp] theorem mem_strictCocontactVectorFieldsLieSubalgebra
    (X : NegLieBracket (LieAlgebroid.tangent I M).Sections) :
    X ∈ strictCocontactVectorFieldsLieSubalgebra S ↔
      IsStrictCocontactVF S
        ((LieAlgebroid.tangent I M).sectionsEquiv (NegLieBracket.equiv ℝ _ X)) :=
  Iff.rfl

end LieAlgebras

end CocontactDiffeosAndVFs

end Papers.arxiv_2308_10336
end
