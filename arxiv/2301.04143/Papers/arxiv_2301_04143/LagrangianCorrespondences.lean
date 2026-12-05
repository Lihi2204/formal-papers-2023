module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v1), https://arxiv.org/abs/2301.04143v1, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.PhaseSpaceAction
public import PaperLib.Geometry.Symplectic.LagrangianNeighborhood
public import PaperLib.Geometry.Symplectic.CoisotropicCorrespondence
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Correspondence
public import TauCeti.Geometry.Symplectic.Lagrangian.Composition.Transverse
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Composition
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Correspondence
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Symplectic.Manifold.TwistedProd
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Prod
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Lagrangian Submanifolds, Generating Functions, and Geometric Composition

Formalizes Section 3 of `arXiv:2301.04143v1` (`arXivV3.tex`,
lines 135-163) under standard Lean axioms: Lagrangian characterizations, `{p = 0}` and `{x = 0}`
in `T^* ℝ`, Weinstein adapted potentials, Type 1 generating functions and Hamiltonian flow
(`L_0 ↦ L_F`), and transverse geometric composition (`eq:lagcorrcomp`) without an extra
non-excess hypothesis.

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter Manifold Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2301_04143

section

local notation "IR" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)
local notation "TR" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "IR2" => ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ))
local notation "TR2" => TauCeti.CotangentBundle 𝓘(ℝ) ℝ × TauCeti.CotangentBundle 𝓘(ℝ) ℝ
local notation "ωR" => TauCeti.CotangentBundle.symplecticForm 𝓘(ℝ) ℝ

/-! ### 1. Lagrangian Submanifolds and Examples in `T^* ℝ` -/

section LagrangianSubmanifolds

private lemma two_mul_eq_iff_eq_div_two_and_even (a b : ℕ) : 2 * a = b ↔ a = b / 2 ∧ Even b :=
  ⟨fun h ↦ ⟨by omega, ⟨a, by omega⟩⟩, fun ⟨_, hb⟩ ↦ by rw [even_iff_two_dvd] at hb; omega⟩

section Characterizations

variable {E H M EL HL L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {J : ModelWithCorners ℝ EL HL} [TopologicalSpace L] [ChartedSpace HL L] [IsManifold J ∞ L]
  {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {i : L → M}

/-- **Lagrangian immersion characterization (`arXivV3.tex:136`)**: `i^* σ = 0` and
`dim L = dim M / 2` with `dim M` even. -/
theorem isLagrangianImmersion_iff_mpullback_eq_zero_and_finrank
    (hi : Manifold.IsImmersion J I ∞ i) :
    hσ.IsLagrangianImmersion J i ↔ TauCeti.SmoothForm.mpullback i hi.contMDiff σ = 0 ∧
      finrank ℝ EL = finrank ℝ E / 2 ∧ Even (finrank ℝ E) :=
  (hσ.isLagrangianImmersion_iff_mpullback_eq_zero hi).trans
    (and_congr_right fun _ ↦ two_mul_eq_iff_eq_div_two_and_even _ _)

/-- Pointwise Lagrangian immersion characterization (`σ(di v₁, di v₂) = 0`). -/
theorem isLagrangianImmersion_iff_eval₂_eq_zero_and_finrank (hi : Manifold.IsImmersion J I ∞ i) :
    hσ.IsLagrangianImmersion J i ↔
      (∀ x (v₁ v₂ : TangentSpace J x),
        TauCeti.SmoothBundleForm.eval₂ σ (i x) (mfderiv J I i x v₁) (mfderiv J I i x v₂) = 0) ∧
        finrank ℝ EL = finrank ℝ E / 2 ∧ Even (finrank ℝ E) := by
  rw [isLagrangianImmersion_iff_mpullback_eq_zero_and_finrank hσ hi,
    ← hσ.isIsotropicMap_iff_mpullback_eq_zero hi.contMDiff, hσ.isIsotropicMap_iff]

/-- **Lagrangian embedding characterization (`arXivV3.tex:136`)** on nonempty `L`. -/
theorem isLagrangianEmbedding_iff_mpullback_eq_zero_and_finrank [Nonempty L]
    (hi : Manifold.IsSmoothEmbedding J I ∞ i) :
    hσ.IsLagrangianEmbedding J i ↔ TauCeti.SmoothForm.mpullback i hi.contMDiff σ = 0 ∧
      finrank ℝ EL = finrank ℝ E / 2 ∧ Even (finrank ℝ E) := by
  rw [hσ.isLagrangianEmbedding_iff_isIsotropicMap_and_finrank hi,
    hσ.isIsotropicMap_iff_mpullback_eq_zero hi.contMDiff, two_mul_eq_iff_eq_div_two_and_even]

end Characterizations

/-- The zero-momentum submanifold `{p = 0}` in `T^* ℝ` (`arXivV3.tex:136`). -/
def realZeroSection (x : ℝ) : TR :=
  Bundle.zeroSection (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ) x

/-- Defining equation for `realZeroSection`. -/
theorem realZeroSection_def : realZeroSection =
    Bundle.zeroSection (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ) := (rfl)

/-- Evaluation of `realZeroSection` at `x`. -/
@[simp] theorem realZeroSection_apply (x : ℝ) :
    realZeroSection x = TotalSpace.mk' (ℝ →L[ℝ] ℝ) x 0 := (rfl)

/-- The base projection of `realZeroSection x` is `x`. -/
theorem realZeroSection_proj (x : ℝ) : (realZeroSection x).proj = x := (rfl)

/-- The covector of `realZeroSection x` vanishes on every tangent vector. -/
@[simp] theorem realZeroSection_snd_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) :
    (realZeroSection x).2 v = 0 := (rfl)

/-- `{p = 0}` is a smooth embedding into `T^* ℝ`. -/
theorem isSmoothEmbedding_realZeroSection : Manifold.IsSmoothEmbedding 𝓘(ℝ) IR ∞ realZeroSection :=
  (contMDiff_zeroSection ℝ (IB := 𝓘(ℝ)) (F := ℝ →L[ℝ] ℝ)
    (E := fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ)).isSmoothEmbedding_of_leftInverse (by simp)
    (contMDiff_proj _) (fun _ ↦ rfl)

/-- **The submanifold `{p = 0}` is Lagrangian in `T^* ℝ` (`arXivV3.tex:136`)**. -/
theorem isLagrangianEmbedding_realZeroSection :
    (TauCeti.CotangentBundle.isSymplectic_symplecticForm
      (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ) realZeroSection :=
  (TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    isSmoothEmbedding_realZeroSection).mpr TauCeti.CotangentBundle.isLagrangianMap_zeroSection

/-- The zero-position fiber `{x = 0}` in `T^* ℝ` (`arXivV3.tex:136`). -/
def realZeroFiber (p : ℝ) : TR := TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ)
  (p • (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ))

/-- Defining equation for `realZeroFiber`. -/
theorem realZeroFiber_def : realZeroFiber = fun p : ℝ ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (0 : ℝ)
    (p • (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ)) := (rfl)

/-- Evaluation of `realZeroFiber` at `p`. -/
@[simp] theorem realZeroFiber_apply (p : ℝ) : realZeroFiber p = TotalSpace.mk' (ℝ →L[ℝ] ℝ)
    (0 : ℝ) (p • (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ)) := (rfl)

/-- The base projection of `realZeroFiber p` is `0`. -/
theorem realZeroFiber_proj (p : ℝ) : (realZeroFiber p).proj = 0 := (rfl)

/-- The covector of `realZeroFiber p` evaluates on `v` as `p * v`. -/
@[simp] theorem realZeroFiber_snd_apply (p : ℝ) (v : TangentSpace 𝓘(ℝ) (0 : ℝ)) :
    (realZeroFiber p).2 v = p • v := (rfl)

private lemma contMDiff_realZeroFiber : ContMDiff 𝓘(ℝ) IR ∞ realZeroFiber := by
  intro p; refine contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_const, ?_⟩; rw [realZeroFiber_proj]
  let e := trivializationAt (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ) (0 : ℝ)
  have h0 : (0 : ℝ) ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ 0
  have hlin : (fun x : ℝ ↦ (e (realZeroFiber x)).2) = fun x : ℝ ↦ x • e.continuousLinearMapAt ℝ
      (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ) := by
    funext x
    rw [realZeroFiber_apply]
    exact (e.continuousLinearMapAt_apply_of_mem (R := ℝ) h0
      (x • (ContinuousLinearMap.id ℝ ℝ : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] ℝ))).symm.trans
      (map_smul (e.continuousLinearMapAt ℝ (0 : ℝ)) x _)
  rw [hlin]; exact (contMDiff_id.smul contMDiff_const) p

private lemma contMDiff_cotangentEvalOne : ContMDiff IR 𝓘(ℝ) ∞ (fun z : TR ↦ z.2 (1 : ℝ)) := by
  intro z₀; rw [contMDiffAt_iff]
  let L : ℝ × (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have heq : (fun z : TR ↦ z.2 (1 : ℝ)) = fun z ↦ L (extChartAt IR z₀ z) := funext fun z ↦ by
    rw [TauCeti.CotangentBundle.extChartAt_apply]; simp [L, TangentBundle.symmL_model_space]; rfl
  have hfun : (fun w : ℝ × (ℝ →L[ℝ] ℝ) ↦ ((extChartAt IR z₀).symm w).2 (1 : ℝ)) = L :=
    funext fun w ↦ by
      rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]; simp [L]; rfl
  refine ⟨heq ▸ L.continuous.continuousAt.comp (continuousAt_extChartAt (I := IR) z₀), ?_⟩
  change ContDiffWithinAt ℝ ∞ ((fun z : TR ↦ z.2 (1 : ℝ)) ∘ (extChartAt IR z₀).symm) _ _
  simp only [Function.comp_def, hfun]; exact L.contDiff.contDiffWithinAt

/-- `{x = 0}` is a smooth embedding into `T^* ℝ`, with smooth left inverse `z ↦ z.2 1`. -/
theorem isSmoothEmbedding_realZeroFiber : Manifold.IsSmoothEmbedding 𝓘(ℝ) IR ∞ realZeroFiber :=
  contMDiff_realZeroFiber.isSmoothEmbedding_of_leftInverse (by simp)
    (contMDiff_cotangentEvalOne.of_le (by simp)) (g := fun z ↦ z.2 (1 : ℝ)) fun p ↦ by
    change (p • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = p; simp

/-- **The submanifold `{x = 0}` is Lagrangian in `T^* ℝ` (`arXivV3.tex:136`)**. -/
theorem isLagrangianEmbedding_realZeroFiber :
    (TauCeti.CotangentBundle.isSymplectic_symplecticForm
      (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.IsLagrangianEmbedding 𝓘(ℝ) realZeroFiber := by
  refine (TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding
    isSmoothEmbedding_realZeroFiber).mpr ?_
  rw [TauCeti.SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall]; intro p
  have hd : mfderiv IR 𝓘(ℝ) (TotalSpace.proj : TR → ℝ) (realZeroFiber p) ∘L
      mfderiv 𝓘(ℝ) IR realZeroFiber p = 0 := by
    rw [← mfderiv_comp p ((contMDiff_proj (n := ∞) _).mdifferentiableAt (by simp))
      ((contMDiff_realZeroFiber p).mdifferentiableAt (by simp)),
      show TotalSpace.proj ∘ realZeroFiber = fun _ : ℝ ↦ (0 : ℝ) from funext realZeroFiber_proj,
      mfderiv_const]; rfl
  have hfr : finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ) IR realZeroFiber p).toLinearMap) = 1 :=
    (LinearMap.finrank_range_of_inj
      (isSmoothEmbedding_realZeroFiber.isImmersion.mfderiv_injective (by simp) p)).trans
      (finrank_self ℝ)
  have hker := TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj (realZeroFiber p)
  have h2 := hker.two_mul_finrank
  change 2 * finrank ℝ _ = finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) at h2
  rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, finrank_self] at h2
  rw [show LinearMap.range (mfderiv 𝓘(ℝ) IR realZeroFiber p).toLinearMap =
    LinearMap.ker (mfderiv IR 𝓘(ℝ) (TotalSpace.proj : TR → ℝ) (realZeroFiber p)).toLinearMap from
      Submodule.eq_of_le_of_finrank_eq (fun _ ⟨v, hv⟩ ↦ hv ▸ DFunLike.congr_fun hd v)
        (by omega)]
  exact hker

end LagrangianSubmanifolds

/-! ### 2. Weinstein Neighborhood and Adapted Symplectic Potentials -/

section AdaptedPotentials

/-- **Weinstein neighborhood & adapted potential (`arXivV3.tex:138-143`, `eq:sympPotLagneigh`)**.
-/
theorem exists_partialDiffeomorph_and_adapted_symplecticPotential_of_immersion
    {E H M EL HL L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
    [FiniteDimensional ℝ EL] [TopologicalSpace HL] {J : ModelWithCorners ℝ EL HL}
    [J.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L] [IsManifold J ∞ L]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) {i : L → M}
    (hL : hσ.isNondegenerate.IsLagrangianImmersion J i) (x₀ : L) :
    ∃ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) I (TauCeti.CotangentBundle J L) M ∞)
      (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : TauCeti.SmoothForm I U ℝ 1),
      U.1 = Φ.target ∧ TotalSpace.mk' (EL →L[ℝ] ℝ) x₀ 0 ∈ Φ.source ∧
      (∀ᶠ x in 𝓝 x₀, TotalSpace.mk' (EL →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
        Φ (TotalSpace.mk' (EL →L[ℝ] ℝ) x 0) = i x) ∧
      (∀ z ∈ Φ.source, TauCeti.mpullback (J.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) I Φ σ.1 z =
        (TauCeti.CotangentBundle.symplecticForm J L).1 z) ∧
      TauCeti.mextDerivₗ I 1 θ =
        TauCeti.SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val σ ∧
      θ.1 ⟨i x₀, hx₀⟩ = 0 ∧ ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.1 ⟨i x, hx⟩ = 0 := by
  obtain ⟨Φ, U, hx₀, θ, hU, hz₀, hfix, hpb, hdθ, hθ₀, hvan⟩ :=
    SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_and_adapted_symplecticPotential hσ
      hL.isImmersion.contMDiff hL.isLagrangianMap (hL.isImmersion.mfderiv_injective (by simp) x₀)
  exact ⟨Φ, U, hx₀, θ, hU, hz₀, hfix, hpb, hdθ, hθ₀, hfix.mono fun x ⟨hs, he⟩ ↦ hvan x hs he⟩

/-- Global adapted potential `-λ` on `T^* ℝ`, satisfying `d(-λ) = ω` and vanishing on `{p = 0}`. -/
def realCotangentAdaptedPotential : TauCeti.SmoothForm IR TR ℝ 1 :=
  -TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ

/-- Defining equation for `realCotangentAdaptedPotential`. -/
theorem realCotangentAdaptedPotential_def :
    realCotangentAdaptedPotential = -TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ := (rfl)

/-- `d(-λ) = ω` on `T^* ℝ`. -/
theorem mextDerivₗ_realCotangentAdaptedPotential :
    TauCeti.mextDerivₗ IR 1 realCotangentAdaptedPotential = ωR := by
  rw [realCotangentAdaptedPotential_def, map_neg,
    ← TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]

/-- `-λ` vanishes everywhere along `{p = 0}`. -/
theorem realCotangentAdaptedPotential_realZeroSection (x : ℝ) :
    realCotangentAdaptedPotential.1 (realZeroSection x) = 0 :=
  (SymplecticGeometry.cotangentBundle_real_zeroSection_witness x).2.2.2.2.2 x

/-- Adapted potential `θ_{L_0} = pr₁^* λ₁ - pr₂^* λ₂` (`arXivV3.tex:149`). -/
def type1AdaptedPotential : TauCeti.SmoothForm IR2 TR2 ℝ 1 :=
  TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
      (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ) -
    TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
      (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ)

/-- Defining equation for `type1AdaptedPotential`. -/
theorem type1AdaptedPotential_def : type1AdaptedPotential =
    TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
        (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ) -
      TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
        (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ) := (rfl)

/-- `d θ_{L_0} = pr₂^* ω₂ - pr₁^* ω₁ = -(ω₁ ⊖ ω₂)` (`arXivV3.tex:147`). -/
theorem mextDerivₗ_type1AdaptedPotential :
    TauCeti.mextDerivₗ IR2 1 type1AdaptedPotential =
      -(TauCeti.SmoothTwoForm.twistedProd ωR ωR) := by
  have h := TauCeti.CotangentBundle.twistedProd_symplecticForm 𝓘(ℝ) ℝ 𝓘(ℝ) ℝ
  rw [← type1AdaptedPotential_def] at h; rw [h, neg_neg]

end AdaptedPotentials

/-! ### 3. Type 1 Generating Functions and Hamiltonian Flow (`L_0 ↦ L_F`) -/

section Type1GeneratingFunction

/-- Parametrization of `L_0 = {p = p₂ = 0}` in `T^* ℝ × T^* ℝ` (`arXivV3.tex:145`). -/
def zeroMomentumLocusParam (q : ℝ × ℝ) : TR2 := (realZeroSection q.1, realZeroSection q.2)

/-- Defining equation for `zeroMomentumLocusParam`. -/
theorem zeroMomentumLocusParam_def :
    zeroMomentumLocusParam = fun q : ℝ × ℝ ↦ (realZeroSection q.1, realZeroSection q.2) := (rfl)

/-- Evaluation of `zeroMomentumLocusParam` at `(x, x₂)`. -/
@[simp] theorem zeroMomentumLocusParam_apply (x x₂ : ℝ) :
    zeroMomentumLocusParam (x, x₂) = (realZeroSection x, realZeroSection x₂) := (rfl)

private lemma mvfderiv_real_apply_one (f : ℝ → ℝ) (x : ℝ) :
    mvfderiv 𝓘(ℝ) f x (1 : TangentSpace 𝓘(ℝ) x) = deriv f x := by
  rw [TauCeti.mvfderiv_eq_fderiv_apply]; rfl

private lemma contMDiff_prod_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ F :=
  contMDiff_iff.2 ⟨hF.continuous, fun _ _ ↦ hF.contDiffOn⟩

private lemma cotangentReal_eq_of_snd_one {a b : TR} (hp : a.proj = b.proj)
    (h : a.2 (1 : ℝ) = b.2 (1 : ℝ)) : a = b :=
  TauCeti.CotangentBundle.ext hp fun v ↦ by
    let φ : ℝ →L[ℝ] ℝ := a.2; let ψ : ℝ →L[ℝ] ℝ := b.2; let r : ℝ := v
    exact ((congrArg φ (mul_one r).symm).trans (map_smul φ r 1)).trans
      ((congrArg (r • ·) h).trans (((congrArg ψ (mul_one r).symm).trans (map_smul ψ r 1)).symm))

/-- First-component momentum `p = ∂F/∂x` of `generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F`. -/
theorem generatingCorrespondence_real_fst_snd_one (F : ℝ × ℝ → ℝ) (x x₂ : ℝ) :
    (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂)).1.2 (1 : ℝ) =
      deriv (fun u ↦ F (u, x₂)) x := by
  rw [TauCeti.CotangentBundle.generatingCorrespondence_apply]
  exact (DFunLike.congr_fun (TauCeti.CotangentBundle.generatingSource_snd
    (I := 𝓘(ℝ)) (S := F) (x, x₂)) (1 : ℝ)).trans (mvfderiv_real_apply_one _ x)

/-- Second-component momentum `p₂ = -∂F/∂x₂` of `generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F`. -/
theorem generatingCorrespondence_real_snd_snd_one (F : ℝ × ℝ → ℝ) (x x₂ : ℝ) :
    (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂)).2.2 (1 : ℝ) =
      -deriv (fun v ↦ F (x, v)) x₂ := by
  rw [TauCeti.CotangentBundle.generatingCorrespondence_apply]
  exact (DFunLike.congr_fun (TauCeti.CotangentBundle.generatingTarget_snd
    (J := 𝓘(ℝ)) (S := F) (x, x₂)) (1 : ℝ)).trans ((neg_apply
      (mvfderiv 𝓘(ℝ) (fun v ↦ F (x, v)) x₂) (1 : ℝ)).trans
      (congrArg Neg.neg (mvfderiv_real_apply_one _ x₂)))

/-- `zeroMomentumLocusParam` coincides with `generatingCorrespondence` for `F = 0`. -/
theorem zeroMomentumLocusParam_eq_generatingCorrespondence_zero :
    zeroMomentumLocusParam =
      TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) (0 : ℝ × ℝ → ℝ) := by
  funext ⟨x, x₂⟩
  rw [zeroMomentumLocusParam_apply, TauCeti.CotangentBundle.generatingCorrespondence_apply]
  refine Prod.ext
    (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingSource
      (I := 𝓘(ℝ)) (S := (0 : ℝ × ℝ → ℝ)) (x, x₂)).symm ?_)
    (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingTarget
      (J := 𝓘(ℝ)) (S := (0 : ℝ × ℝ → ℝ)) (x, x₂)).symm ?_)
  · have hz : deriv (fun u ↦ (0 : ℝ × ℝ → ℝ) (u, x₂)) x = 0 := by simp
    exact (realZeroSection_snd_apply x (1 : ℝ)).trans
      ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingSource_snd
        (I := 𝓘(ℝ)) (S := (0 : ℝ × ℝ → ℝ)) (x, x₂)) (1 : ℝ)).trans
        ((mvfderiv_real_apply_one _ x).trans hz)).symm
  · have hz : deriv (fun v ↦ (0 : ℝ × ℝ → ℝ) (x, v)) x₂ = 0 := by simp
    exact (realZeroSection_snd_apply x₂ (1 : ℝ)).trans
      ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingTarget_snd
        (J := 𝓘(ℝ)) (S := (0 : ℝ × ℝ → ℝ)) (x, x₂)) (1 : ℝ)).trans
        (Eq.trans rfl ((congrArg Neg.neg ((mvfderiv_real_apply_one _ x₂).trans hz)).trans
          neg_zero))).symm

/-- `θ_{L_0}` vanishes everywhere along `L_0`. -/
theorem type1AdaptedPotential_zeroMomentumLocusParam (q : ℝ × ℝ) :
    type1AdaptedPotential.1 (zeroMomentumLocusParam q) = 0 := by
  ext v; simp only [type1AdaptedPotential_def, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_apply,
    TauCeti.CotangentBundle.liouvilleForm_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  exact sub_eq_zero.mpr rfl

/-- `L_0 = {p = p₂ = 0}` is a Lagrangian embedding for `ω₁ ⊖ ω₂`. -/
theorem isLagrangianEmbedding_zeroMomentumLocusParam :
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.twistedProd
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate).IsLagrangianEmbedding
      (𝓘(ℝ).prod 𝓘(ℝ)) zeroMomentumLocusParam := by
  rw [zeroMomentumLocusParam_eq_generatingCorrespondence_zero]
  exact TauCeti.CotangentBundle.isLagrangianEmbedding_generatingCorrespondence
    (contMDiff_const (n := ∞))

/-- `L_0 = {p = p₂ = 0}` is Lagrangian for `pr₂^* ω₂ - pr₁^* ω₁` (`arXivV3.tex:145-147`). -/
theorem isLagrangianEmbedding_neg_zeroMomentumLocusParam :
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.twistedProd
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate).neg.IsLagrangianEmbedding
      (𝓘(ℝ).prod 𝓘(ℝ)) zeroMomentumLocusParam :=
  (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_iff _).mpr
    isLagrangianEmbedding_zeroMomentumLocusParam

/-- Characterization of `L_F` by `p = ∂F/∂x` and `p₂ = -∂F/∂x₂` (`eq:type1cantransf`). -/
theorem mem_range_generatingCorrespondence_iff (F : ℝ × ℝ → ℝ) (z : TR2) :
    z ∈ Set.range (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F) ↔
      z.1.2 (1 : ℝ) = deriv (fun u ↦ F (u, z.2.proj)) z.1.proj ∧
        z.2.2 (1 : ℝ) = -deriv (fun v ↦ F (z.1.proj, v)) z.2.proj := by
  refine ⟨fun ⟨⟨x, x₂⟩, h⟩ ↦ ?_, fun ⟨hp₁, hp₂⟩ ↦ ⟨(z.1.proj, z.2.proj), ?_⟩⟩
  · subst h
    simp [TauCeti.CotangentBundle.proj_generatingSource,
      TauCeti.CotangentBundle.proj_generatingTarget,
      generatingCorrespondence_real_fst_snd_one,
      generatingCorrespondence_real_snd_snd_one]
  · rw [TauCeti.CotangentBundle.generatingCorrespondence_apply]
    refine Prod.ext
      (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingSource
        (I := 𝓘(ℝ)) (S := F) (z.1.proj, z.2.proj))
        ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingSource_snd
          (I := 𝓘(ℝ)) (S := F) (z.1.proj, z.2.proj)) (1 : ℝ)).trans
          ((mvfderiv_real_apply_one _ z.1.proj).trans hp₁.symm)))
      (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingTarget
        (J := 𝓘(ℝ)) (S := F) (z.1.proj, z.2.proj))
        ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingTarget_snd
          (J := 𝓘(ℝ)) (S := F) (z.1.proj, z.2.proj)) (1 : ℝ)).trans
          (Eq.trans rfl ((congrArg Neg.neg (mvfderiv_real_apply_one _ z.2.proj)).trans hp₂.symm))))

/-- For ANY smooth `F : ℝ × ℝ → ℝ` (no Hessian invertibility needed), `L_F` is Lagrangian for
`pr₂^* ω₂ - pr₁^* ω₁` (`arXivV3.tex:150`). -/
theorem isLagrangianEmbedding_generatingCorrespondence_real {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.twistedProd
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate).neg.IsLagrangianEmbedding
      (𝓘(ℝ).prod 𝓘(ℝ)) (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F) :=
  (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_iff _).mpr
    (TauCeti.CotangentBundle.isLagrangianEmbedding_generatingCorrespondence
      (contMDiff_prod_of_contDiff hF))

/-- Exactness of `L_F` with primitive `F` relative to `type1AdaptedPotential`. -/
theorem isExactLagrangianMap_generatingCorrespondence_real {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) :
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.twistedProd
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate).IsExactLagrangianMap
      (𝓘(ℝ).prod 𝓘(ℝ)) type1AdaptedPotential
      (TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F) F :=
  TauCeti.CotangentBundle.isExactLagrangianMap_generatingCorrespondence
    (contMDiff_prod_of_contDiff hF)

/-- Lift of `F : ℝ × ℝ → ℝ` along base projections to a Hamiltonian on `T^* ℝ × T^* ℝ`. -/
def type1LiftHamiltonian (F : ℝ × ℝ → ℝ) (z : TR2) : ℝ := F (z.1.proj, z.2.proj)

/-- Defining equation for `type1LiftHamiltonian`. -/
theorem type1LiftHamiltonian_def (F : ℝ × ℝ → ℝ) :
    type1LiftHamiltonian F = fun z ↦ F (z.1.proj, z.2.proj) := (rfl)

/-- Evaluation of `type1LiftHamiltonian`. -/
@[simp] theorem type1LiftHamiltonian_apply (F : ℝ × ℝ → ℝ) (z : TR2) :
    type1LiftHamiltonian F z = F (z.1.proj, z.2.proj) := (rfl)

/-- Smoothness of `type1LiftHamiltonian F` when `F` is smooth. -/
theorem contMDiff_type1LiftHamiltonian {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff IR2 𝓘(ℝ) ∞ (type1LiftHamiltonian F) :=
  (contMDiff_prod_of_contDiff hF).comp
    (((contMDiff_proj _).comp contMDiff_fst).prodMk ((contMDiff_proj _).comp contMDiff_snd))

private def type1HamiltonianFlowMap (F : ℝ × ℝ → ℝ) (t : ℝ) (z : TR2) : TR2 :=
  (TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.1.proj
      (z.1.2 + t • mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj),
    TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj
      (z.2.2 - t • mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj))

private lemma contMDiffAt_cotangentAdd {p : TR2 → ℝ} (hp : ContMDiff IR2 𝓘(ℝ) ∞ p)
    {a b : (z : TR2) → TangentSpace 𝓘(ℝ) (p z) →L[ℝ] ℝ} {f g : TR2 → TR}
    (hf : ContMDiff IR2 IR ∞ f) (hg : ContMDiff IR2 IR ∞ g)
    (hfeq : ∀ z, f z = TotalSpace.mk' (ℝ →L[ℝ] ℝ) (p z) (a z))
    (hgeq : ∀ z, g z = TotalSpace.mk' (ℝ →L[ℝ] ℝ) (p z) (b z)) (t : ℝ) (z₀ : TR2) :
    ContMDiffAt IR2 IR ∞
      (fun z ↦ (TotalSpace.mk' (ℝ →L[ℝ] ℝ) (p z) (a z + t • b z) : TR)) z₀ := by
  refine contMDiffAt_totalSpace_iff.2 ⟨hp z₀, ?_⟩
  let e := trivializationAt (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ) (p z₀)
  have hz : p z₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hsm := (contDiff_id.const_smul t).contMDiff.contMDiffAt.comp z₀
    (contMDiffAt_totalSpace_iff.1 (hg z₀)).2
  refine ((contMDiffAt_totalSpace_iff.1 (hf z₀)).2.add hsm).congr_of_eventuallyEq ?_
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hz)]
    with z hzb
  dsimp only [Pi.add_apply, Function.comp_def]
  rw [congrArg TotalSpace.proj (hfeq z₀), congrArg TotalSpace.proj (hgeq z₀), hfeq z, hgeq z,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb,
    ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hzb, map_add, map_smul]; rfl

private lemma contMDiff_type1HamiltonianFlowMap {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    ContMDiff IR2 IR2 ∞ (type1HamiltonianFlowMap F t) := by
  have hS := contMDiff_prod_of_contDiff hF
  have hbase : ContMDiff IR2 (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : TR2 ↦ (z.1.proj, z.2.proj)) :=
    ((contMDiff_proj _).comp contMDiff_fst).prodMk ((contMDiff_proj _).comp contMDiff_snd)
  have hs_eq : ∀ z : TR2, TauCeti.CotangentBundle.generatingSource 𝓘(ℝ) F (z.1.proj, z.2.proj) =
      TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.1.proj
        (mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj) := fun z ↦
    TauCeti.CotangentBundle.ext (TauCeti.CotangentBundle.proj_generatingSource
      (I := 𝓘(ℝ)) (S := F) _) fun v ↦ DFunLike.congr_fun
      (TauCeti.CotangentBundle.generatingSource_snd (I := 𝓘(ℝ)) (S := F) _) v
  have ht_eq : ∀ z : TR2, TauCeti.CotangentBundle.generatingTarget 𝓘(ℝ) F (z.1.proj, z.2.proj) =
      TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj
        (-mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj) := fun z ↦
    TauCeti.CotangentBundle.ext (TauCeti.CotangentBundle.proj_generatingTarget
      (J := 𝓘(ℝ)) (S := F) _) fun v ↦ DFunLike.congr_fun
      (TauCeti.CotangentBundle.generatingTarget_snd (J := 𝓘(ℝ)) (S := F) _) v
  have hsub : (fun z : TR2 ↦ (TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj
        (z.2.2 - t • mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj) : TR)) = fun z ↦
      (TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj
        (z.2.2 + t • (-mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj)) : TR) :=
    funext fun z ↦ congrArg (fun ξ : TangentSpace 𝓘(ℝ) z.2.proj →L[ℝ] ℝ ↦
      (TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj ξ : TR)) (by rw [sub_eq_add_neg, ← smul_neg])
  refine ContMDiff.prodMk
    (contMDiffAt_cotangentAdd hbase.fst (contMDiff_fst (n := ∞) (I := IR) (J := IR))
      ((TauCeti.CotangentBundle.contMDiff_generatingSource hS).comp hbase) (fun _ ↦ rfl) hs_eq t)
    (hsub ▸ contMDiffAt_cotangentAdd hbase.snd (contMDiff_snd (n := ∞) (I := IR) (J := IR))
      ((TauCeti.CotangentBundle.contMDiff_generatingTarget hS).comp hbase)
      (fun _ ↦ rfl) ht_eq t)

private lemma type1HamiltonianFlowMap_comp (F : ℝ × ℝ → ℝ) (s t : ℝ) (z : TR2) :
    type1HamiltonianFlowMap F s (type1HamiltonianFlowMap F t z) =
      type1HamiltonianFlowMap F (t + s) z := by
  dsimp only [type1HamiltonianFlowMap]
  refine Prod.ext (TauCeti.CotangentBundle.ext rfl fun v ↦ ?_)
    (TauCeti.CotangentBundle.ext rfl fun v ↦ ?_)
  · change z.1.2 v + t • _ + s • _ = z.1.2 v + (t + s) • _; rw [add_smul, add_assoc]
  · change z.2.2 v - t • _ - s • _ = z.2.2 v - (t + s) • _; rw [add_smul, sub_sub]

/-- Smooth diffeomorphism family `type1HamiltonianFlow F hF t` on `T^* ℝ × T^* ℝ` generated by
`F : ℝ × ℝ → ℝ` (`arXivV3.tex:149`). -/
def type1HamiltonianFlow (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    TR2 ≃ₘ^∞⟮IR2, IR2⟯ TR2 where
  toFun := type1HamiltonianFlowMap F t
  invFun := type1HamiltonianFlowMap F (-t)
  left_inv z := by
    rw [type1HamiltonianFlowMap_comp, add_neg_cancel]; simp [type1HamiltonianFlowMap]
  right_inv z := by
    rw [type1HamiltonianFlowMap_comp, neg_add_cancel]; simp [type1HamiltonianFlowMap]
  contMDiff_toFun := contMDiff_type1HamiltonianFlowMap hF t
  contMDiff_invFun := contMDiff_type1HamiltonianFlowMap hF (-t)

/-- Defining equation for `type1HamiltonianFlow`. -/
theorem type1HamiltonianFlow_def (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    (type1HamiltonianFlow F hF t : TR2 → TR2) = fun z ↦
      (TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.1.proj
          (z.1.2 + t • mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj),
        TotalSpace.mk' (ℝ →L[ℝ] ℝ) z.2.proj
          (z.2.2 - t • mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj)) := (rfl)

/-- First base projection is preserved by `type1HamiltonianFlow`. -/
@[simp] theorem type1HamiltonianFlow_fst_proj (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).1.proj = z.1.proj := (rfl)

/-- Second base projection is preserved by `type1HamiltonianFlow`. -/
@[simp] theorem type1HamiltonianFlow_snd_proj (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).2.proj = z.2.proj := (rfl)

/-- Fiberwise covector formula for the first component of `type1HamiltonianFlow`. -/
@[simp] theorem type1HamiltonianFlow_fst_snd (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).1.2 =
      z.1.2 + t • mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj := (rfl)

/-- Fiberwise covector formula for the second component of `type1HamiltonianFlow`. -/
@[simp] theorem type1HamiltonianFlow_snd_snd (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).2.2 =
      z.2.2 - t • mvfderiv 𝓘(ℝ) (fun v ↦ F (z.1.proj, v)) z.2.proj := (rfl)

/-- Coordinate formula for the first momentum: `p ↦ p + t * ∂F/∂x`. -/
theorem type1HamiltonianFlow_fst_snd_one (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).1.2 (1 : ℝ) =
      z.1.2 (1 : ℝ) + t * deriv (fun u ↦ F (u, z.2.proj)) z.1.proj := by
  rw [type1HamiltonianFlow_fst_snd]
  exact (add_apply z.1.2 _ (1 : TangentSpace 𝓘(ℝ) z.1.proj)).trans
    (congrArg (z.1.2 (1 : ℝ) + ·) ((smul_apply _ t _).trans
      ((smul_eq_mul _ _).trans (congrArg (t * ·) (mvfderiv_real_apply_one _ _)))))

/-- Coordinate formula for the second momentum: `p₂ ↦ p₂ - t * ∂F/∂x₂`. -/
theorem type1HamiltonianFlow_snd_snd_one (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ)
    (z : TR2) : (type1HamiltonianFlow F hF t z).2.2 (1 : ℝ) =
      z.2.2 (1 : ℝ) - t * deriv (fun v ↦ F (z.1.proj, v)) z.2.proj := by
  rw [type1HamiltonianFlow_snd_snd]
  exact (sub_apply z.2.2 _ (1 : TangentSpace 𝓘(ℝ) z.2.proj)).trans
    (congrArg (z.2.2 (1 : ℝ) - ·) ((smul_apply _ t _).trans
      ((smul_eq_mul _ _).trans (congrArg (t * ·) (mvfderiv_real_apply_one _ _)))))

/-- At `t = 1`, `type1HamiltonianFlow F hF 1` sends `L_0 = {p = p₂ = 0}` onto `L_F`
(`arXivV3.tex:149`). -/
theorem type1HamiltonianFlow_one_zeroMomentumLocusParam (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (x x₂ : ℝ) :
    type1HamiltonianFlow F hF 1 (zeroMomentumLocusParam (x, x₂)) =
      TauCeti.CotangentBundle.generatingCorrespondence 𝓘(ℝ) 𝓘(ℝ) F (x, x₂) := by
  rw [TauCeti.CotangentBundle.generatingCorrespondence_apply]
  refine Prod.ext
    (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingSource
      (I := 𝓘(ℝ)) (S := F) (x, x₂)).symm ?_)
    (cotangentReal_eq_of_snd_one (TauCeti.CotangentBundle.proj_generatingTarget
      (J := 𝓘(ℝ)) (S := F) (x, x₂)).symm ?_)
  · rw [type1HamiltonianFlow_fst_snd_one, zeroMomentumLocusParam_apply]
    have h0 : (realZeroSection x).2 (1 : ℝ) = 0 := realZeroSection_snd_apply x (1 : ℝ)
    have hp : (realZeroSection x).proj = x := realZeroSection_proj x
    have hp₂ : (realZeroSection x₂).proj = x₂ := realZeroSection_proj x₂
    change (realZeroSection x).2 (1 : ℝ) + 1 * deriv (fun u ↦ F (u, (realZeroSection x₂).proj))
      (realZeroSection x).proj = _
    rw [h0, hp, hp₂, zero_add, one_mul]
    exact ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingSource_snd
      (I := 𝓘(ℝ)) (S := F) (x, x₂)) (1 : ℝ)).trans (mvfderiv_real_apply_one _ x)).symm
  · rw [type1HamiltonianFlow_snd_snd_one, zeroMomentumLocusParam_apply]
    have h0 : (realZeroSection x₂).2 (1 : ℝ) = 0 := realZeroSection_snd_apply x₂ (1 : ℝ)
    have hp : (realZeroSection x).proj = x := realZeroSection_proj x
    have hp₂ : (realZeroSection x₂).proj = x₂ := realZeroSection_proj x₂
    change (realZeroSection x₂).2 (1 : ℝ) - 1 * deriv (fun v ↦ F ((realZeroSection x).proj, v))
      (realZeroSection x₂).proj = _
    rw [h0, hp, hp₂, zero_sub, one_mul]
    exact ((DFunLike.congr_fun (TauCeti.CotangentBundle.generatingTarget_snd
      (J := 𝓘(ℝ)) (S := F) (x, x₂)) (1 : ℝ)).trans
      (Eq.trans rfl (congrArg Neg.neg (mvfderiv_real_apply_one _ x₂)))).symm

private lemma mfderiv_proj_fst_apply (z : TR2) (v : TangentSpace IR2 z) :
    mfderiv IR2 𝓘(ℝ) (TotalSpace.proj ∘ Prod.fst) z v = v.1.1 := by
  rw [TauCeti.mfderiv_comp_fst, Bundle.mfderiv_proj]; rfl

private lemma mfderiv_proj_snd_apply (z : TR2) (v : TangentSpace IR2 z) :
    mfderiv IR2 𝓘(ℝ) (TotalSpace.proj ∘ Prod.snd) z v = v.2.1 := by
  rw [TauCeti.mfderiv_comp_snd, Bundle.mfderiv_proj]; rfl

private lemma mvfderiv_type1LiftHamiltonian {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (z : TR2) (v : TangentSpace IR2 z) :
    mvfderiv IR2 (type1LiftHamiltonian F) z v =
      mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj v.1.1 +
        mvfderiv 𝓘(ℝ) (fun u ↦ F (z.1.proj, u)) z.2.proj v.2.1 := by
  have hp1 : MDifferentiableAt IR2 𝓘(ℝ) (TotalSpace.proj ∘ Prod.fst) z :=
    ((contMDiff_proj (n := ∞) _).comp contMDiff_fst z).mdifferentiableAt (by simp)
  have hp2 : MDifferentiableAt IR2 𝓘(ℝ) (TotalSpace.proj ∘ Prod.snd) z :=
    ((contMDiff_proj (n := ∞) _).comp contMDiff_snd z).mdifferentiableAt (by simp)
  have hproj : MDifferentiableAt IR2 (ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ))
      (fun w : TR2 ↦ (w.1.proj, w.2.proj)) z := hp1.prodMk hp2
  rw [show type1LiftHamiltonian F = F ∘ (fun w : TR2 ↦ (w.1.proj, w.2.proj)) from rfl,
    mvfderiv_comp_apply z ((contMDiff_prod_of_contDiff hF).mdifferentiable (by simp) _) hproj,
    ((contMDiff_prod_of_contDiff hF).mdifferentiable (by simp) _).mvfderiv_prod_eq_add_apply,
    ← hproj.mfderiv_fst_apply, ← hproj.mfderiv_snd_apply]
  exact congrArg₂ (· + ·) (congrArg _ (mfderiv_proj_fst_apply z v))
    (congrArg _ (mfderiv_proj_snd_apply z v))

private lemma mpullback_liouville_comp_fst {ψ : TR2 → TR} (hψ : MDifferentiable IR2 IR ψ)
    (hp : ∀ y, (ψ y).proj = y.1.proj) (z : TR2) (v : Fin 1 → TangentSpace IR2 z) :
    TauCeti.mpullback IR2 IR ψ (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 z v =
      (ψ z).2 (v 0).1.1 :=
  (TauCeti.CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
    (g := TotalSpace.proj ∘ Prod.fst) hp (hψ z) v).trans
    (congrArg (ψ z).2 (mfderiv_proj_fst_apply z (v 0)))

private lemma mpullback_liouville_comp_snd {ψ : TR2 → TR} (hψ : MDifferentiable IR2 IR ψ)
    (hp : ∀ y, (ψ y).proj = y.2.proj) (z : TR2) (v : Fin 1 → TangentSpace IR2 z) :
    TauCeti.mpullback IR2 IR ψ (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 z v =
      (ψ z).2 (v 0).2.1 :=
  (TauCeti.CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq
    (g := TotalSpace.proj ∘ Prod.snd) hp (hψ z) v).trans
    (congrArg (ψ z).2 (mfderiv_proj_snd_apply z (v 0)))

/-- Pullback of `θ_{L_0}` under `type1HamiltonianFlow F hF t` equals `θ_{L_0} + d(t • H_F)`. -/
theorem mpullback_type1HamiltonianFlow_type1AdaptedPotential (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    TauCeti.mpullback IR2 IR2 (type1HamiltonianFlow F hF t) type1AdaptedPotential.1 =
      type1AdaptedPotential.1 + TauCeti.mextDeriv
        (TauCeti.RoughForm.ofFunction IR2 (fun z ↦ t * type1LiftHamiltonian F z)) := by
  have hΦd := (type1HamiltonianFlow F hF t).contMDiff.mdifferentiable (by simp)
  have hfd : MDifferentiable IR2 IR (Prod.fst : TR2 → TR) :=
    (contMDiff_fst (n := ∞)).mdifferentiable (by simp)
  have hsd : MDifferentiable IR2 IR (Prod.snd : TR2 → TR) :=
    (contMDiff_snd (n := ∞)).mdifferentiable (by simp)
  have hpot : type1AdaptedPotential.1 =
      TauCeti.mpullback IR2 IR Prod.fst (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 -
        TauCeti.mpullback IR2 IR Prod.snd (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 := by
    rw [type1AdaptedPotential_def, Submodule.coe_sub, TauCeti.SmoothForm.coe_mpullback,
      TauCeti.SmoothForm.coe_mpullback]
  have hlhs : TauCeti.mpullback IR2 IR2 (type1HamiltonianFlow F hF t) type1AdaptedPotential.1 =
      TauCeti.mpullback IR2 IR (Prod.fst ∘ type1HamiltonianFlow F hF t)
          (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 -
        TauCeti.mpullback IR2 IR (Prod.snd ∘ type1HamiltonianFlow F hF t)
          (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 := by
    rw [hpot, TauCeti.mpullback_sub, ← TauCeti.mpullback_comp hΦd hfd,
      ← TauCeti.mpullback_comp hΦd hsd]
  funext z; ext v
  have p1 := mpullback_liouville_comp_fst (hfd.comp hΦd) (fun _ ↦ rfl) z v
  have p2 := mpullback_liouville_comp_snd (hsd.comp hΦd) (fun _ ↦ rfl) z v
  have q1 := mpullback_liouville_comp_fst hfd (fun _ ↦ rfl) z v
  have q2 := mpullback_liouville_comp_snd hsd (fun _ ↦ rfl) z v
  have hd : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction IR2
      (fun w ↦ t * type1LiftHamiltonian F w)) z v =
      t * (mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj (v 0).1.1 +
        mvfderiv 𝓘(ℝ) (fun u ↦ F (z.1.proj, u)) z.2.proj (v 0).2.1) := by
    have hsmul : (fun w : TR2 ↦ t * type1LiftHamiltonian F w) = t • type1LiftHamiltonian F := rfl
    rw [hsmul, TauCeti.mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ (TangentSpace IR2 z) ℝ 0,
      DFunLike.congr_fun (TauCeti.mvfderiv_const_smul_field (I := IR2)
        (type1LiftHamiltonian F) z t) (v 0),
      smul_apply, smul_eq_mul, mvfderiv_type1LiftHamiltonian hF z (v 0)]
  have r1 : (type1HamiltonianFlow F hF t z).1.2 (v 0).1.1 =
      z.1.2 (v 0).1.1 + t * mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj (v 0).1.1 := rfl
  have r2 : (type1HamiltonianFlow F hF t z).2.2 (v 0).2.1 =
      z.2.2 (v 0).2.1 - t * mvfderiv 𝓘(ℝ) (fun u ↦ F (z.1.proj, u)) z.2.proj (v 0).2.1 := rfl
  have hlhs_v : TauCeti.mpullback IR2 IR2 (type1HamiltonianFlow F hF t)
      type1AdaptedPotential.1 z v =
      (type1HamiltonianFlow F hF t z).1.2 (v 0).1.1 -
        (type1HamiltonianFlow F hF t z).2.2 (v 0).2.1 :=
    (congrArg (fun η ↦ η v) (congrFun hlhs z)).trans (congrArg₂ (· - ·) p1 p2)
  have hrhs_v : type1AdaptedPotential.1 z v = z.1.2 (v 0).1.1 - z.2.2 (v 0).2.1 :=
    (congrArg (fun η ↦ η v) (congrFun hpot z)).trans (congrArg₂ (· - ·) q1 q2)
  have heq : (type1HamiltonianFlow F hF t z).1.2 (v 0).1.1 -
      (type1HamiltonianFlow F hF t z).2.2 (v 0).2.1 =
      (z.1.2 (v 0).1.1 - z.2.2 (v 0).2.1) +
        t * (mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj (v 0).1.1 +
          mvfderiv 𝓘(ℝ) (fun u ↦ F (z.1.proj, u)) z.2.proj (v 0).2.1) := by
    rw [r1, r2]; ring
  exact hlhs_v.trans (heq.trans (congrArg₂ (· + ·) hrhs_v.symm hd.symm))

private lemma smoothForm_mpullback_mextDerivₗ_eq_of_add_exact
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (Φ : M → M) (hΦ : ContMDiff I I ∞ Φ) (θ : TauCeti.SmoothForm I M ℝ 1)
    (g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hpb : TauCeti.SmoothForm.mpullback Φ hΦ θ =
      θ + TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction g)) :
    TauCeti.SmoothForm.mpullback Φ hΦ (TauCeti.mextDerivₗ I 1 θ) =
      TauCeti.mextDerivₗ I 1 θ := by
  have h0 : TauCeti.mextDerivₗ I 1 (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction g)) =
      0 :=
    LinearMap.congr_fun (TauCeti.mextDerivₗ_comp_mextDerivₗ I 0) _
  have h1 := (TauCeti.SmoothForm.mextDerivₗ_mpullback Φ hΦ 1 θ).symm.trans
    ((congrArg (TauCeti.mextDerivₗ I 1) hpb).trans (map_add _ _ _))
  rw [h0, add_zero] at h1
  exact h1

/-- `type1HamiltonianFlow F hF t` preserves `pr₂^* ω₂ - pr₁^* ω₁ = -(ω₁ ⊖ ω₂)`. -/
theorem mpullback_type1HamiltonianFlow_symplecticForm (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (t : ℝ) :
    TauCeti.SmoothForm.mpullback (type1HamiltonianFlow F hF t)
        (type1HamiltonianFlow F hF t).contMDiff (-(TauCeti.SmoothTwoForm.twistedProd ωR ωR)) =
      -(TauCeti.SmoothTwoForm.twistedProd ωR ωR) := by
  have hΦ := (type1HamiltonianFlow F hF t).contMDiff
  have hg : ContMDiff IR2 𝓘(ℝ) ∞ (fun z ↦ t * type1LiftHamiltonian F z) :=
    (contDiff_const.mul contDiff_id).contMDiff.comp (contMDiff_type1LiftHamiltonian hF)
  let g_sm : C^∞⟮IR2, TR2; 𝓘(ℝ), ℝ⟯ := ⟨fun z ↦ t * type1LiftHamiltonian F z, hg⟩
  have hpb_sm : TauCeti.SmoothForm.mpullback (type1HamiltonianFlow F hF t) hΦ
      type1AdaptedPotential = type1AdaptedPotential + TauCeti.mextDerivₗ IR2 0
      (TauCeti.SmoothForm.ofFunction g_sm) := by
    apply Subtype.ext
    rw [TauCeti.SmoothForm.coe_mpullback, Submodule.coe_add, TauCeti.mextDerivₗ_apply,
      TauCeti.SmoothForm.coe_ofFunction]
    exact mpullback_type1HamiltonianFlow_type1AdaptedPotential F hF t
  have hres := smoothForm_mpullback_mextDerivₗ_eq_of_add_exact
    (type1HamiltonianFlow F hF t) hΦ type1AdaptedPotential g_sm hpb_sm
  exact (congrArg (TauCeti.SmoothForm.mpullback (type1HamiltonianFlow F hF t) hΦ)
    mextDerivₗ_type1AdaptedPotential.symm).trans (hres.trans mextDerivₗ_type1AdaptedPotential)

private lemma eval₂_neg_twistedProd_symplecticForm_real (p : TR2) (u v : TangentSpace IR2 p) :
    (-(TauCeti.SmoothTwoForm.twistedProd ωR ωR)).eval₂ p u v =
      -v.1.2 u.1.1 + u.1.2 v.1.1 + v.2.2 u.2.1 - u.2.2 v.2.1 := by
  rw [TauCeti.SmoothBundleForm.eval₂_neg, TauCeti.SmoothTwoForm.eval₂_twistedProd,
    TauCeti.CotangentBundle.eval₂_symplecticForm, TauCeti.CotangentBundle.eval₂_symplecticForm]
  simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply,
    TauCeti.strongDualCotangentSymplecticForm_apply]
  ring

/-- **Hamiltonian integral-curve property (`arXivV3.tex:149`)**: relative to `Ω₁₂ = -(ω₁ ⊖ ω₂)`,
`s ↦ type1HamiltonianFlow F hF s z` is a global integral curve of `H_F(x, p, x₂, p₂) = F(x, x₂)`. -/
theorem isMIntegralCurve_type1HamiltonianFlow (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (z : TR2) :
    IsMIntegralCurve (fun s ↦ type1HamiltonianFlow F hF s z)
      ((-(TauCeti.SmoothTwoForm.twistedProd ωR ωR)).hamiltonianVectorField
        (type1LiftHamiltonian F)) := by
  let Ω₁₂ := -(TauCeti.SmoothTwoForm.twistedProd ωR ωR)
  have hΩ₁₂ : Ω₁₂.IsNondegenerate :=
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.twistedProd
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm
        (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate).neg
  intro t
  let α : ℝ →L[ℝ] ℝ := mvfderiv 𝓘(ℝ) (fun u ↦ F (u, z.2.proj)) z.1.proj
  let β : ℝ →L[ℝ] ℝ := mvfderiv 𝓘(ℝ) (fun u ↦ F (z.1.proj, u)) z.2.proj
  let ξ₁ : ℝ →L[ℝ] ℝ := z.1.2
  let ξ₂ : ℝ →L[ℝ] ℝ := z.2.2
  let d₁ : TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ α
  let d₂ : TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (-β)
  have hc₁ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) (fun s : ℝ ↦ ξ₁ + s • α) t d₁ :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (by
      convert (((hasDerivAt_id t).smul_const α).const_add ξ₁).hasFDerivAt using 1
      simp only [id_eq, one_smul]; rfl)
  have hc₂ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) (fun s : ℝ ↦ ξ₂ - s • β) t d₂ :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (by
      convert ((hasDerivAt_const t ξ₂).sub ((hasDerivAt_id t).smul_const β)).hasFDerivAt using 1
      simp only [id_eq, one_smul, zero_sub]; rfl)
  let X : TangentSpace IR2 (type1HamiltonianFlow F hF t z) := (((0 : ℝ), α), ((0 : ℝ), -β))
  have hX : Ω₁₂.hamiltonianVectorField (type1LiftHamiltonian F)
      (type1HamiltonianFlow F hF t z) = X := by
    refine ((hΩ₁₂.isInvertible_flat (type1HamiltonianFlow F hF t z)).injective ?_).symm
    rw [hΩ₁₂.flat_hamiltonianVectorField]; apply ContinuousLinearMap.ext; intro v
    have hR : mvfderiv IR2 (type1LiftHamiltonian F) (type1HamiltonianFlow F hF t z) v =
        α v.1.1 + β v.2.1 :=
      (mvfderiv_type1LiftHamiltonian hF (type1HamiltonianFlow F hF t z) v).trans
        (by rw [type1HamiltonianFlow_fst_proj, type1HamiltonianFlow_snd_proj]; rfl)
    have hL : Ω₁₂.flat (type1HamiltonianFlow F hF t z) X v = α v.1.1 + β v.2.1 := by
      rw [TauCeti.SmoothTwoForm.flat_apply]; dsimp only [Ω₁₂]
      rw [eval₂_neg_twistedProd_symplecticForm_real]; simp only [X, map_zero]
      have hneg : (-β) v.2.1 = -(β v.2.1) := rfl
      rw [hneg]; ring
    exact hL.trans hR.symm
  rw [hX]
  refine ((TauCeti.CotangentBundle.hasMFDerivAt_mk z.1.proj hc₁).prodMk
    (TauCeti.CotangentBundle.hasMFDerivAt_mk z.2.proj hc₂)).congr_mfderiv ?_
  apply ContinuousLinearMap.ext; intro a; let r : ℝ := a
  change (((0 : ℝ), d₁ r), ((0 : ℝ), d₂ r)) = (ContinuousLinearMap.id ℝ ℝ r) • X
  rw [ContinuousLinearMap.id_apply]
  exact Prod.ext (Prod.ext (smul_zero r).symm rfl) (Prod.ext (smul_zero r).symm rfl)

end Type1GeneratingFunction

end

/-! ### 4. Lagrangian Correspondences and Transverse Geometric Composition -/

section LagrangianCorrespondences

section CorrespondenceDef

variable {E₁ H₁ M₁ E₂ H₂ M₂ EL HL L : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [NormedAddCommGroup EL] [NormedSpace ℝ EL]
  [TopologicalSpace HL] [TopologicalSpace L] [ChartedSpace HL L]
  {σ₁ : TauCeti.SmoothTwoForm I₁ M₁} {σ₂ : TauCeti.SmoothTwoForm I₂ M₂}
  (hσ₁ : σ₁.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate)
  (K : ModelWithCorners ℝ EL HL) (f : L → M₁ × M₂)

/-- A **Lagrangian correspondence** from `(M₁, σ₁)` to `(M₂, σ₂)` is a Lagrangian embedding into
`(M₁ × M₂, pr₂^* σ₂ - pr₁^* σ₁)` (`-(σ₁ ⊖ σ₂)`, `arXivV3.tex:151`). -/
def IsLagrangianCorrespondence : Prop := (hσ₁.twistedProd hσ₂).neg.IsLagrangianEmbedding K f

/-- Defining equation for `IsLagrangianCorrespondence`. -/
theorem isLagrangianCorrespondence_def : IsLagrangianCorrespondence hσ₁ hσ₂ K f ↔
    (hσ₁.twistedProd hσ₂).neg.IsLagrangianEmbedding K f := (Iff.rfl)

/-- A map is a Lagrangian correspondence for `pr₂^* σ₂ - pr₁^* σ₁` iff it is a Lagrangian
embedding for `σ₁ ⊖ σ₂ = pr₁^* σ₁ - pr₂^* σ₂`. -/
@[simp] theorem isLagrangianCorrespondence_iff_twistedProd :
    IsLagrangianCorrespondence hσ₁ hσ₂ K f ↔ (hσ₁.twistedProd hσ₂).IsLagrangianEmbedding K f :=
  (isLagrangianCorrespondence_def hσ₁ hσ₂ K f).trans
    (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_neg_iff _)

end CorrespondenceDef

/-- Set-theoretic **geometric composition** (`eq:lagcorrcomp`, `arXivV3.tex:156`):
`Π₁₃ ((L₁₂ × L₂₃) ∩ (M₁ × Δ_{M₂} × M₃))`. -/
def geometricCompositionSet {M₁ M₂ M₃ : Type*} (L₁₂ : Set (M₁ × M₂)) (L₂₃ : Set (M₂ × M₃)) :
    Set (M₁ × M₃) :=
  (fun p : (M₁ × M₂) × (M₂ × M₃) ↦ (p.1.1, p.2.2)) ''
    ((L₁₂ ×ˢ L₂₃) ∩ (fun p : (M₁ × M₂) × (M₂ × M₃) ↦ (p.1.2, p.2.1)) ⁻¹' Set.diagonal M₂)

/-- Defining equation for `geometricCompositionSet`. -/
theorem geometricCompositionSet_def {M₁ M₂ M₃ : Type*} (L₁₂ : Set (M₁ × M₂))
    (L₂₃ : Set (M₂ × M₃)) : geometricCompositionSet L₁₂ L₂₃ =
      (fun p : (M₁ × M₂) × (M₂ × M₃) ↦ (p.1.1, p.2.2)) '' ((L₁₂ ×ˢ L₂₃) ∩
        (fun p : (M₁ × M₂) × (M₂ × M₃) ↦ (p.1.2, p.2.1)) ⁻¹' Set.diagonal M₂) := (rfl)

/-- Membership in `geometricCompositionSet L₁₂ L₂₃` agrees with existential relational
composition `{ (p₁, p₃) | ∃ p₂, (p₁, p₂) ∈ L₁₂ ∧ (p₂, p₃) ∈ L₂₃ }` (`eq:lagcorrcomp`,
`arXivV3.tex:154-157`). -/
@[simp] theorem mem_geometricCompositionSet_iff {M₁ M₂ M₃ : Type*} (L₁₂ : Set (M₁ × M₂))
    (L₂₃ : Set (M₂ × M₃)) (p : M₁ × M₃) :
    p ∈ geometricCompositionSet L₁₂ L₂₃ ↔ ∃ p₂ : M₂, (p.1, p₂) ∈ L₁₂ ∧ (p₂, p.2) ∈ L₂₃ := by
  refine ⟨?_, fun ⟨p₂, h1, h2⟩ ↦ ⟨((p.1, p₂), (p₂, p.2)), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩⟩
  rintro ⟨⟨⟨x₁, x₂⟩, ⟨y₂, y₃⟩⟩, ⟨⟨h1, h2⟩, hdiag⟩, rfl⟩
  rw [Set.mem_preimage, Set.mem_diagonal_iff] at hdiag
  dsimp only at hdiag
  exact ⟨x₂, h1, hdiag ▸ h2⟩

/-- The image of `L₁₂ ×_{M₂} L₂₃` under `Π₁₃` equals `geometricCompositionSet` of the ranges. -/
theorem range_relComp_eq_geometricCompositionSet {M₁ M₂ M₃ L₁₂ L₂₃ : Type*}
    (f : L₁₂ → M₁ × M₂) (g : L₂₃ → M₂ × M₃) :
    Set.range (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)) =
      geometricCompositionSet (Set.range f) (Set.range g) := by
  ext ⟨x₁, x₃⟩
  simp only [Set.mem_range, mem_geometricCompositionSet_iff, Subtype.exists, Prod.exists]
  refine ⟨fun ⟨a, b, hab, h⟩ ↦ ?_, fun ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨(f a).2, ⟨a, Prod.ext h1 rfl⟩, ⟨b, Prod.ext hab.symm h2⟩⟩
  · obtain ⟨ha1, ha2⟩ := Prod.mk.inj ha; obtain ⟨hb1, hb2⟩ := Prod.mk.inj hb
    exact ⟨a, b, ha2.trans hb1.symm, Prod.ext ha1 hb2⟩

section TransverseComposition

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃] [IsManifold I₃ ∞ M₃]
  {σ₁ : TauCeti.SmoothTwoForm I₁ M₁} {σ₂ : TauCeti.SmoothTwoForm I₂ M₂}
  {σ₃ : TauCeti.SmoothTwoForm I₃ M₃}
  (hσ₁ : σ₁.IsNondegenerate) (hσ₂ : σ₂.IsNondegenerate) (hσ₃ : σ₃.IsNondegenerate)
  {EL₁ HL₁ L₁₂ EL₂ HL₂ L₂₃ : Type*} [NormedAddCommGroup EL₁] [NormedSpace ℝ EL₁]
  [TopologicalSpace HL₁] {K₁ : ModelWithCorners ℝ EL₁ HL₁} [TopologicalSpace L₁₂]
  [ChartedSpace HL₁ L₁₂] [NormedAddCommGroup EL₂] [NormedSpace ℝ EL₂] [TopologicalSpace HL₂]
  {K₂ : ModelWithCorners ℝ EL₂ HL₂} [TopologicalSpace L₂₃] [ChartedSpace HL₂ L₂₃]
  {f : L₁₂ → M₁ × M₂} {g : L₂₃ → M₂ × M₃}

private lemma noExcess_aux_of_eq (hσ₂ : σ₂.IsNondegenerate) {x : L₁₂} {y₀ : L₂₃} {x₁ : M₁}
    {y y' : M₂} {x₃ : M₃} (hy : y = y')
    {df : TangentSpace K₁ x →L[ℝ] TangentSpace (I₁.prod I₂) (x₁, y)}
    {dg : TangentSpace K₂ y₀ →L[ℝ] TangentSpace (I₂.prod I₃) (y', x₃)}
    (hdf : Function.Injective df) (hdg : Function.Injective dg)
    (hif : ∀ u u', TauCeti.SmoothBundleForm.eval₂ (σ₁.twistedProd σ₂) (x₁, y) (df u) (df u') = 0)
    (hig : ∀ w w', TauCeti.SmoothBundleForm.eval₂ (σ₂.twistedProd σ₃) (y', x₃) (dg w) (dg w') = 0)
    (htr : ∀ z : TangentSpace I₂ y, ∃ u' w',
      (TauCeti.Manifold.tangentSpaceProdEquiv (x₁, y) (df u')).2 +
        tangentSpaceCast I₂ y' y (TauCeti.Manifold.tangentSpaceProdEquiv (y', x₃) (dg w')).1 = z)
    (u) (w) (hfg : (df u).2 = (dg w).1) (hu : (df u).1 = 0) (hw : (dg w).2 = 0) :
    u = 0 ∧ w = 0 := by
  subst hy
  let e₁ := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₁) (J := I₂) (x₁, y)
  let e₂ := TauCeti.Manifold.tangentSpaceProdEquiv (I := I₂) (J := I₃) (y, x₃)
  have hu' : (e₁ (df u)).1 = 0 :=
    (congrArg (Prod.fst : _ → TangentSpace I₁ x₁)
      (TauCeti.Manifold.tangentSpaceProdEquiv_apply (x₁, y) (df u))).trans hu
  have hw' : (e₂ (dg w)).2 = 0 :=
    (congrArg (Prod.snd : _ → TangentSpace I₃ x₃)
      (TauCeti.Manifold.tangentSpaceProdEquiv_apply (y, x₃) (dg w))).trans hw
  have hfg' : (e₁ (df u)).2 = (e₂ (dg w)).1 :=
    (congrArg (Prod.snd : _ → TangentSpace I₂ y)
      (TauCeti.Manifold.tangentSpaceProdEquiv_apply (x₁, y) (df u))).trans
      (hfg.trans (congrArg (Prod.fst : _ → TangentSpace I₂ y)
        (TauCeti.Manifold.tangentSpaceProdEquiv_apply (y, x₃) (dg w))).symm)
  have hv0 : (e₁ (df u)).2 = 0 := by
    refine (TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft.mp hσ₂) y _ fun z ↦ ?_
    obtain ⟨u', w', hz⟩ := htr z
    have hv1 : TauCeti.SmoothBundleForm.eval₂ σ₂ y (e₁ (df u)).2 (e₁ (df u')).2 = 0 := by
      have h0 := hif u u'; rw [TauCeti.SmoothTwoForm.eval₂_twistedProd] at h0
      rwa [hu', TauCeti.SmoothBundleForm.eval₂_zero_left, zero_sub, neg_eq_zero] at h0
    have hv2 : TauCeti.SmoothBundleForm.eval₂ σ₂ y (e₁ (df u)).2
        (tangentSpaceCast I₂ y y (e₂ (dg w')).1) = 0 := by
      have h0 := hig w w'
      rwa [TauCeti.SmoothTwoForm.eval₂_twistedProd, hw', TauCeti.SmoothBundleForm.eval₂_zero_left,
        sub_zero, ← hfg'] at h0
    rw [← hz, TauCeti.SmoothBundleForm.eval₂_add_right, hv1, hv2, add_zero]
  exact ⟨(injective_iff_map_eq_zero df).1 hdf u
      ((TauCeti.Manifold.tangentSpaceProdEquiv_apply _ (df u)).symm.trans (Prod.ext hu' hv0)),
    (injective_iff_map_eq_zero dg).1 hdg w
      ((TauCeti.Manifold.tangentSpaceProdEquiv_apply _ (dg w)).symm.trans
        (Prod.ext (hfg'.symm.trans hv0) hw'))⟩

/-- **Automatic zero-excess under transversality (`arXivV3.tex:162`)**: transverse smooth
isotropic immersions into `(M₁ × M₂, σ₁ ⊖ σ₂)` and `(M₂ × M₃, σ₂ ⊖ σ₃)` automatically have
trivial excess kernel (`u = 0 ∧ w = 0`) without any extra non-excess hypothesis. -/
theorem noExcess_of_transverse_of_isIsotropicMap
    (hf : ContMDiff K₁ (I₁.prod I₂) ∞ f) (hg : ContMDiff K₂ (I₂.prod I₃) ∞ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤)
    (hf_iso : (hσ₁.twistedProd hσ₂).IsIsotropicMap K₁ f)
    (hg_iso : (hσ₂.twistedProd hσ₃).IsIsotropicMap K₂ g)
    (hf_inj : ∀ x, Function.Injective (mfderiv K₁ (I₁.prod I₂) f x))
    (hg_inj : ∀ y, Function.Injective (mfderiv K₂ (I₂.prod I₃) g y))
    (p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 })
    (u : TangentSpace K₁ p.1.1) (w : TangentSpace K₂ p.1.2)
    (hfg : (mfderiv K₁ (I₁.prod I₂) f p.1.1 u).2 = (mfderiv K₂ (I₂.prod I₃) g p.1.2 w).1)
    (hu : (mfderiv K₁ (I₁.prod I₂) f p.1.1 u).1 = 0)
    (hw : (mfderiv K₂ (I₂.prod I₃) g p.1.2 w).2 = 0) : u = 0 ∧ w = 0 := by
  have hfd := hf.mdifferentiable (by simp) p.1.1; have hgd := hg.mdifferentiable (by simp) p.1.2
  refine noExcess_aux_of_eq hσ₂ p.2 (hf_inj p.1.1) (hg_inj p.1.2)
    ((hσ₁.twistedProd hσ₂).isIsotropicMap_iff.1 hf_iso p.1.1)
    ((hσ₂.twistedProd hσ₃).isIsotropicMap_iff.1 hg_iso p.1.2) (fun z ↦ ?_) u w hfg hu hw
  have hmem : z ∈ (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1.1).range ⊔
      (((tangentSpaceCast I₂ (g p.1.2).1 (f p.1.1).2).toContinuousLinearMap).comp
        (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.1.2)).range := by rw [htrans p.1 p.2]; trivial
  obtain ⟨_, ⟨u', rfl⟩, _, ⟨w', rfl⟩, hvz⟩ := Submodule.mem_sup.1 hmem
  exact ⟨u', w', by simpa [TauCeti.Manifold.tangentSpaceProdEquiv_apply, hfd.mfderiv_snd_apply,
    hgd.mfderiv_fst_apply] using hvz⟩

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
  [FiniteDimensional ℝ E₃] [FiniteDimensional ℝ EL₁] [K₁.Boundaryless] [IsManifold K₁ ∞ L₁₂]
  [FiniteDimensional ℝ EL₂] [K₂.Boundaryless] [IsManifold K₂ ∞ L₂₃]

local notation "KF" => 𝓘(ℝ, Fin (finrank ℝ EL₁ + finrank ℝ EL₂ - finrank ℝ E₂) → ℝ)

/-- **Transverse geometric composition of Lagrangian immersions (`arXivV3.tex:162`,
`eq:lagcorrcomp`)**: transverse Lagrangian immersions compose automatically to a Lagrangian
immersion for `σ₁ ⊖ σ₃` without any extra non-excess hypothesis. -/
theorem isLagrangianImmersion_relComp_transverseFiberProduct [I₁.Boundaryless] [I₃.Boundaryless]
    (hfL : (hσ₁.twistedProd hσ₂).IsLagrangianImmersion K₁ f)
    (hgL : (hσ₂.twistedProd hσ₃).IsLagrangianImmersion K₂ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤) :
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      hfL.isImmersion.contMDiff.snd hgL.isImmersion.contMDiff.fst htrans
    (hσ₁.twistedProd hσ₃).IsLagrangianImmersion KF
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)) := by
  let hf := hfL.isImmersion.contMDiff; let hg := hgL.isImmersion.contMDiff
  let := TauCeti.transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
  have := TauCeti.isManifold_transverseFiberProduct (by simp) hf.snd hg.fst htrans
  have hlag := hfL.isLagrangianMap.relComp_transverseFiberProduct
    (hσ₁ := hσ₁) (hσ₂ := hσ₂) (hσ₃ := hσ₃) hf hg htrans hgL.isLagrangianMap
  refine ⟨(TauCeti.contMDiff_relComp_transverseFiberProduct hf hg
    htrans).isImmersion_of_injective_mfderiv (by simp) fun p ↦
      (TauCeti.injective_mfderiv_relComp_transverseFiberProduct_iff hf hg htrans p).2
        (noExcess_of_transverse_of_isIsotropicMap hσ₁ hσ₂ hσ₃ hf hg htrans hfL.isIsotropicMap
          hgL.isIsotropicMap (hfL.isImmersion.mfderiv_injective (by simp))
          (hgL.isImmersion.mfderiv_injective (by simp)) p), hlag.isIsotropicMap, ?_⟩
  have h1 := hfL.two_mul_finrank; have h2 := hgL.two_mul_finrank
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_prod] at h1 h2 ⊢; omega

/-- Negated-form variant (`ω₂ - ω₁` convention of `arXivV3.tex:151,162`) of
`isLagrangianImmersion_relComp_transverseFiberProduct`. -/
theorem isLagrangianImmersion_neg_relComp_transverseFiberProduct
    [I₁.Boundaryless] [I₃.Boundaryless]
    (hfL : (hσ₁.twistedProd hσ₂).neg.IsLagrangianImmersion K₁ f)
    (hgL : (hσ₂.twistedProd hσ₃).neg.IsLagrangianImmersion K₂ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤) :
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      hfL.isImmersion.contMDiff.snd hgL.isImmersion.contMDiff.fst htrans
    (hσ₁.twistedProd hσ₃).neg.IsLagrangianImmersion KF
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)) := by
  let := TauCeti.transverseFiberProductChartedSpace (by simp)
    hfL.isImmersion.contMDiff.snd hgL.isImmersion.contMDiff.fst htrans
  rw [SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_neg_iff]
  exact isLagrangianImmersion_relComp_transverseFiberProduct hσ₁ hσ₂ hσ₃
    ((SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_neg_iff _).mp hfL)
    ((SmoothTwoForm.IsNondegenerate.isLagrangianImmersion_neg_iff _).mp hgL) htrans

/-- Embedded transverse geometric composition (no extra `hexc` hypothesis) for `σ₁ ⊖ σ₃`. -/
theorem isLagrangianEmbedding_relComp_transverseFiberProduct [I₁.Boundaryless] [I₃.Boundaryless]
    (hfL : (hσ₁.twistedProd hσ₂).IsLagrangianEmbedding K₁ f)
    (hgL : (hσ₂.twistedProd hσ₃).IsLagrangianEmbedding K₂ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤)
    (hemb : Topology.IsEmbedding
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2))) :
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      hfL.isImmersion.contMDiff.snd hgL.isImmersion.contMDiff.fst htrans
    (hσ₁.twistedProd hσ₃).IsLagrangianEmbedding KF
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)) :=
  hfL.isLagrangianMap.isLagrangianEmbedding_relComp_transverseFiberProduct
    (hσ₁ := hσ₁) (hσ₂ := hσ₂) (hσ₃ := hσ₃)
    hfL.isImmersion.contMDiff hgL.isImmersion.contMDiff htrans hgL.isLagrangianMap
    (noExcess_of_transverse_of_isIsotropicMap hσ₁ hσ₂ hσ₃ hfL.isImmersion.contMDiff
      hgL.isImmersion.contMDiff htrans hfL.isLagrangianMap.isIsotropicMap
      hgL.isLagrangianMap.isIsotropicMap (hfL.isImmersion.mfderiv_injective (by simp))
      (hgL.isImmersion.mfderiv_injective (by simp))) hemb

/-- Embedded transverse geometric composition of Lagrangian correspondences (`ω₂ - ω₁`
convention, `arXivV3.tex:151-162`). -/
theorem isLagrangianCorrespondence_relComp_transverseFiberProduct
    [I₁.Boundaryless] [I₃.Boundaryless]
    (hfL : IsLagrangianCorrespondence hσ₁ hσ₂ K₁ f)
    (hgL : IsLagrangianCorrespondence hσ₂ hσ₃ K₂ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤)
    (hemb : Topology.IsEmbedding
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2))) :
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hσ₁ hσ₂ K₁ f).1 hfL).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hσ₂ hσ₃ K₂ g).1 hgL).isImmersion.contMDiff.fst
      htrans
    IsLagrangianCorrespondence hσ₁ hσ₃ KF
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)) := by
  let := TauCeti.transverseFiberProductChartedSpace (by simp)
    ((isLagrangianCorrespondence_iff_twistedProd hσ₁ hσ₂ K₁ f).1 hfL).isImmersion.contMDiff.snd
    ((isLagrangianCorrespondence_iff_twistedProd hσ₂ hσ₃ K₂ g).1 hgL).isImmersion.contMDiff.fst
    htrans
  rw [isLagrangianCorrespondence_iff_twistedProd]
  exact isLagrangianEmbedding_relComp_transverseFiberProduct hσ₁ hσ₂ hσ₃
    ((isLagrangianCorrespondence_iff_twistedProd hσ₁ hσ₂ K₁ f).1 hfL)
    ((isLagrangianCorrespondence_iff_twistedProd hσ₂ hσ₃ K₂ g).1 hgL) htrans hemb

end TransverseComposition

end LagrangianCorrespondences

end Papers.arxiv_2301_04143
