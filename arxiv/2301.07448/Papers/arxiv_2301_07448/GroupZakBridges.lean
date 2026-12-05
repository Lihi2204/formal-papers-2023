module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.GroupTranslation
public import Papers.arxiv_2301_07448.InfimumCharacterization
public import Papers.arxiv_2301_07448.RieszBiorthogonal

/-!
# Group Zak Transform Intertwining Bridges

Unitary group Zak transform `𝒵 : L²(G) ≃ₗᵢ[ℂ] L²(Γ̂; L²(Γ \ G))` intertwining bridges from
Section 4 (`\label{Application}`, lines 928–965 of `main.tex`) of
S. Sarkar and N. K. Shukla, *A characterization of MG Dual frames using infimum cosine angle*
(`arXiv:2301.07448v1`), converting `Γ`-TI subspaces, `Γ`-TG systems, Riesz bases, infimum cosine
angles, continuous frames, and alternate/oblique TG-duals into multiplication-invariant spaces and
MG-duals.

## Main declarations

* `Papers.«arxiv-2301.07448».submoduleMapEquiv`,
  `Papers.«arxiv-2301.07448».orthonormal_dualEvalLp`: submodule isometry transport and character
  evaluation orthonormality.
* `Papers.«arxiv-2301.07448».zakRangeFunction`,
  `Papers.«arxiv-2301.07448».groupZakTransform_tgSystem`,
  `Papers.«arxiv-2301.07448».map_tgSpace_groupZakTransform`,
  `Papers.«arxiv-2301.07448».mem_tgSpace_iff_groupZakTransform_mem_mgSpace`,
  `Papers.«arxiv-2301.07448».isRieszBasis_tgSpace_map_groupZakTransform`,
  `Papers.«arxiv-2301.07448».isTranslationInvariant_iff_isMultiplicationInvariant_map`,
  `Papers.«arxiv-2301.07448».infCosineAngle_map_groupZakTransform`,
  `Papers.«arxiv-2301.07448».infCosineAngle_tgSpace`,
  `Papers.«arxiv-2301.07448».isContinuousBessel_tgSystem_iff`,
  `Papers.«arxiv-2301.07448».isContinuousFrame_tgSystem_iff`,
  `Papers.«arxiv-2301.07448».isAlternateTGDual_iff_isAlternateMGDual`,
  `Papers.«arxiv-2301.07448».isObliqueTGDual_iff_isObliqueMGDual`,
  `Papers.«arxiv-2301.07448».obliqueTGDualExists_iff_obliqueMGDualExists`.

## Source correspondence & formalization notes

`main.tex` (`arXiv:2301.07448v1`), Section 4 (`\label{Application}`),
lines 928–965. Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Formalization notes: None in these Zak intertwining bridges.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section BridgeHelpers

/-- Linear isometry equivalence between a submodule `V ≤ E` and its image `V.map e` under a
global linear isometry equivalence `e : E ≃ₗᵢ[ℂ] F`. -/
def submoduleMapEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (V : Submodule ℂ E) :
    V ≃ₗᵢ[ℂ] V.map e.toLinearMap where
  toFun x := ⟨e x, Submodule.mem_map_of_mem x.2⟩
  invFun y := ⟨e.symm y, by
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.2
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
  norm_map' x := e.norm_map x

/-- Coercion of `submoduleMapEquiv e V x` back to `F` equals `e x`. -/
@[simp]
theorem coe_submoduleMapEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (V : Submodule ℂ E)
    (x : V) :
    ((submoduleMapEquiv e V x : V.map e.toLinearMap) : F) = e x := by rfl

/-- Coercion of `(submoduleMapEquiv e V).symm y` back to `E` equals `e.symm y`. -/
@[simp]
theorem coe_submoduleMapEquiv_symm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (V : Submodule ℂ E)
    (y : V.map e.toLinearMap) :
    (((submoduleMapEquiv e V).symm y : V) : E) = e.symm y := by rfl

/-- Orthonormality of character evaluations `PontryaginDual.dualEvalLp` embedded into
`Lp ℂ 2 (TauCeti.haarProb (PontryaginDual Γ))` via `lpTopToTwo`. -/
theorem orthonormal_dualEvalLp {Γ : Type*} [Group Γ] [IsMulCommutative Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)] :
    Orthonormal ℂ (fun γ : Γ ↦
      lpTopToTwo (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)) := by
  have heq : (fun γ : Γ ↦
      lpTopToTwo (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)) =
      PontryaginDual.dualEvalHilbertBasis Γ := by
    ext1 γ
    exact Lp.ext_iff.mpr <|
      (coeFn_lpTopToTwo _).trans
        (PontryaginDual.coeFn_dualEvalHilbertBasis_ae_eq_dualEvalLp γ).symm
  rw [heq]
  exact (PontryaginDual.dualEvalHilbertBasis Γ).orthonormal

end BridgeHelpers

section ZakBridges

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma infCosineAngle_congr {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {V₁ V₂ W₁ W₂ : Submodule 𝕜 E}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hV : V₁ = V₂) (hW : W₁ = W₂) :
    V₁.infCosineAngle W₁ = V₂.infCosineAngle W₂ := by
  subst hV hW; rfl

/-- Fiberwise Zak range function `J_A(α) = span {(𝒵 (A i)) α | i : ι}` in
`Lp ℂ 2 (rightCosetMeasure Γ μG)`. -/
def zakRangeFunction {ι : Type*} (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (α : PontryaginDual Γ) :
    Submodule ℂ (Lp ℂ 2 (rightCosetMeasure Γ μG)) :=
  rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α

/-- Definitional characterization of `zakRangeFunction`. -/
theorem zakRangeFunction_def {ι : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (α : PontryaginDual Γ) :
    zakRangeFunction Γ μG A α = rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α := by rfl

/-- Pointwise evaluation characterization of `zakRangeFunction`. -/
@[simp, grind =]
theorem zakRangeFunction_apply {ι : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (α : PontryaginDual Γ) :
    zakRangeFunction Γ μG A α = rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α := by rfl

instance instFiniteDimensionalZakRangeFunction {ι : Type*} [Finite ι] (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (α : PontryaginDual Γ) :
    FiniteDimensional ℂ (zakRangeFunction Γ μG A α) :=
  (zakRangeFunction_def Γ μG A α).symm ▸ inferInstance

/-- Unitary intertwining of `tgSystem` and `mgSystem` under `groupZakTransform`. -/
theorem groupZakTransform_tgSystem {ι : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (p : Γ × ι) :
    groupZakTransform Γ μG (tgSystem Γ μG A p) =
      mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) p := by
  rw [tgSystem_apply, mgSystem_apply, groupZakTransform_leftTranslateLp]

/-- `groupZakTransform` maps `tgSpace Γ μG A` onto `mgSpace` of the Zak-transformed generators. -/
theorem map_tgSpace_groupZakTransform {ι : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) :
    (tgSpace Γ μG A).map (groupZakTransform Γ μG).toLinearMap =
      mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) := by
  let Z := groupZakTransform Γ μG
  let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
    fun γ ↦ PontryaginDual.dualEvalLp γ
  have hspan : (Submodule.span ℂ (Set.range (tgSystem Γ μG A))).map Z.toLinearMap =
      Submodule.span ℂ (Set.range (mgSystem gΓ (fun i ↦ Z (A i)))) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩
    · rw [← hp]
      exact (groupZakTransform_tgSystem Γ μG A p).symm
    · rw [← hp]
      exact groupZakTransform_tgSystem Γ μG A p
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    rw [tgSpace_def] at hf
    have hpre : IsClosed (Z ⁻¹' (mgSpace gΓ (fun i ↦ Z (A i)) : Set _)) :=
      (isClosed_mgSpace gΓ (fun i ↦ Z (A i))).preimage Z.toContinuousLinearEquiv.continuous
    have hsub : (Submodule.span ℂ (Set.range (tgSystem Γ μG A)) : Set (Lp ℂ 2 μG)) ⊆
        Z ⁻¹' (mgSpace gΓ (fun i ↦ Z (A i)) : Set _) := by
      intro x hx
      have hx' : Z x ∈ (Submodule.span ℂ (Set.range (tgSystem Γ μG A))).map Z.toLinearMap :=
        Submodule.mem_map_of_mem hx
      rw [hspan] at hx'
      change Z x ∈ mgSpace gΓ (fun i ↦ Z (A i))
      rw [mgSpace_def]
      exact Submodule.le_topologicalClosure _ hx'
    exact closure_minimal hsub hpre hf
  · rw [mgSpace_def, ← hspan]
    refine Submodule.topologicalClosure_minimal _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ tgSpace Γ μG A := by
        rw [tgSpace_def]
        exact Submodule.le_topologicalClosure _ hx
      exact Submodule.mem_map_of_mem hx'
    · have heq : (((tgSpace Γ μG A).map Z.toLinearMap) : Set _) =
          Z.symm ⁻¹' (tgSpace Γ μG A : Set (Lp ℂ 2 μG)) := by
        ext y
        simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
          fun hy ↦ ⟨Z.symm y, hy, Z.apply_symm_apply y⟩⟩
      rw [heq]
      exact (isClosed_tgSpace Γ μG A).preimage Z.symm.toContinuousLinearEquiv.continuous

/-- Membership equivalence `f ∈ tgSpace Γ μG A ↔ 𝒵 f ∈ mgSpace ...`. -/
theorem mem_tgSpace_iff_groupZakTransform_mem_mgSpace {ι : Type*} (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG]
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) (f : Lp ℂ 2 μG) :
    f ∈ tgSpace Γ μG A ↔
      groupZakTransform Γ μG f ∈
        mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun i ↦ groupZakTransform Γ μG (A i)) := by
  rw [← map_tgSpace_groupZakTransform Γ μG A, Submodule.mem_map]
  exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, hgf⟩ ↦ (groupZakTransform Γ μG).injective hgf ▸ hg⟩

/-- Transfer a `Γ`-TG Riesz basis on `V` to an MG Riesz basis on `V.map Z` under
`groupZakTransform`. -/
theorem isRieszBasis_tgSpace_map_groupZakTransform {ι : Type*} (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {V : Submodule ℂ (Lp ℂ 2 μG)} {A : ι → Lp ℂ 2 μG} {A₀ B₀ : ℝ}
    (hAV : ∀ p : Γ × ι, tgSystem Γ μG A p ∈ V)
    (hbA : InnerProductSpace.IsRieszBasis ℂ
      (fun p : Γ × ι ↦ (⟨tgSystem Γ μG A p, hAV p⟩ : V)) A₀ B₀) :
    let Z := groupZakTransform Γ μG
    let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
      fun γ ↦ PontryaginDual.dualEvalLp γ
    ∀ hAV' : (∀ p : Γ × ι, mgSystem gΓ (fun i ↦ Z (A i)) p ∈ V.map Z.toLinearMap),
      InnerProductSpace.IsRieszBasis ℂ
        (fun p : Γ × ι ↦ (⟨mgSystem gΓ (fun i ↦ Z (A i)) p, hAV' p⟩ : V.map Z.toLinearMap))
        A₀ B₀ := by
  intro Z gΓ hAV'
  let eV := submoduleMapEquiv Z V
  have hsubA : (fun p : Γ × ι ↦ (⟨mgSystem gΓ (fun i ↦ Z (A i)) p, hAV' p⟩ :
        V.map Z.toLinearMap)) =
      fun p : Γ × ι ↦ eV ⟨tgSystem Γ μG A p, hAV p⟩ := funext fun p ↦ by
    apply Subtype.ext
    change mgSystem gΓ (fun i ↦ Z (A i)) p = Z (tgSystem Γ μG A p)
    exact (groupZakTransform_tgSystem Γ μG A p).symm
  rw [hsubA]
  exact (InnerProductSpace.isRieszBasis_map_linearIsometryEquiv_iff eV).2 hbA

/-- `V` is `Γ`-translation invariant iff `𝒵(V)` is invariant under multiplication by
`PontryaginDual.dualEvalLp γ` (`γ ∈ Γ`). -/
theorem isTranslationInvariant_iff_isMultiplicationInvariant_map (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG]
    [μG.IsMulLeftInvariant] (V : Submodule ℂ (Lp ℂ 2 μG)) :
    IsTranslationInvariant Γ μG V ↔
      IsMultiplicationInvariant
        (Set.range fun γ : Γ ↦
          PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)
        (V.map (groupZakTransform Γ μG).toLinearMap) := by
  let Z := groupZakTransform Γ μG
  let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
    fun γ ↦ PontryaginDual.dualEvalLp γ
  have hset : ((V.map Z.toLinearMap) : Set _) = Z.symm ⁻¹' (V : Set (Lp ℂ 2 μG)) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨Z.symm y, hy, Z.apply_symm_apply y⟩⟩
  rw [isTranslationInvariant_iff, isMultiplicationInvariant_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun hV ↦ ?_, fun hZV ↦ ?_⟩
    · rw [hset]
      exact hV.preimage Z.symm.toContinuousLinearEquiv.continuous
    · have hVset : (V : Set (Lp ℂ 2 μG)) = Z ⁻¹' ((V.map Z.toLinearMap) : Set _) := by
        ext x
        simp only [Set.mem_preimage, hset, LinearIsometryEquiv.symm_apply_apply]
      rw [hVset]
      exact hZV.preimage Z.toContinuousLinearEquiv.continuous
  · constructor
    · rintro hV _ ⟨γ, rfl⟩ _ ⟨f, hf, rfl⟩
      refine ⟨leftTranslateLp μG (γ : G) f, hV γ f hf, ?_⟩
      exact groupZakTransform_leftTranslateLp Γ μG γ f
    · intro hZV γ f hf
      have hmem := hZV (gΓ γ) ⟨γ, rfl⟩ (Z f) (Submodule.mem_map_of_mem hf)
      rw [← groupZakTransform_leftTranslateLp Γ μG γ f] at hmem
      obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hmem
      exact Z.injective hwz ▸ hw

/-- Isometric invariance of `Submodule.infCosineAngle` under `groupZakTransform`. -/
theorem infCosineAngle_map_groupZakTransform (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (V W : Submodule ℂ (Lp ℂ 2 μG)) [W.HasOrthogonalProjection]
    [(W.map (groupZakTransform Γ μG).toLinearMap).HasOrthogonalProjection] :
    (V.map (groupZakTransform Γ μG).toLinearMap).infCosineAngle
        (W.map (groupZakTransform Γ μG).toLinearMap) =
      V.infCosineAngle W :=
  Submodule.infCosineAngle_map_linearIsometryEquiv V W (groupZakTransform Γ μG)

/-- Infimum cosine angle identity between `tgSpace` and `mgSpace` under `groupZakTransform`. -/
theorem infCosineAngle_tgSpace {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) =
      (mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun i ↦ groupZakTransform Γ μG (A i))).infCosineAngle
        (mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun j ↦ groupZakTransform Γ μG (B j))) := by
  let Z := groupZakTransform Γ μG
  have _ : ((tgSpace Γ μG B).map Z.toLinearMap).HasOrthogonalProjection := by
    rw [map_tgSpace_groupZakTransform Γ μG B]
    infer_instance
  exact (infCosineAngle_map_groupZakTransform Γ μG (tgSpace Γ μG A) (tgSpace Γ μG B)).symm.trans
    (infCosineAngle_congr (map_tgSpace_groupZakTransform Γ μG A)
      (map_tgSpace_groupZakTransform Γ μG B))

/-- Continuous Bessel equivalence for `tgSystem` and `mgSystem` under `groupZakTransform`. -/
theorem isContinuousBessel_tgSystem_iff {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : ℝ) :
    IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count) (tgSystem Γ μG A) B ↔
      IsContinuousBessel ((Measure.count : Measure Γ).prod Measure.count)
        (mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun i ↦ groupZakTransform Γ μG (A i))) B := by
  have hinner : ∀ (p : Γ × ι) (y : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
      (TauCeti.haarProb (PontryaginDual Γ))),
      ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) p, y⟫_ℂ =
        ⟪tgSystem Γ μG A p, (groupZakTransform Γ μG).symm y⟫_ℂ := fun p y ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A p, ← (groupZakTransform Γ μG).apply_symm_apply y,
      (groupZakTransform Γ μG).inner_map_map]
    simp
  rw [isContinuousBessel_iff, isContinuousBessel_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have hy := h ((groupZakTransform Γ μG).symm y)
    simp_rw [hinner]
    simpa only [← ofReal_norm, LinearIsometryEquiv.norm_map] using hy
  · have hx := h (groupZakTransform Γ μG x)
    simp_rw [hinner, LinearIsometryEquiv.symm_apply_apply] at hx
    simpa only [← ofReal_norm, LinearIsometryEquiv.norm_map] using hx

/-- Continuous frame equivalence for `tgSystem` and `mgSystem` under `groupZakTransform`. -/
theorem isContinuousFrame_tgSystem_iff {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (A₀ B : ℝ) :
    IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (tgSystem Γ μG A) (tgSpace Γ μG A) A₀ B ↔
      IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
        (mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun i ↦ groupZakTransform Γ μG (A i)))
        (mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
          (fun i ↦ groupZakTransform Γ μG (A i))) A₀ B := by
  have hinner : ∀ (p : Γ × ι) (y : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
      (TauCeti.haarProb (PontryaginDual Γ))),
      ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i)) p, y⟫_ℂ =
        ⟪tgSystem Γ μG A p, (groupZakTransform Γ μG).symm y⟫_ℂ := fun p y ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A p, ← (groupZakTransform Γ μG).apply_symm_apply y,
      (groupZakTransform Γ μG).inner_map_map]
    simp
  rw [isContinuousFrame_iff, isContinuousFrame_iff, isContinuousBessel_tgSystem_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ ?_
  · refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
    · rw [← groupZakTransform_tgSystem Γ μG A p, ← mem_tgSpace_iff_groupZakTransform_mem_mgSpace]
      exact h p
    · rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace, groupZakTransform_tgSystem]
      exact h p
  · refine ⟨fun h y hy ↦ ?_, fun h f hf ↦ ?_⟩
    · have hy' : (groupZakTransform Γ μG).symm y ∈ tgSpace Γ μG A := by
        rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace, LinearIsometryEquiv.apply_symm_apply]
        exact hy
      have h' := h ((groupZakTransform Γ μG).symm y) hy'
      simpa only [hinner, LinearIsometryEquiv.norm_map] using h'
    · have hf' := (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A f).1 hf
      have h' := h (groupZakTransform Γ μG f) hf'
      simp_rw [hinner, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.norm_map] at h'
      exact h'

/-- Alternate TG-dual equivalence under `groupZakTransform`. -/
theorem isAlternateTGDual_iff_isAlternateMGDual {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A A' : ι → Lp ℂ 2 μG) :
    IsAlternateTGDual Γ μG A A' ↔
      IsAlternateMGDual (Measure.count : Measure Γ)
        (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i))
        (fun i ↦ groupZakTransform Γ μG (A' i)) := by
  let Z := groupZakTransform Γ μG
  let gΓ : Γ → Lp ℂ ∞ (TauCeti.haarProb (PontryaginDual Γ)) :=
    fun γ ↦ PontryaginDual.dualEvalLp γ
  have hinner_A : ∀ (p : Γ × ι) (y : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
      (TauCeti.haarProb (PontryaginDual Γ))),
      ⟪mgSystem gΓ (fun i ↦ Z (A i)) p, y⟫_ℂ = ⟪tgSystem Γ μG A p, Z.symm y⟫_ℂ := fun p y ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A p, ← Z.apply_symm_apply y, Z.inner_map_map]
    simp
  have hinner_A' : ∀ (p : Γ × ι) (y : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
      (TauCeti.haarProb (PontryaginDual Γ))),
      ⟪mgSystem gΓ (fun i ↦ Z (A' i)) p, y⟫_ℂ = ⟪tgSystem Γ μG A' p, Z.symm y⟫_ℂ := fun p y ↦ by
    rw [← groupZakTransform_tgSystem Γ μG A' p, ← Z.apply_symm_apply y, Z.inner_map_map]
    simp
  rw [isAlternateTGDual_iff, isAlternateMGDual_iff]
  constructor
  · rintro ⟨A₀, B, B', hA, hA', hrep⟩
    have hZA := (isContinuousFrame_tgSystem_iff Γ μG A A₀ B).1 hA
    have hZA' := (isContinuousBessel_tgSystem_iff Γ μG A' B').1 hA'
    refine ⟨A₀, B, B', hZA, hZA', fun y hy ↦ ?_⟩
    have hy' : Z.symm y ∈ tgSpace Γ μG A := by
      rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace]
      change Z (Z.symm y) ∈ _
      rw [Z.apply_symm_apply]
      exact hy
    have hana : hZA'.analysisCLM y = hA'.analysisCLM (Z.symm y) := Lp.ext_iff.mpr <| by
      filter_upwards [hZA'.analysisCLM_coeFn_ae y, hA'.analysisCLM_coeFn_ae (Z.symm y)]
        with p hp1 hp2
      rw [hp1, hp2]
      exact hinner_A' p y
    have hsyn : hZA.isContinuousBessel.synthesisCLM (hA'.analysisCLM (Z.symm y)) =
        Z (hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM (Z.symm y))) := by
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [hZA.isContinuousBessel.inner_synthesisCLM_left, ← Z.apply_symm_apply z,
        Z.inner_map_map, hA.isContinuousBessel.inner_synthesisCLM_left]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change star _ * ⟪mgSystem gΓ (fun i ↦ Z (A i)) p, Z (Z.symm z)⟫_ℂ =
        star _ * ⟪tgSystem Γ μG A p, Z.symm z⟫_ℂ
      rw [hinner_A p (Z (Z.symm z)), Z.symm_apply_apply]
    rw [hana, hsyn, hrep (Z.symm y) hy', Z.apply_symm_apply]
  · rintro ⟨A₀, B, B', hZA, hZA', hrep⟩
    have hA := (isContinuousFrame_tgSystem_iff Γ μG A A₀ B).2 hZA
    have hA' := (isContinuousBessel_tgSystem_iff Γ μG A' B').2 hZA'
    refine ⟨A₀, B, B', hA, hA', fun f hf ↦ ?_⟩
    have hf' : Z f ∈ mgSpace gΓ (fun i ↦ Z (A i)) :=
      (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A f).1 hf
    have hana : hZA'.analysisCLM (Z f) = hA'.analysisCLM f := Lp.ext_iff.mpr <| by
      filter_upwards [hZA'.analysisCLM_coeFn_ae (Z f), hA'.analysisCLM_coeFn_ae f]
        with p hp1 hp2
      rw [hp1, hp2]
      change ⟪mgSystem gΓ (fun i ↦ Z (A' i)) p, Z f⟫_ℂ = ⟪tgSystem Γ μG A' p, f⟫_ℂ
      rw [hinner_A' p (Z f), Z.symm_apply_apply]
    have hsyn : Z (hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f)) =
        hZA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f) := by
      refine ext_inner_right ℂ fun z ↦ ?_
      rw [hZA.isContinuousBessel.inner_synthesisCLM_left, ← Z.apply_symm_apply z,
        Z.inner_map_map, hA.isContinuousBessel.inner_synthesisCLM_left]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change star _ * ⟪tgSystem Γ μG A p, Z.symm z⟫_ℂ =
        star _ * ⟪mgSystem gΓ (fun i ↦ Z (A i)) p, Z (Z.symm z)⟫_ℂ
      rw [hinner_A p (Z (Z.symm z)), Z.symm_apply_apply]
    apply Z.injective
    rw [hsyn, ← hana]
    exact hrep (Z f) hf'

/-- Oblique TG-dual equivalence under `groupZakTransform`. -/
theorem isObliqueTGDual_iff_isObliqueMGDual {ι : Type*} [MeasurableSpace ι] (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A A' : ι → Lp ℂ 2 μG) :
    IsObliqueTGDual Γ μG A A' ↔
      IsObliqueMGDual (Measure.count : Measure Γ)
        (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i))
        (fun i ↦ groupZakTransform Γ μG (A' i)) := by
  rw [isObliqueTGDual_iff, isObliqueMGDual_iff]
  exact and_congr (isAlternateTGDual_iff_isAlternateMGDual Γ μG A A')
    (isAlternateTGDual_iff_isAlternateMGDual Γ μG A' A)

/-- Existence of an oblique TG-dual pair is equivalent to existence of an oblique MG-dual pair
for the Zak-transformed generator families. -/
theorem obliqueTGDualExists_iff_obliqueMGDualExists {ι κ : Type*} (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ObliqueTGDualExists Γ μG A B ↔
      ObliqueMGDualExists (Measure.count : Measure Γ)
        (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
        (fun i ↦ groupZakTransform Γ μG (A i))
        (fun j ↦ groupZakTransform Γ μG (B j)) := by
  let Z := groupZakTransform Γ μG
  rw [obliqueTGDualExists_iff, obliqueMGDualExists_iff]
  constructor
  · rintro ⟨r, A', B', hObl, hspA, hspB⟩
    refine ⟨r, fun i ↦ Z (A' i), fun i ↦ Z (B' i),
      (isObliqueTGDual_iff_isObliqueMGDual Γ μG A' B').1 hObl, ?_, ?_⟩
    · rw [← map_tgSpace_groupZakTransform Γ μG A', ← map_tgSpace_groupZakTransform Γ μG A, hspA]
    · rw [← map_tgSpace_groupZakTransform Γ μG B', ← map_tgSpace_groupZakTransform Γ μG B, hspB]
  · rintro ⟨r, F', G', hObl, hspA, hspB⟩
    let A' : Fin r → Lp ℂ 2 μG := fun i ↦ Z.symm (F' i)
    let B' : Fin r → Lp ℂ 2 μG := fun i ↦ Z.symm (G' i)
    have hZA' : (fun i ↦ groupZakTransform Γ μG (A' i)) = F' :=
      funext fun i ↦ (groupZakTransform Γ μG).apply_symm_apply (F' i)
    have hZB' : (fun i ↦ groupZakTransform Γ μG (B' i)) = G' :=
      funext fun i ↦ (groupZakTransform Γ μG).apply_symm_apply (G' i)
    refine ⟨r, A', B', ?_, ?_, ?_⟩
    · rw [isObliqueTGDual_iff_isObliqueMGDual Γ μG A' B', hZA', hZB']
      exact hObl
    · ext f
      rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A' f,
        mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A f, hZA', hspA]
    · ext f
      rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG B' f,
        mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG B f, hZB', hspB]

end ZakBridges

end Papers.arxiv_2301_07448
