module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Group-Frames for Banach
   Spaces", arXiv:2305.01499 (v1), https://arxiv.org/abs/2305.01499. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Group-Frames, Unconditional Schauder Frames, and $p$-USFs for Banach Spaces

Core definitions, canonical operators, and foundational characterizations of invertible isometric
representations, unconditional Schauder frames, Hilbert group-frames, group-USFs, $p$-USFs,
group-$p$-USFs, group-matrices, and generator sets on normed and Banach spaces, proved under
standard Lean axioms.

## Main declarations

- Invertible isometric representations:
  `IsInvertibleIsometricRep`, `isInvertibleIsometricRep_of_discreteTopology`, `repRange`,
  `AreEquivReps`, `AreIsometricallyEquivReps`, `AreIsometricallyEquivReps.areEquivReps`,
  `restrictRep`, `restrictRep_apply`.
- Unconditional Schauder frames & Hilbert group-frames:
  `IsUnconditionalSchauderFrameOn`, `isParsevalFrame_iff_hasSum_inner_smul`,
  `IsHilbertGroupFrame`, `IsGroupUSF`, `IsHilbertGroupFrame.isGroupUSF`.
- $p$-USFs, group-$p$-USFs, and canonical operators:
  `HasAnalysisIsometry`, `hasAnalysisIsometry_iff_memℓp_and_norm`, `HasBoundedSynthesis`,
  `IsPUSF`, `IsPUSF.analysisOp`, `IsPUSF.analysisOp_apply`, `IsPUSF.analysisOp_eq_of_apply`,
  `IsPUSF.synthesisOp`, `IsPUSF.synthesisOp_hasSum`, `IsPUSF.synthesisOp_single`,
  `IsPUSF.synthesisOp_single_one`, `IsPUSF.synthesisOp_eq_of_hasSum`, `IsPUSF.gramianOp`,
  `IsPUSF.gramianOp_def`, `IsPUSF.gramianOp_apply_single`, `IsGroupPUSFWith`, `IsGroupPUSF`,
  `IsGroupMatrix`, `isGroupMatrix_iff_leftInvariant`, `groupPUSFVectors`,
  `invertibleIsometriesIn`, `commutantVectorOrbit`.
- Characterizations & projections:
  `isPUSF_iff_exists_isometry_retraction`, `IsPUSF.synthesisOp_comp_analysisOp`,
  `IsPUSF.gramianOp_comp_self`, `IsPUSF.range_gramianOp`, `IsPUSF.gramianOp_analysisOp`,
  `IsPUSF.gramianOp_eq_self_of_mem_range`.
- Non-vacuity witnesses:
  `isPUSF_lp_standard`, `not_isPUSF_zero`.

## Source correspondence

From `GROUP_BANACH.tex` (arXiv:2305.01499v1):

- `\label{FRAMEDEF}` and `\label{GENERALFOURIER}`:
  `isParsevalFrame_iff_hasSum_inner_smul`.
- `\label{GROUPDEFHILBERT}`: `IsHilbertGroupFrame`.
- `\label{FRAMING}` and `\label{SCHAUDEREQUATION}`:
  `IsUnconditionalSchauderFrameOn`.
- Section 2 definitions (invertible isometric representations, equivalence, restriction):
  `IsInvertibleIsometricRep`, `repRange`, `AreEquivReps`, `AreIsometricallyEquivReps`,
  `restrictRep`.
- `\label{GROUPFRAMEDEF}` and Hilbert reduction:
  `IsGroupUSF`, `IsHilbertGroupFrame.isGroupUSF`.
- `\label{GROUPPUSF}` and $p$-USF definition:
  `HasAnalysisIsometry`, `HasBoundedSynthesis`, `IsPUSF`, `IsGroupPUSFWith`, `IsGroupPUSF`.
- `\label{THAFSCHAR}`: `isPUSF_iff_exists_isometry_retraction`.
- `\label{OURS}`: `IsPUSF.synthesisOp_comp_analysisOp`, `IsPUSF.gramianOp_comp_self`,
  `IsPUSF.range_gramianOp`, `IsPUSF.gramianOp_analysisOp`,
  `IsPUSF.gramianOp_eq_self_of_mem_range`.
- `\label{GROUPMATRIX}`: `IsGroupMatrix`, `isGroupMatrix_iff_leftInvariant`.
- Generator set and commutant orbit notation:
  `groupPUSFVectors`, `invertibleIsometriesIn`, `commutantVectorOrbit`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2305_01499

open InnerProductSpace Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### Invertible isometric representations -/

section Representations

variable {𝕜 G X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [SeminormedAddCommGroup Z] [NormedSpace 𝕜 Z]

variable (𝕜 G X) in
/-- A group homomorphism `π : G →* (X ≃ₗᵢ[𝕜] X)` is a (strongly continuous) invertible isometric
representation of a topological group `G` on `X` if every orbit map `g ↦ π g x` is continuous. -/
def IsInvertibleIsometricRep [TopologicalSpace G] [Group G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) : Prop :=
  ∀ x : X, Continuous (fun g : G ↦ π g x)

variable (𝕜 G X) in
/-- Definitional equation for `IsInvertibleIsometricRep`. -/
theorem isInvertibleIsometricRep_def [TopologicalSpace G] [Group G]
    (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    IsInvertibleIsometricRep 𝕜 G X π = ∀ x : X, Continuous (fun g : G ↦ π g x) := by rfl

/-- Characterization of `IsInvertibleIsometricRep`. -/
@[simp, grind =]
theorem isInvertibleIsometricRep_iff [TopologicalSpace G] [Group G]
    {π : G →* (X ≃ₗᵢ[𝕜] X)} :
    IsInvertibleIsometricRep 𝕜 G X π ↔ ∀ x : X, Continuous (fun g : G ↦ π g x) := by rfl

/-- Every group homomorphism `π : G →* (X ≃ₗᵢ[𝕜] X)` on a discrete group is an invertible
isometric representation. -/
theorem isInvertibleIsometricRep_of_discreteTopology [TopologicalSpace G] [DiscreteTopology G]
    [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    IsInvertibleIsometricRep 𝕜 G X π :=
  fun _ ↦ continuous_of_discreteTopology

/-- The image of an invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)` inside the
bounded linear endomorphism algebra `X →L[𝕜] X`. -/
def repRange [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) : Set (X →L[𝕜] X) :=
  Set.range (fun g ↦ (π g).toLinearIsometry.toContinuousLinearMap)

/-- Definitional equation for `repRange`. -/
theorem repRange_def [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    repRange π = Set.range (fun g ↦ (π g).toLinearIsometry.toContinuousLinearMap) := by rfl

/-- Membership characterization for `repRange`. -/
@[simp, grind =]
theorem mem_repRange_iff [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {T : X →L[𝕜] X} :
    T ∈ repRange π ↔ ∃ g : G, (π g).toLinearIsometry.toContinuousLinearMap = T := by rfl

/-- Two invertible isometric representations `π` on `X` and `Δ` on `Y` are equivalent if there
exists a continuous linear equivalence `T : X ≃L[𝕜] Y` intertwining `π` and `Δ`. -/
def AreEquivReps [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (Δ : G →* (Y ≃ₗᵢ[𝕜] Y)) : Prop :=
  ∃ T : X ≃L[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x)

/-- Definitional equation for `AreEquivReps`. -/
theorem areEquivReps_def [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (Δ : G →* (Y ≃ₗᵢ[𝕜] Y)) :
    AreEquivReps π Δ = ∃ T : X ≃L[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x) := by rfl

/-- Characterization of `AreEquivReps`. -/
@[simp, grind =]
theorem areEquivReps_iff [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)} :
    AreEquivReps π Δ ↔ ∃ T : X ≃L[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x) := by rfl

/-- Reflexivity of `AreEquivReps`. -/
theorem AreEquivReps.refl [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) : AreEquivReps π π :=
  ⟨ContinuousLinearEquiv.refl 𝕜 X, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreEquivReps`. -/
theorem AreEquivReps.symm [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)}
    (h : AreEquivReps π Δ) : AreEquivReps Δ π := by
  rcases h with ⟨T, hT⟩
  refine ⟨T.symm, fun g y ↦ ?_⟩
  apply T.injective
  rw [T.apply_symm_apply, hT, T.apply_symm_apply]

/-- Transitivity of `AreEquivReps`. -/
theorem AreEquivReps.trans [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)}
    {σ : G →* (Z ≃ₗᵢ[𝕜] Z)} (h₁ : AreEquivReps π Δ) (h₂ : AreEquivReps Δ σ) :
    AreEquivReps π σ := by
  rcases h₁ with ⟨T₁, hT₁⟩
  rcases h₂ with ⟨T₂, hT₂⟩
  exact ⟨T₁.trans T₂, fun g x ↦ by simp [hT₁, hT₂]⟩

/-- Two invertible isometric representations `π` on `X` and `Δ` on `Y` are invertibly
isometrically equivalent if there exists `T : X ≃ₗᵢ[𝕜] Y` intertwining `π` and `Δ`. -/
def AreIsometricallyEquivReps [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X))
    (Δ : G →* (Y ≃ₗᵢ[𝕜] Y)) : Prop :=
  ∃ T : X ≃ₗᵢ[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x)

/-- Definitional equation for `AreIsometricallyEquivReps`. -/
theorem areIsometricallyEquivReps_def [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X))
    (Δ : G →* (Y ≃ₗᵢ[𝕜] Y)) :
    AreIsometricallyEquivReps π Δ = ∃ T : X ≃ₗᵢ[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x) := by rfl

/-- Characterization of `AreIsometricallyEquivReps`. -/
@[simp, grind =]
theorem areIsometricallyEquivReps_iff [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)} :
    AreIsometricallyEquivReps π Δ ↔ ∃ T : X ≃ₗᵢ[𝕜] Y, ∀ g x, T (π g x) = Δ g (T x) := by rfl

/-- Reflexivity of `AreIsometricallyEquivReps`. -/
theorem AreIsometricallyEquivReps.refl [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    AreIsometricallyEquivReps π π :=
  ⟨LinearIsometryEquiv.refl 𝕜 X, fun _ _ ↦ rfl⟩

/-- Symmetry of `AreIsometricallyEquivReps`. -/
theorem AreIsometricallyEquivReps.symm [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)} (h : AreIsometricallyEquivReps π Δ) :
    AreIsometricallyEquivReps Δ π := by
  rcases h with ⟨T, hT⟩
  refine ⟨T.symm, fun g y ↦ ?_⟩
  apply T.injective
  rw [T.apply_symm_apply, hT, T.apply_symm_apply]

/-- Transitivity of `AreIsometricallyEquivReps`. -/
theorem AreIsometricallyEquivReps.trans [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)} {σ : G →* (Z ≃ₗᵢ[𝕜] Z)}
    (h₁ : AreIsometricallyEquivReps π Δ) (h₂ : AreIsometricallyEquivReps Δ σ) :
    AreIsometricallyEquivReps π σ := by
  rcases h₁ with ⟨T₁, hT₁⟩
  rcases h₂ with ⟨T₂, hT₂⟩
  exact ⟨T₁.trans T₂, fun g x ↦ by simp [hT₁, hT₂]⟩

/-- Invertible isometric equivalence of representations implies equivalence of representations. -/
theorem AreIsometricallyEquivReps.areEquivReps [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)}
    {Δ : G →* (Y ≃ₗᵢ[𝕜] Y)} (h : AreIsometricallyEquivReps π Δ) :
    AreEquivReps π Δ := by
  rcases h with ⟨T, hT⟩
  exact ⟨T.toContinuousLinearEquiv, hT⟩

/-- Restriction of an invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)` to a
`π`-invariant submodule `M : Submodule 𝕜 X`. -/
def restrictRep [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (M : Submodule 𝕜 X)
    (hM : ∀ g, ∀ x ∈ M, π g x ∈ M) : G →* (M ≃ₗᵢ[𝕜] M) where
  toFun g :=
    { toFun := fun x ↦ ⟨π g x.1, hM g x.1 x.2⟩
      invFun := fun x ↦ ⟨π g⁻¹ x.1, hM g⁻¹ x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change (π g⁻¹ * π g) x.1 = x.1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun x ↦ Subtype.ext <| by
        change (π g * π g⁻¹) x.1 = x.1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      map_add' := fun x y ↦ Subtype.ext ((π g).map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext ((π g).map_smul c x.1)
      norm_map' := fun x ↦ (π g).norm_map x.1 }
  map_one' := by
    ext x
    change (π 1 x.1 : X) = x.1
    rw [map_one]; rfl
  map_mul' g h := by
    ext x
    change (π (g * h) x.1 : X) = π g (π h x.1)
    rw [map_mul]; rfl

/-- Evaluation of the restricted representation `restrictRep π M hM` on a subtype element. -/
@[simp, grind =]
theorem restrictRep_apply [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (M : Submodule 𝕜 X)
    (hM : ∀ g, ∀ x ∈ M, π g x ∈ M) (g : G) (x : M) :
    ((restrictRep π M hM g x : M) : X) = π g (x : X) := by rfl

end Representations

/-! ### Unconditional Schauder frames and group-USFs -/

section USF

variable {𝕜 G X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable (𝕜) in
/-- A pair `(f, τ)` of families `f : G → StrongDual 𝕜 X` and `τ : G → X` is an unconditional
Schauder frame (USF) for `X` if `x = ∑' g, f g x • τ g` unconditionally for every `x : X`. -/
def IsUnconditionalSchauderFrameOn (f : G → StrongDual 𝕜 X) (τ : G → X) : Prop :=
  ∀ x : X, HasSum (fun g ↦ f g x • τ g) x

variable (𝕜) in
/-- Definitional equation for `IsUnconditionalSchauderFrameOn`. -/
theorem isUnconditionalSchauderFrameOn_def (f : G → StrongDual 𝕜 X) (τ : G → X) :
    IsUnconditionalSchauderFrameOn 𝕜 f τ = ∀ x : X, HasSum (fun g ↦ f g x • τ g) x := by rfl

/-- Characterization of `IsUnconditionalSchauderFrameOn`. -/
@[simp, grind =]
theorem isUnconditionalSchauderFrameOn_iff {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsUnconditionalSchauderFrameOn 𝕜 f τ ↔ ∀ x : X, HasSum (fun g ↦ f g x • τ g) x := by rfl

/-- Unconditional reconstruction `HasSum (fun g ↦ f g x • τ g) x` for a USF. -/
theorem IsUnconditionalSchauderFrameOn.hasSum {f : G → StrongDual 𝕜 X} {τ : G → X}
    (h : IsUnconditionalSchauderFrameOn 𝕜 f τ) (x : X) :
    HasSum (fun g ↦ f g x • τ g) x := h x

/-- Unconditional summability of `g ↦ f g x • τ g` for a USF. -/
theorem IsUnconditionalSchauderFrameOn.summable {f : G → StrongDual 𝕜 X} {τ : G → X}
    (h : IsUnconditionalSchauderFrameOn 𝕜 f τ) (x : X) :
    Summable (fun g ↦ f g x • τ g) := (h x).summable

/-- Pushforward of an unconditional Schauder frame along a continuous linear equivalence
`T : X ≃L[𝕜] Y`. -/
theorem IsUnconditionalSchauderFrameOn.map_equiv {f : G → StrongDual 𝕜 X} {τ : G → X}
    (h : IsUnconditionalSchauderFrameOn 𝕜 f τ) (T : X ≃L[𝕜] Y) :
    IsUnconditionalSchauderFrameOn 𝕜
      (fun g ↦ (f g).comp (T.symm : Y →L[𝕜] X)) (fun g ↦ T (τ g)) := by
  intro y
  have hsum := T.toContinuousLinearMap.hasSum (h (T.symm y))
  simpa [ContinuousLinearMap.comp_apply, map_smul, T.apply_symm_apply] using hsum

variable (𝕜) in
/-- An unconditional Schauder frame `(f, τ)` indexed by a group `G` is a group-USF for `X` if it
is generated by an invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)`, a functional
`f₀ : StrongDual 𝕜 X`, and a vector `τ₀ : X` via `f g = f₀ ∘ π g⁻¹` and `τ g = π g τ₀`. -/
def IsGroupUSF [Group G] (f : G → StrongDual 𝕜 X) (τ : G → X) : Prop :=
  IsUnconditionalSchauderFrameOn 𝕜 f τ ∧
    ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
      (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g, τ g = π g τ₀)

variable (𝕜) in
/-- Definitional equation for `IsGroupUSF`. -/
theorem isGroupUSF_def [Group G] (f : G → StrongDual 𝕜 X) (τ : G → X) :
    IsGroupUSF 𝕜 f τ =
      (IsUnconditionalSchauderFrameOn 𝕜 f τ ∧
        ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
          (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
          (∀ g, τ g = π g τ₀)) := by rfl

/-- Characterization of `IsGroupUSF`. -/
@[simp, grind =]
theorem isGroupUSF_iff [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsGroupUSF 𝕜 f τ ↔
      IsUnconditionalSchauderFrameOn 𝕜 f τ ∧
        ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
          (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
          (∀ g, τ g = π g τ₀) := by rfl

end USF

/-! ### Hilbert Parseval frames and Hilbert group-frames -/

section HilbertGroupFrame

variable {𝕜 G H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Characterization of Parseval frames on a Hilbert space by the unconditional Fourier expansion
`h = ∑' g, ⟪τ g, h⟫_𝕜 • τ g`. -/
theorem isParsevalFrame_iff_hasSum_inner_smul [CompleteSpace H] {τ : G → H} :
    IsParsevalFrame 𝕜 τ ↔ ∀ h : H, HasSum (fun g ↦ ⟪τ g, h⟫_𝕜 • τ g) h := by
  constructor
  · intro hP h
    have hF : IsHilbertFrame 𝕜 τ 1 1 := isParsevalFrame_iff.mp hP
    have hB : IsBesselFamily 𝕜 τ 1 := hF.isBesselFamily
    have hS : hB.frameCLM = ContinuousLinearMap.id 𝕜 H := by
      have hsymm : (hB.frameCLM - ContinuousLinearMap.id 𝕜 H).toLinearMap.IsSymmetric := by
        intro x y
        have h1 : ⟪hB.frameCLM x, y⟫_𝕜 = ⟪x, hB.frameCLM y⟫_𝕜 :=
          hB.isSelfAdjoint_frameCLM.isSymmetric x y
        change ⟪(hB.frameCLM - ContinuousLinearMap.id 𝕜 H) x, y⟫_𝕜 =
          ⟪x, (hB.frameCLM - ContinuousLinearMap.id 𝕜 H) y⟫_𝕜
        simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          inner_sub_right, h1]
      have hquad : ∀ x : H,
          ⟪(hB.frameCLM - ContinuousLinearMap.id 𝕜 H).toLinearMap x, x⟫_𝕜 = 0 := fun x ↦ by
        change ⟪(hB.frameCLM - ContinuousLinearMap.id 𝕜 H) x, x⟫_𝕜 = 0
        simp only [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
          hB.inner_frameCLM_self, inner_self_eq_norm_sq_to_K]
        have hbounds := (isHilbertFrame_iff.mp hF).2.2 x
        have heq : (∑' g, ‖⟪τ g, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 :=
          le_antisymm (by simpa using hbounds.2.2) (by simpa using hbounds.2.1)
        rw [heq, RCLike.ofReal_pow, sub_self]
      have hzero : (hB.frameCLM - ContinuousLinearMap.id 𝕜 H).toLinearMap = 0 :=
        hsymm.inner_map_self_eq_zero.mp hquad
      exact sub_eq_zero.mp (ContinuousLinearMap.coe_injective hzero)
    have hsum := hB.hasSum_synthesisCLM (hB.analysisCLM h)
    have hval : hB.synthesisCLM (hB.analysisCLM h) = h := by
      rw [← hB.frameCLM_apply, hS, ContinuousLinearMap.id_apply]
    simpa [hval] using hsum
  · intro hrec
    rw [isParsevalFrame_iff, isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun h ↦ ?_⟩
    have hinner : HasSum (fun g ↦ ⟪h, ⟪τ g, h⟫_𝕜 • τ g⟫_𝕜) ⟪h, h⟫_𝕜 :=
      (innerSL 𝕜 h).hasSum (hrec h)
    have hterm : (fun g ↦ ⟪h, ⟪τ g, h⟫_𝕜 • τ g⟫_𝕜) =
        fun g ↦ ((‖⟪τ g, h⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
      funext g
      rw [inner_smul_right, ← inner_conj_symm (τ g) h, mul_comm, RCLike.mul_conj,
        RCLike.norm_conj, RCLike.ofReal_pow]
    rw [hterm, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hinner
    have hreal : HasSum (fun g ↦ ‖⟪τ g, h⟫_𝕜‖ ^ 2) (‖h‖ ^ 2) := by
      have hre := (RCLike.reCLM (K := 𝕜)).hasSum hinner
      simpa using hre
    exact ⟨hreal.summable, by simp [hreal.tsum_eq], by simp [hreal.tsum_eq]⟩

variable (𝕜) in
/-- A Parseval frame `τ : G → H` indexed by a group `G` on a Hilbert space `H` is a Hilbert
group-frame if there exist a unitary representation `π : G →* (H ≃ₗᵢ[𝕜] H)` and a vector `τ₀ : H`
such that `τ g = π g τ₀` for all `g : G`. -/
def IsHilbertGroupFrame [Group G] (τ : G → H) : Prop :=
  IsParsevalFrame 𝕜 τ ∧ ∃ (π : G →* (H ≃ₗᵢ[𝕜] H)) (τ₀ : H), ∀ g, τ g = π g τ₀

variable (𝕜) in
/-- Definitional equation for `IsHilbertGroupFrame`. -/
theorem isHilbertGroupFrame_def [Group G] (τ : G → H) :
    IsHilbertGroupFrame 𝕜 τ =
      (IsParsevalFrame 𝕜 τ ∧ ∃ (π : G →* (H ≃ₗᵢ[𝕜] H)) (τ₀ : H), ∀ g, τ g = π g τ₀) := by rfl

/-- Characterization of `IsHilbertGroupFrame`. -/
@[simp, grind =]
theorem isHilbertGroupFrame_iff [Group G] {τ : G → H} :
    IsHilbertGroupFrame 𝕜 τ ↔
      IsParsevalFrame 𝕜 τ ∧ ∃ (π : G →* (H ≃ₗᵢ[𝕜] H)) (τ₀ : H), ∀ g, τ g = π g τ₀ := by rfl

/-- Every Hilbert group-frame `τ : G → H` on a Hilbert space `H` yields a group-USF
`(fun g ↦ innerSL 𝕜 (τ g), τ)`. -/
theorem IsHilbertGroupFrame.isGroupUSF [CompleteSpace H] [Group G] {τ : G → H}
    (hτ : IsHilbertGroupFrame 𝕜 τ) :
    IsGroupUSF 𝕜 (fun g ↦ innerSL 𝕜 (τ g)) τ := by
  rcases hτ with ⟨hP, π, τ₀, hgen⟩
  refine ⟨isParsevalFrame_iff_hasSum_inner_smul.mp hP, π, innerSL 𝕜 τ₀, τ₀, ?_, hgen⟩
  intro g
  ext x
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hgen g]
  have h1 := (π g).inner_map_map τ₀ (π g⁻¹ x)
  have hinv : π g (π g⁻¹ x) = x := by
    change (π g * π g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [hinv] at h1
  exact h1

end HilbertGroupFrame

/-! ### $p$-USFs, group-$p$-USFs, canonical operators, and group-matrices -/

section GroupMatrix

variable {𝕜 G : Type*}

/-- A $G \times G$ scalar matrix `A : G → G → 𝕜` is a group-matrix if there exists `ν : G → 𝕜`
with `A g h = ν (g⁻¹ * h)` for all `g, h : G`. -/
def IsGroupMatrix [Group G] (A : G → G → 𝕜) : Prop :=
  ∃ ν : G → 𝕜, ∀ g h, A g h = ν (g⁻¹ * h)

/-- Definitional equation for `IsGroupMatrix`. -/
theorem isGroupMatrix_def [Group G] (A : G → G → 𝕜) :
    IsGroupMatrix A = ∃ ν : G → 𝕜, ∀ g h, A g h = ν (g⁻¹ * h) := by rfl

/-- Characterization of `IsGroupMatrix`. -/
@[simp, grind =]
theorem isGroupMatrix_iff [Group G] {A : G → G → 𝕜} :
    IsGroupMatrix A ↔ ∃ ν : G → 𝕜, ∀ g h, A g h = ν (g⁻¹ * h) := by rfl

/-- A matrix `A : G → G → 𝕜` is a group-matrix if and only if it is left-translation invariant:
`A (u * g) (u * h) = A g h` for all `u, g, h : G`. -/
theorem isGroupMatrix_iff_leftInvariant [Group G] {A : G → G → 𝕜} :
    IsGroupMatrix A ↔ ∀ u g h, A (u * g) (u * h) = A g h := by
  constructor
  · rintro ⟨ν, hν⟩ u g h
    rw [hν, hν, mul_inv_rev, mul_assoc, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul]
  · intro hinv
    refine ⟨fun k ↦ A 1 k, fun g h ↦ ?_⟩
    have := hinv g 1 (g⁻¹ * h)
    simpa [mul_inv_cancel_left] using this

end GroupMatrix

section PUSFDefs

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (𝕜 p) in
/-- A family `f : G → StrongDual 𝕜 X` has a well-defined isometric analysis operator into
`ℓᵖ(G, 𝕜)` if there is a linear isometry `θf : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p` with
`θf x g = f g x` for all `x` and `g`. -/
def HasAnalysisIsometry (f : G → StrongDual 𝕜 X) : Prop :=
  ∃ θf : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p, ∀ x g, θf x g = f g x

variable (𝕜 p) in
/-- Definitional equation for `HasAnalysisIsometry`. -/
theorem hasAnalysisIsometry_def (f : G → StrongDual 𝕜 X) :
    HasAnalysisIsometry 𝕜 p f =
      ∃ θf : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p, ∀ x g, θf x g = f g x := by rfl

/-- Characterization of `HasAnalysisIsometry`. -/
@[simp, grind =]
theorem hasAnalysisIsometry_iff {f : G → StrongDual 𝕜 X} :
    HasAnalysisIsometry 𝕜 p f ↔
      ∃ θf : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p, ∀ x g, θf x g = f g x := by rfl

/-- Characterization of `HasAnalysisIsometry` via membership of `g ↦ f g x` in `ℓᵖ(G, 𝕜)` and
equality of norms. -/
theorem hasAnalysisIsometry_iff_memℓp_and_norm {f : G → StrongDual 𝕜 X} :
    HasAnalysisIsometry 𝕜 p f ↔
      ∀ x : X, ∃ hx : Memℓp (fun g ↦ f g x) p,
        ‖(⟨fun g ↦ f g x, hx⟩ : lp (fun _ : G ↦ 𝕜) p)‖ = ‖x‖ := by
  constructor
  · rintro ⟨θf, hθ⟩ x
    have hmem : Memℓp (fun g ↦ f g x) p := by
      have heq : (fun g ↦ f g x) = (θf x : G → 𝕜) := funext fun g ↦ (hθ x g).symm
      rw [heq]
      exact lp.memℓp (θf x)
    refine ⟨hmem, ?_⟩
    have hvec : (⟨fun g ↦ f g x, hmem⟩ : lp (fun _ : G ↦ 𝕜) p) = θf x :=
      Subtype.ext (funext fun g ↦ (hθ x g).symm)
    rw [hvec, θf.norm_map]
  · intro h
    refine ⟨{
      toFun := fun x ↦ ⟨fun g ↦ f g x, (h x).choose⟩
      map_add' := fun x y ↦ by ext g; exact (f g).map_add x y
      map_smul' := fun c x ↦ by ext g; exact (f g).map_smul c x
      norm_map' := fun x ↦ (h x).choose_spec }, fun _ _ ↦ rfl⟩

variable (𝕜 p) in
/-- A family `τ : G → X` has a well-defined bounded linear synthesis operator from `ℓᵖ(G, 𝕜)` if
there is `θτ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X` with `HasSum (fun g ↦ a g • τ g) (θτ a)` for all
`a : lp (fun _ : G ↦ 𝕜) p`. -/
def HasBoundedSynthesis (τ : G → X) : Prop :=
  ∃ θτ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X, ∀ a, HasSum (fun g ↦ a g • τ g) (θτ a)

variable (𝕜 p) in
/-- Definitional equation for `HasBoundedSynthesis`. -/
theorem hasBoundedSynthesis_def (τ : G → X) :
    HasBoundedSynthesis 𝕜 p τ =
      ∃ θτ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X, ∀ a, HasSum (fun g ↦ a g • τ g) (θτ a) := by rfl

/-- Characterization of `HasBoundedSynthesis`. -/
@[simp, grind =]
theorem hasBoundedSynthesis_iff {τ : G → X} :
    HasBoundedSynthesis 𝕜 p τ ↔
      ∃ θτ : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X, ∀ a, HasSum (fun g ↦ a g • τ g) (θτ a) := by rfl

variable (𝕜 p) in
/-- A pair `(f, τ)` is a $p$-unconditional Schauder frame ($p$-USF) for `X` if it is a USF with
isometric analysis operator into `ℓᵖ(G, 𝕜)` and bounded linear synthesis operator from
`ℓᵖ(G, 𝕜)`. -/
def IsPUSF (f : G → StrongDual 𝕜 X) (τ : G → X) : Prop :=
  IsUnconditionalSchauderFrameOn 𝕜 f τ ∧ HasAnalysisIsometry 𝕜 p f ∧ HasBoundedSynthesis 𝕜 p τ

variable (𝕜 p) in
/-- Definitional equation for `IsPUSF`. -/
theorem isPUSF_def (f : G → StrongDual 𝕜 X) (τ : G → X) :
    IsPUSF 𝕜 p f τ =
      (IsUnconditionalSchauderFrameOn 𝕜 f τ ∧ HasAnalysisIsometry 𝕜 p f ∧
        HasBoundedSynthesis 𝕜 p τ) := by rfl

/-- Characterization of `IsPUSF`. -/
@[simp, grind =]
theorem isPUSF_iff {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsPUSF 𝕜 p f τ ↔
      IsUnconditionalSchauderFrameOn 𝕜 f τ ∧ HasAnalysisIsometry 𝕜 p f ∧
        HasBoundedSynthesis 𝕜 p τ := by rfl

/-- Every $p$-USF is an unconditional Schauder frame. -/
theorem IsPUSF.isUnconditionalSchauderFrameOn {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) : IsUnconditionalSchauderFrameOn 𝕜 f τ := hf.1

/-- Canonical isometric analysis operator `θ_f : X →ₗᵢ[𝕜] ℓᵖ(G, 𝕜)` of a $p$-USF. -/
def IsPUSF.analysisOp {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) :
    X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  hf.2.1.choose

/-- Coordinate evaluation `(hf.analysisOp x : G → 𝕜) g = f g x`. -/
@[simp, grind =]
theorem IsPUSF.analysisOp_apply {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ)
    (x : X) (g : G) : hf.analysisOp x g = f g x :=
  hf.2.1.choose_spec x g

/-- Uniqueness of the isometric analysis operator of a $p$-USF. -/
theorem IsPUSF.analysisOp_eq_of_apply {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ)
    {U : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p} (hU : ∀ x g, U x g = f g x) :
    hf.analysisOp = U := by
  ext x g
  rw [hf.analysisOp_apply, hU]

/-- Canonical bounded linear synthesis operator `θ_τ : ℓᵖ(G, 𝕜) →L[𝕜] X` of a $p$-USF. -/
def IsPUSF.synthesisOp {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) :
    lp (fun _ : G ↦ 𝕜) p →L[𝕜] X :=
  hf.2.2.choose

/-- Unconditional series expansion `HasSum (fun g ↦ a g • τ g) (hf.synthesisOp a)`. -/
theorem IsPUSF.synthesisOp_hasSum {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ)
    (a : lp (fun _ : G ↦ 𝕜) p) : HasSum (fun g ↦ a g • τ g) (hf.synthesisOp a) :=
  hf.2.2.choose_spec a

/-- Evaluation of the synthesis operator on a coordinate singleton `lp.single p g c`. -/
@[simp, grind =]
theorem IsPUSF.synthesisOp_single [DecidableEq G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) (c : 𝕜) :
    hf.synthesisOp (lp.single (E := fun _ : G ↦ 𝕜) p g c) = c • τ g := by
  have h1 := hf.synthesisOp_hasSum (lp.single (E := fun _ : G ↦ 𝕜) p g c)
  have h2 : HasSum
      (fun h ↦ (lp.single (E := fun _ : G ↦ 𝕜) p g c : lp (fun _ : G ↦ 𝕜) p) h • τ h)
      (c • τ g) := by
    have hsingle : HasSum (fun h : G ↦ if h = g then c • τ g else 0) (c • τ g) :=
      hasSum_ite_eq g (c • τ g)
    refine hsingle.congr_fun fun h ↦ ?_
    by_cases hhg : h = g
    · subst hhg; simp
    · simp [hhg]
  exact h1.unique h2

/-- Evaluation of the synthesis operator on the standard basis vector `lp.single p g 1`. -/
theorem IsPUSF.synthesisOp_single_one [DecidableEq G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g : G) :
    hf.synthesisOp (lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜)) = τ g := by
  rw [hf.synthesisOp_single, one_smul]

/-- Uniqueness of the bounded linear synthesis operator of a $p$-USF. -/
theorem IsPUSF.synthesisOp_eq_of_hasSum {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ)
    {V : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X} (hV : ∀ a, HasSum (fun g ↦ a g • τ g) (V a)) :
    hf.synthesisOp = V := by
  ext a
  exact (hf.synthesisOp_hasSum a).unique (hV a)

/-- Gramian operator `G_{f, τ} := θ_f ∘ θ_τ : ℓᵖ(G, 𝕜) →L[𝕜] ℓᵖ(G, 𝕜)` of a $p$-USF. -/
def IsPUSF.gramianOp {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) :
    lp (fun _ : G ↦ 𝕜) p →L[𝕜] lp (fun _ : G ↦ 𝕜) p :=
  hf.analysisOp.toContinuousLinearMap.comp hf.synthesisOp

/-- Definitional equation for `IsPUSF.gramianOp`. -/
theorem IsPUSF.gramianOp_def {f : G → StrongDual 𝕜 X} {τ : G → X} (hf : IsPUSF 𝕜 p f τ) :
    hf.gramianOp = hf.analysisOp.toContinuousLinearMap.comp hf.synthesisOp := by rfl

/-- Matrix entry evaluation of `hf.gramianOp` on standard basis vectors:
`(hf.gramianOp (lp.single p h 1)) g = f g (τ h)`. -/
@[simp, grind =]
theorem IsPUSF.gramianOp_apply_single [DecidableEq G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (g h : G) :
    hf.gramianOp (lp.single (E := fun _ : G ↦ 𝕜) p h (1 : 𝕜)) g = f g (τ h) := by
  rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply, hf.synthesisOp_single_one]
  exact hf.analysisOp_apply (τ h) g

variable (𝕜 p) in
/-- A functional-vector pair `(f₀, τ₀)` generates a group-$p$-USF with respect to `π` if
`(fun g ↦ f₀ ∘ π g⁻¹, fun g ↦ π g τ₀)` is a $p$-USF for `X`. -/
def IsGroupPUSFWith [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X) : Prop :=
  IsPUSF 𝕜 p (fun g ↦ f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) (fun g ↦ π g τ₀)

variable (𝕜 p) in
/-- Definitional equation for `IsGroupPUSFWith`. -/
theorem isGroupPUSFWith_def [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X) :
    IsGroupPUSFWith 𝕜 p π f₀ τ₀ =
      IsPUSF 𝕜 p (fun g ↦ f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
        (fun g ↦ π g τ₀) := by rfl

/-- Characterization of `IsGroupPUSFWith`. -/
@[simp, grind =]
theorem isGroupPUSFWith_iff [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X} :
    IsGroupPUSFWith 𝕜 p π f₀ τ₀ ↔
      IsPUSF 𝕜 p (fun g ↦ f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
        (fun g ↦ π g τ₀) := by rfl

variable (𝕜 p) in
/-- A pair `(f, τ)` indexed by a group `G` is a group-$p$-USF for `X` if it is a $p$-USF
generated by an invertible isometric representation `π : G →* (X ≃ₗᵢ[𝕜] X)`, a functional
`f₀ : StrongDual 𝕜 X`, and a vector `τ₀ : X`. -/
def IsGroupPUSF [Group G] (f : G → StrongDual 𝕜 X) (τ : G → X) : Prop :=
  IsPUSF 𝕜 p f τ ∧
    ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
      (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
      (∀ g, τ g = π g τ₀)

variable (𝕜 p) in
/-- Definitional equation for `IsGroupPUSF`. -/
theorem isGroupPUSF_def [Group G] (f : G → StrongDual 𝕜 X) (τ : G → X) :
    IsGroupPUSF 𝕜 p f τ =
      (IsPUSF 𝕜 p f τ ∧
        ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
          (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
          (∀ g, τ g = π g τ₀)) := by rfl

/-- Characterization of `IsGroupPUSF`. -/
@[simp, grind =]
theorem isGroupPUSF_iff [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsGroupPUSF 𝕜 p f τ ↔
      IsPUSF 𝕜 p f τ ∧
        ∃ (π : G →* (X ≃ₗᵢ[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X),
          (∀ g, f g = f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap) ∧
          (∀ g, τ g = π g τ₀) := by rfl

/-- Every group-$p$-USF is a group-USF. -/
theorem IsGroupPUSF.isGroupUSF [Group G] {f : G → StrongDual 𝕜 X} {τ : G → X}
    (h : IsGroupPUSF 𝕜 p f τ) : IsGroupUSF 𝕜 f τ :=
  ⟨h.1.1, h.2⟩

/-- A functional-vector pair satisfying `IsGroupPUSFWith 𝕜 p π f₀ τ₀` yields a group-$p$-USF. -/
theorem IsGroupPUSFWith.isGroupPUSF [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {f₀ : StrongDual 𝕜 X}
    {τ₀ : X} (h : IsGroupPUSFWith 𝕜 p π f₀ τ₀) :
    IsGroupPUSF 𝕜 p (fun g ↦ f₀.comp (π g⁻¹).toLinearIsometry.toContinuousLinearMap)
      (fun g ↦ π g τ₀) :=
  ⟨h, π, f₀, τ₀, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (𝕜 p) in
/-- The set `\mathscr{F}_G(\pi, X)` of all functional-vector pairs `(f₀, τ₀)` generating a
group-$p$-USF for `X` with respect to `π`. -/
def groupPUSFVectors [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) : Set (StrongDual 𝕜 X × X) :=
  {q | IsGroupPUSFWith 𝕜 p π q.1 q.2}

variable (𝕜 p) in
/-- Definitional equation for `groupPUSFVectors`. -/
theorem groupPUSFVectors_def [Group G] (π : G →* (X ≃ₗᵢ[𝕜] X)) :
    groupPUSFVectors 𝕜 p π = {q | IsGroupPUSFWith 𝕜 p π q.1 q.2} := by rfl

/-- Membership characterization for `groupPUSFVectors`. -/
@[simp, grind =]
theorem mem_groupPUSFVectors_iff [Group G] {π : G →* (X ≃ₗᵢ[𝕜] X)} {q : StrongDual 𝕜 X × X} :
    q ∈ groupPUSFVectors 𝕜 p π ↔ IsGroupPUSFWith 𝕜 p π q.1 q.2 := by rfl

/-- The set `\mathbb{I}^*(A)` of invertible linear isometries `U : X ≃ₗᵢ[𝕜] X` whose underlying
continuous linear map lies in `A : Set (X →L[𝕜] X)`. -/
def invertibleIsometriesIn (A : Set (X →L[𝕜] X)) : Set (X ≃ₗᵢ[𝕜] X) :=
  {U | U.toLinearIsometry.toContinuousLinearMap ∈ A}

/-- Definitional equation for `invertibleIsometriesIn`. -/
theorem invertibleIsometriesIn_def (A : Set (X →L[𝕜] X)) :
    invertibleIsometriesIn A = {U | U.toLinearIsometry.toContinuousLinearMap ∈ A} := by rfl

/-- Membership characterization for `invertibleIsometriesIn`. -/
@[simp, grind =]
theorem mem_invertibleIsometriesIn_iff {A : Set (X →L[𝕜] X)} {U : X ≃ₗᵢ[𝕜] X} :
    U ∈ invertibleIsometriesIn A ↔ U.toLinearIsometry.toContinuousLinearMap ∈ A := by rfl

/-- The commutant orbit `f₀[\mathbb{I}^*(A)^{-1}, \mathbb{I}^*(A)]τ₀` of pairs
`(f₀ ∘ U⁻¹, U τ₀)` as `U` ranges over `invertibleIsometriesIn A`. -/
def commutantVectorOrbit (A : Set (X →L[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X) :
    Set (StrongDual 𝕜 X × X) :=
  {q | ∃ U ∈ invertibleIsometriesIn A,
    q = (f₀.comp U.symm.toLinearIsometry.toContinuousLinearMap, U τ₀)}

/-- Definitional equation for `commutantVectorOrbit`. -/
theorem commutantVectorOrbit_def (A : Set (X →L[𝕜] X)) (f₀ : StrongDual 𝕜 X) (τ₀ : X) :
    commutantVectorOrbit A f₀ τ₀ =
      {q | ∃ U ∈ invertibleIsometriesIn A,
        q = (f₀.comp U.symm.toLinearIsometry.toContinuousLinearMap, U τ₀)} := by rfl

/-- Membership characterization for `commutantVectorOrbit`. -/
@[simp, grind =]
theorem mem_commutantVectorOrbit_iff {A : Set (X →L[𝕜] X)} {f₀ : StrongDual 𝕜 X} {τ₀ : X}
    {q : StrongDual 𝕜 X × X} :
    q ∈ commutantVectorOrbit A f₀ τ₀ ↔
      ∃ U ∈ invertibleIsometriesIn A,
        q = (f₀.comp U.symm.toLinearIsometry.toContinuousLinearMap, U τ₀) := by rfl

end PUSFDefs

/-! ### Characterization and projection theorems for $p$-USFs -/

section PUSFTheorems

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Operator reconstruction identity `θ_τ ∘ θ_f = id_X` for a $p$-USF. -/
theorem IsPUSF.synthesisOp_comp_analysisOp {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) :
    hf.synthesisOp.comp hf.analysisOp.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 X := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have h1 : HasSum (fun g ↦ hf.analysisOp x g • τ g) (hf.synthesisOp (hf.analysisOp x)) :=
    hf.synthesisOp_hasSum (hf.analysisOp x)
  have h2 : HasSum (fun g ↦ hf.analysisOp x g • τ g) x := by
    simpa only [hf.analysisOp_apply] using hf.1 x
  exact h1.unique h2

/-- Pointwise reconstruction `θ_τ (θ_f x) = x` for a $p$-USF. -/
@[simp]
theorem IsPUSF.synthesisOp_analysisOp {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (x : X) :
    hf.synthesisOp (hf.analysisOp x) = x :=
  DFunLike.congr_fun hf.synthesisOp_comp_analysisOp x

/-- Action of the Gramian operator `G_{f, τ}` on an element in the image `θ_f x`. -/
@[simp]
theorem IsPUSF.gramianOp_analysisOp {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) (x : X) :
    hf.gramianOp (hf.analysisOp x) = hf.analysisOp x := by
  rw [hf.gramianOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hf.synthesisOp_analysisOp]

/-- The Gramian operator `G_{f, τ} = θ_f ∘ θ_τ` of a $p$-USF is idempotent:
`G_{f, τ} ∘ G_{f, τ} = G_{f, τ}`. -/
theorem IsPUSF.gramianOp_comp_self {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) :
    hf.gramianOp.comp hf.gramianOp = hf.gramianOp := by
  ext a
  simp only [IsPUSF.gramianOp_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, hf.synthesisOp_analysisOp]

/-- The range of the Gramian operator `G_{f, τ} = θ_f ∘ θ_τ` equals the range of the analysis
operator `θ_f`. -/
theorem IsPUSF.range_gramianOp {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) :
    LinearMap.range hf.gramianOp.toLinearMap =
      LinearMap.range hf.analysisOp.toContinuousLinearMap.toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, IsPUSF.gramianOp_def,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨hf.synthesisOp a, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨hf.analysisOp x, by rw [hf.synthesisOp_analysisOp]⟩

/-- The Gramian operator `G_{f, τ}` fixes every element in the range of `θ_f`. -/
theorem IsPUSF.gramianOp_eq_self_of_mem_range {f : G → StrongDual 𝕜 X} {τ : G → X}
    (hf : IsPUSF 𝕜 p f τ) {y : lp (fun _ : G ↦ 𝕜) p}
    (hy : y ∈ LinearMap.range hf.analysisOp.toLinearMap) :
    hf.gramianOp y = y := by
  rcases hy with ⟨x, rfl⟩
  exact hf.gramianOp_analysisOp x

/-- Holub-type characterization of $p$-USFs (`p ≠ ⊤`): `(f, τ)` is a $p$-USF for `X` if and only
if there exist a linear isometry `U : X →ₗᵢ[𝕜] ℓᵖ(G, 𝕜)` and a continuous linear left inverse
`V : ℓᵖ(G, 𝕜) →L[𝕜] X` with `V ∘ U = id_X`, `f g = ζ_g ∘ U`, and `τ g = V δ_g`. -/
theorem isPUSF_iff_exists_isometry_retraction [DecidableEq G] (hp : p ≠ ⊤)
    {f : G → StrongDual 𝕜 X} {τ : G → X} :
    IsPUSF 𝕜 p f τ ↔
      ∃ (U : X →ₗᵢ[𝕜] lp (fun _ : G ↦ 𝕜) p) (V : lp (fun _ : G ↦ 𝕜) p →L[𝕜] X),
        V.comp U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 X ∧
          (∀ g, f g = (lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g).comp U.toContinuousLinearMap) ∧
          (∀ g, τ g = V (lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜))) := by
  constructor
  · intro hf
    refine ⟨hf.analysisOp, hf.synthesisOp, hf.synthesisOp_comp_analysisOp, ?_, ?_⟩
    · intro g
      ext x
      exact (hf.analysisOp_apply x g).symm
    · intro g
      exact (hf.synthesisOp_single_one g).symm
  · rintro ⟨U, V, hVU, hf, hτ⟩
    have hVsum : ∀ a : lp (fun _ : G ↦ 𝕜) p, HasSum (fun g ↦ a g • τ g) (V a) := by
      intro a
      have hsingle := V.hasSum (lp.hasSum_single hp a)
      refine hsingle.congr_fun fun g ↦ ?_
      have hsmul : lp.single (E := fun _ : G ↦ 𝕜) p g (a g) =
          a g • lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsmul, map_smul, hτ g]
    have hfx : ∀ x g, U x g = f g x := fun x g ↦ by
      rw [hf g]; rfl
    refine ⟨fun x ↦ ?_, ⟨U, hfx⟩, ⟨V, hVsum⟩⟩
    have hre : V (U x) = x := by
      have := DFunLike.congr_fun hVU x
      simpa using this
    simpa only [hfx, hre] using hVsum (U x)

end PUSFTheorems

/-! ### Positive and negative witnesses -/

section Witnesses

variable {𝕜 G X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The standard coordinate functionals `lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p` and standard basis
vectors `lp.single p g 1` form a $p$-USF on `ℓᵖ(G, 𝕜)` for every `1 ≤ p < ∞`. -/
theorem isPUSF_lp_standard [DecidableEq G] (hp : p ≠ ⊤) :
    IsPUSF 𝕜 p (fun g : G ↦ lp.evalCLM 𝕜 (fun _ : G ↦ 𝕜) p g)
      (fun g : G ↦ lp.single (E := fun _ : G ↦ 𝕜) p g (1 : 𝕜)) := by
  rw [isPUSF_iff_exists_isometry_retraction hp]
  refine ⟨LinearIsometry.id, ContinuousLinearMap.id 𝕜 (lp (fun _ : G ↦ 𝕜) p), ?_, ?_, ?_⟩
  · ext a; rfl
  · intro g; ext a; rfl
  · intro g; rfl

/-- The zero pair `(0, 0)` is never a $p$-USF on a nontrivial normed space `X`. -/
theorem not_isPUSF_zero [Nontrivial X] :
    ¬ IsPUSF 𝕜 p (fun _ : G ↦ (0 : StrongDual 𝕜 X)) (fun _ : G ↦ (0 : X)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hsum : HasSum (fun _ : G ↦ (0 : X)) x := by
    simpa using h.1 x
  exact hx (hsum.unique hasSum_zero)

end Witnesses

end Papers.arxiv_2305_01499

end
