module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, Pete
   Casazza, Sigrid Heineken, Clara Hollomey, Patricia Morillas, Mitra Shamsabadi, "A Survey of
   Fusion Frames in Hilbert Spaces", arXiv:2303.01202 (v1), https://arxiv.org/abs/2303.01202,
   DOI: https://doi.org/10.1007/978-3-031-41130-4_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.GeneralizedFrame.Operators
public import PaperLib.Analysis.GeneralizedFrame.DualCascade
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import TauCeti.Analysis.Fredholm.Adjoint

/-!
# Core Definitions for Fusion Frames in Hilbert Spaces

Canonical definitions and basic API for the survey *A Survey of Fusion Frames in Hilbert Spaces*
(`arXiv:2303.01202v1`), built directly on `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- Hilbert direct sums (`HilbertDirectSum`, `SubspaceDirectSum`, `AmbientDirectSum`,
  `directSumSubmodule`, `subspaceDirectSumSubmodule`).
- Classical frame notions (`IsFrameSeqWithBounds`, `IsFrameSeq`, `IsTightFrameSeqWithBound`,
  `IsTightFrameSeq`, `IsParsevalFrameSeq`, `IsExactFrame`, `IsVectorSynthesisOp`,
  `IsVectorAnalysisOp`, `IsVectorFrameOp`).
- Fusion frames, sequences, and systems (`IsSemiNormalizedWeights`, `IsBesselFusionSeqWithBound`,
  `IsBesselFusionSeq`, `IsFusionFrameWithBounds`, `IsFusionFrame`, `IsTightFusionFrameWithBound`,
  `IsTightFusionFrame`, `IsParsevalFusionFrame`, `IsExactFusionFrame`,
  `IsFusionFrameSeqWithBounds`, `IsFusionFrameSeq`, `IsTightFusionFrameSeqWithBound`,
  `IsTightFusionFrameSeq`, `IsParsevalFusionFrameSeq`, `IsFusionFrameSystem`,
  `IsBesselFusionSystem`).
- Fusion frame operators (`IsFusionSynthesisOp`, `IsFusionAnalysisOp`, `IsFusionFrameOp`,
  `fusionAnalysisCLM`, `fusionSynthesisCLM`, `fusionFrameCLM`, `fusionFrameEquiv`).
- Operators on Hilbert direct sums (`coordCLM`, `coordAdjointCLM`, `coordProjCLM`,
  `opMatrixEntry`, `IsBlockDiagOp`, `IsCompPreservingOp`).
- Fusion Riesz bases and decompositions (`subspaceGFamily`, `IsFusionRieszBasisWithBounds`,
  `IsFusionRieszBasis`, `IsOrthonormalFusionBasis`, `IsRieszDecomposition`,
  `IsMinimalSubspaceFamily`).
- $Q$-dual fusion frames and dual fusion frame systems (`IsQDualFusionFrame`,
  `IsBlockDiagDualFusionFrame`, `IsCompPreservingDualFusionFrame`, `IsDualFusionFrameSystem`,
  `IsCompPreservingDualFusionFrameSystem`).

## Source correspondence

Corresponds to Definitions `\ref{framenotions}`, `\ref{fusionframedef}`,
`\ref{def:fusionframeseystem}`, `\ref{DefFRB}`, `\ref{D dual fusion frame}`,
`\ref{D bd and cp dual fusion frame}`, `\ref{D dual fusion frame system}`, and the operator and
direct-sum definitions in Sections 2–6 of `Main.tex`
(`arXiv:2303.01202v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace ENNReal NNReal lp

namespace FusionFrame

/-- The weighted orthogonal projection g-family `i ↦ (v i : 𝕜) • (V i).starProjection` associated
to a family of subspaces `V` with weights `v`. -/
@[expose] def fusionGFamily {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (i : I) : H →L[𝕜] H :=
  (v i : 𝕜) • (V i).starProjection

/-- Definitional equation for `FusionFrame.fusionGFamily`. -/
theorem fusionGFamily_def {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (i : I) :
    fusionGFamily V v i = (v i : 𝕜) • (V i).starProjection := by rfl

/-- Evaluation of `FusionFrame.fusionGFamily`. -/
@[simp] theorem fusionGFamily_apply {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (i : I) (x : H) :
    fusionGFamily V v i x = (v i : 𝕜) • (V i).starProjection x := by rfl

end FusionFrame

namespace Papers.arxiv_2303_01202

/-! ### Hilbert Direct Sums -/

section DirectSumDefs

/-- Hilbert direct sum `(∑_{i ∈ I} ⊕ V_i)_{ℓ²}` of a family of normed/Hilbert spaces. -/
abbrev HilbertDirectSum {I : Type*} (V : I → Type*) [∀ i, NormedAddCommGroup (V i)] := lp V 2

/-- Hilbert direct sum `K_V^2 = (∑_{i ∈ I} ⊕ V_i)_{ℓ²}` of a family of submodules of `H`. -/
abbrev SubspaceDirectSum {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : I → Submodule 𝕜 H) :=
  lp (fun i ↦ ↥(V i)) 2

/-- Ambient Hilbert direct sum `K_H^2 = (∑_{i ∈ I} ⊕ H)_{ℓ²}`. -/
abbrev AmbientDirectSum (H I : Type*) [NormedAddCommGroup H] := lp (fun _ : I ↦ H) 2

/-- Submodule of `lp V 2` consisting of sequences `(f_i)_{i ∈ I}` with `f_i ∈ U_i` for all `i`. -/
@[expose]
def directSumSubmodule {𝕜 I : Type*} [RCLike 𝕜] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
    (U : ∀ i, Submodule 𝕜 (V i)) : Submodule 𝕜 (lp V 2) where
  carrier := {f : lp V 2 | ∀ i, f i ∈ U i}
  zero_mem' i := by simp
  add_mem' {f g} hf hg i := by simpa using (U i).add_mem (hf i) (hg i)
  smul_mem' c {f} hf i := by simpa using (U i).smul_mem c (hf i)

/-- Membership characterization for `directSumSubmodule`. -/
@[simp] theorem mem_directSumSubmodule_iff {𝕜 I : Type*} [RCLike 𝕜] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
    {U : ∀ i, Submodule 𝕜 (V i)} {f : lp V 2} :
    f ∈ directSumSubmodule U ↔ ∀ i, f i ∈ U i := Iff.rfl

/-- Canonical embedding of `K_V^2` as the submodule `{f ∈ K_H^2 | ∀ i, f i ∈ V i}` of `K_H^2`. -/
abbrev subspaceDirectSumSubmodule {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (V : I → Submodule 𝕜 H) : Submodule 𝕜 (AmbientDirectSum H I) :=
  directSumSubmodule V

end DirectSumDefs

/-! ### Classical Frame Notions (Section 2) -/

section ClassicalFrameDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A family `φ : I → H` is an `(A, B)`-frame sequence if it is an `(A, B)`-frame for the
closure of its linear span. -/
def IsFrameSeqWithBounds (φ : I → H) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame 𝕜
    (fun i : I ↦ (⟨φ i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
      ↥(Submodule.span 𝕜 (Set.range φ)).topologicalClosure)) A B

variable (𝕜) in
/-- Definitional equation for `IsFrameSeqWithBounds`. -/
theorem isFrameSeqWithBounds_def (φ : I → H) (A B : ℝ) :
    IsFrameSeqWithBounds 𝕜 φ A B = InnerProductSpace.IsHilbertFrame 𝕜
      (fun i : I ↦ (⟨φ i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        ↥(Submodule.span 𝕜 (Set.range φ)).topologicalClosure)) A B := by rfl

/-- Characterization of `IsFrameSeqWithBounds`. -/
@[simp] theorem isFrameSeqWithBounds_iff {φ : I → H} {A B : ℝ} :
    IsFrameSeqWithBounds 𝕜 φ A B ↔ InnerProductSpace.IsHilbertFrame 𝕜
      (fun i : I ↦ (⟨φ i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        ↥(Submodule.span 𝕜 (Set.range φ)).topologicalClosure)) A B := by rfl

variable (𝕜) in
/-- A family `φ : I → H` is a frame sequence if it admits frame sequence bounds `(A, B)`. -/
def IsFrameSeq (φ : I → H) : Prop :=
  ∃ A B, IsFrameSeqWithBounds 𝕜 φ A B

variable (𝕜) in
/-- Definitional equation for `IsFrameSeq`. -/
theorem isFrameSeq_def (φ : I → H) :
    IsFrameSeq 𝕜 φ = ∃ A B, IsFrameSeqWithBounds 𝕜 φ A B := by rfl

/-- Characterization of `IsFrameSeq`. -/
@[simp] theorem isFrameSeq_iff {φ : I → H} :
    IsFrameSeq 𝕜 φ ↔ ∃ A B, IsFrameSeqWithBounds 𝕜 φ A B := by rfl

variable (𝕜) in
/-- An `A`-tight frame sequence. -/
def IsTightFrameSeqWithBound (φ : I → H) (A : ℝ) : Prop :=
  IsFrameSeqWithBounds 𝕜 φ A A

/-- Characterization of `IsTightFrameSeqWithBound`. -/
@[simp] theorem isTightFrameSeqWithBound_iff {φ : I → H} {A : ℝ} :
    IsTightFrameSeqWithBound 𝕜 φ A ↔ IsFrameSeqWithBounds 𝕜 φ A A := by rfl

variable (𝕜) in
/-- A tight frame sequence. -/
def IsTightFrameSeq (φ : I → H) : Prop :=
  ∃ A, IsTightFrameSeqWithBound 𝕜 φ A

/-- Characterization of `IsTightFrameSeq`. -/
@[simp] theorem isTightFrameSeq_iff {φ : I → H} :
    IsTightFrameSeq 𝕜 φ ↔ ∃ A, IsTightFrameSeqWithBound 𝕜 φ A := by rfl

variable (𝕜) in
/-- A Parseval frame sequence. -/
def IsParsevalFrameSeq (φ : I → H) : Prop :=
  IsFrameSeqWithBounds 𝕜 φ 1 1

/-- Characterization of `IsParsevalFrameSeq`. -/
@[simp] theorem isParsevalFrameSeq_iff {φ : I → H} :
    IsParsevalFrameSeq 𝕜 φ ↔ IsFrameSeqWithBounds 𝕜 φ 1 1 := by rfl

variable (𝕜) in
/-- An exact frame is a frame that ceases to be a frame upon removing any single vector. -/
def IsExactFrame (φ : I → H) : Prop :=
  (∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ∧
    ∀ k : I, ¬ ∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 (fun i : {i : I // i ≠ k} ↦ φ i.1) A B

variable (𝕜) in
/-- Definitional equation for `IsExactFrame`. -/
theorem isExactFrame_def (φ : I → H) : IsExactFrame 𝕜 φ =
    ((∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ∧
      ∀ k : I, ¬ ∃ A B,
        InnerProductSpace.IsHilbertFrame 𝕜 (fun i : {i : I // i ≠ k} ↦ φ i.1) A B) := by rfl

/-- Characterization of `IsExactFrame`. -/
@[simp] theorem isExactFrame_iff {φ : I → H} : IsExactFrame 𝕜 φ ↔
    (∃ A B, InnerProductSpace.IsHilbertFrame 𝕜 φ A B) ∧
      ∀ k : I, ¬ ∃ A B,
        InnerProductSpace.IsHilbertFrame 𝕜 (fun i : {i : I // i ≠ k} ↦ φ i.1) A B := by rfl

variable (𝕜) in
/-- `D : ℓ²(I) →L[𝕜] H` is the synthesis operator of `φ : I → H` if `D c = ∑' i, c i • φ i`
(unconditionally) for every `c ∈ ℓ²(I)`. -/
def IsVectorSynthesisOp (φ : I → H) (D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H) : Prop :=
  ∀ c : lp (fun _ : I ↦ 𝕜) 2, HasSum (fun i ↦ c i • φ i) (D c)

/-- Characterization of `IsVectorSynthesisOp`. -/
@[simp] theorem isVectorSynthesisOp_iff {φ : I → H} {D : lp (fun _ : I ↦ 𝕜) 2 →L[𝕜] H} :
    IsVectorSynthesisOp 𝕜 φ D ↔ ∀ c : lp (fun _ : I ↦ 𝕜) 2, HasSum (fun i ↦ c i • φ i) (D c) :=
  by rfl

variable (𝕜) in
/-- `C : H →L[𝕜] ℓ²(I)` is the analysis operator of `φ : I → H` if `(C x) i = ⟪φ i, x⟫_𝕜`
for all `x : H` and `i : I`. -/
def IsVectorAnalysisOp (φ : I → H) (C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2) : Prop :=
  ∀ (x : H) (i : I), (C x : I → 𝕜) i = ⟪φ i, x⟫_𝕜

/-- Characterization of `IsVectorAnalysisOp`. -/
@[simp] theorem isVectorAnalysisOp_iff {φ : I → H} {C : H →L[𝕜] lp (fun _ : I ↦ 𝕜) 2} :
    IsVectorAnalysisOp 𝕜 φ C ↔ ∀ (x : H) (i : I), (C x : I → 𝕜) i = ⟪φ i, x⟫_𝕜 := by rfl

variable (𝕜) in
/-- `S : H →L[𝕜] H` is the frame operator of `φ : I → H` if `S x = ∑' i, ⟪φ i, x⟫_𝕜 • φ i`
(unconditionally) for every `x : H`. -/
def IsVectorFrameOp (φ : I → H) (S : H →L[𝕜] H) : Prop :=
  ∀ x : H, HasSum (fun i ↦ ⟪φ i, x⟫_𝕜 • φ i) (S x)

/-- Characterization of `IsVectorFrameOp`. -/
@[simp] theorem isVectorFrameOp_iff {φ : I → H} {S : H →L[𝕜] H} :
    IsVectorFrameOp 𝕜 φ S ↔ ∀ x : H, HasSum (fun i ↦ ⟪φ i, x⟫_𝕜 • φ i) (S x) := by rfl

end ClassicalFrameDefs

/-! ### Fusion Frames, Sequences, and Systems (Section 3) -/

section WeightDefs

/-- A family of weights `(w_i)_{i ∈ I}` is semi-normalized with constants `0 < m ≤ M` if
`m ≤ w_i ≤ M` for all `i ∈ I`. -/
def IsSemiNormalizedWeights {I : Type*} (w : I → ℝ) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧ ∀ i, m ≤ w i ∧ w i ≤ M

/-- Characterization of `IsSemiNormalizedWeights`. -/
@[simp] theorem isSemiNormalizedWeights_iff {I : Type*} {w : I → ℝ} {m M : ℝ} :
    IsSemiNormalizedWeights w m M ↔ 0 < m ∧ m ≤ M ∧ ∀ i, m ≤ w i ∧ w i ≤ M := by rfl

end WeightDefs

section FusionFrameDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Subspaces
variable (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)

/-- `(V, v)` is a Bessel fusion sequence with Bessel fusion bound `B > 0` if `v_i > 0` for all `i`
and `∑' i, v_i ^ 2 * ‖π_{V_i} f‖ ^ 2 ≤ B * ‖f‖ ^ 2` for all `f : H`. -/
def IsBesselFusionSeqWithBound (B : ℝ) : Prop :=
  0 < B ∧ (∀ i, 0 < v i) ∧ InnerProductSpace.IsGBesselWithBound (FusionFrame.fusionGFamily V v) B

/-- Definitional equation for `IsBesselFusionSeqWithBound`. -/
theorem isBesselFusionSeqWithBound_def (B : ℝ) :
    IsBesselFusionSeqWithBound V v B =
      (0 < B ∧ (∀ i, 0 < v i) ∧
        InnerProductSpace.IsGBesselWithBound (FusionFrame.fusionGFamily V v) B) := by rfl

/-- Characterization of `IsBesselFusionSeqWithBound`. -/
@[simp] theorem isBesselFusionSeqWithBound_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {B : ℝ} :
    IsBesselFusionSeqWithBound V v B ↔
      0 < B ∧ (∀ i, 0 < v i) ∧
        InnerProductSpace.IsGBesselWithBound (FusionFrame.fusionGFamily V v) B := by rfl

/-- `(V, v)` is a Bessel fusion sequence if it admits some Bessel fusion bound `B > 0`. -/
def IsBesselFusionSeq : Prop := ∃ B, IsBesselFusionSeqWithBound V v B

/-- Characterization of `IsBesselFusionSeq`. -/
@[simp] theorem isBesselFusionSeq_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsBesselFusionSeq V v ↔ ∃ B, IsBesselFusionSeqWithBound V v B := by rfl

/-- `(V, v)` is a fusion frame for `H` with fusion frame bounds `0 < A ≤ B` if `v_i > 0` for
all `i` and `A * ‖f‖ ^ 2 ≤ ∑' i, v_i ^ 2 * ‖π_{V_i} f‖ ^ 2 ≤ B * ‖f‖ ^ 2` for all `f : H`. -/
def IsFusionFrameWithBounds (A B : ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ InnerProductSpace.IsGFrameWithBounds (FusionFrame.fusionGFamily V v) A B

/-- Definitional equation for `IsFusionFrameWithBounds`. -/
theorem isFusionFrameWithBounds_def (A B : ℝ) :
    IsFusionFrameWithBounds V v A B =
      ((∀ i, 0 < v i) ∧
        InnerProductSpace.IsGFrameWithBounds (FusionFrame.fusionGFamily V v) A B) := by rfl

/-- Characterization of `IsFusionFrameWithBounds`. -/
@[simp] theorem isFusionFrameWithBounds_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ} :
    IsFusionFrameWithBounds V v A B ↔
      (∀ i, 0 < v i) ∧
        InnerProductSpace.IsGFrameWithBounds (FusionFrame.fusionGFamily V v) A B := by rfl

/-- `(V, v)` is a fusion frame for `H` if it admits fusion frame bounds `(A, B)`. -/
def IsFusionFrame : Prop := ∃ A B, IsFusionFrameWithBounds V v A B

/-- Characterization of `IsFusionFrame`. -/
@[simp] theorem isFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsFusionFrame V v ↔ ∃ A B, IsFusionFrameWithBounds V v A B := by rfl

/-- `(V, v)` is an `A`-tight fusion frame for `H`. -/
def IsTightFusionFrameWithBound (A : ℝ) : Prop := IsFusionFrameWithBounds V v A A

/-- Characterization of `IsTightFusionFrameWithBound`. -/
@[simp] theorem isTightFusionFrameWithBound_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A : ℝ} :
    IsTightFusionFrameWithBound V v A ↔ IsFusionFrameWithBounds V v A A := by rfl

/-- `(V, v)` is a tight fusion frame for `H`. -/
def IsTightFusionFrame : Prop := ∃ A, IsTightFusionFrameWithBound V v A

/-- Characterization of `IsTightFusionFrame`. -/
@[simp] theorem isTightFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsTightFusionFrame V v ↔ ∃ A, IsTightFusionFrameWithBound V v A := by rfl

/-- `(V, v)` is a Parseval fusion frame for `H`. -/
def IsParsevalFusionFrame : Prop := IsFusionFrameWithBounds V v 1 1

/-- Characterization of `IsParsevalFusionFrame`. -/
@[simp] theorem isParsevalFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsParsevalFusionFrame V v ↔ IsFusionFrameWithBounds V v 1 1 := by rfl

/-- `(V, v)` is an exact fusion frame if it is a fusion frame that ceases to be a fusion frame
whenever any single component `(V_k, v_k)` is removed. -/
def IsExactFusionFrame : Prop :=
  IsFusionFrame V v ∧
    ∀ k : I, ¬ IsFusionFrame (fun i : {i : I // i ≠ k} ↦ V i.1) (fun i ↦ v i.1)

/-- Characterization of `IsExactFusionFrame`. -/
@[simp] theorem isExactFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsExactFusionFrame V v ↔
      IsFusionFrame V v ∧
        ∀ k : I, ¬ IsFusionFrame (fun i : {i : I // i ≠ k} ↦ V i.1) (fun i ↦ v i.1) := by rfl

/-- `(V, v)` is a fusion frame sequence with bounds `(A, B)` if `0 < A ≤ B`, `v_i > 0`, and
the fusion frame inequalities hold for all `f ∈ (⨆ i, V i).topologicalClosure`. -/
def IsFusionFrameSeqWithBounds (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ (∀ i, 0 < v i) ∧
    ∀ f ∈ (⨆ i, V i).topologicalClosure,
      Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Characterization of `IsFusionFrameSeqWithBounds`. -/
@[simp] theorem isFusionFrameSeqWithBounds_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A B : ℝ} :
    IsFusionFrameSeqWithBounds V v A B ↔
      0 < A ∧ A ≤ B ∧ (∀ i, 0 < v i) ∧
        ∀ f ∈ (⨆ i, V i).topologicalClosure,
          Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
            A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
            (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- `(V, v)` is a fusion frame sequence if it admits fusion frame sequence bounds `(A, B)`. -/
def IsFusionFrameSeq : Prop := ∃ A B, IsFusionFrameSeqWithBounds V v A B

/-- Characterization of `IsFusionFrameSeq`. -/
@[simp] theorem isFusionFrameSeq_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsFusionFrameSeq V v ↔ ∃ A B, IsFusionFrameSeqWithBounds V v A B := by rfl

/-- `(V, v)` is an `A`-tight fusion frame sequence. -/
def IsTightFusionFrameSeqWithBound (A : ℝ) : Prop := IsFusionFrameSeqWithBounds V v A A

/-- Characterization of `IsTightFusionFrameSeqWithBound`. -/
@[simp] theorem isTightFusionFrameSeqWithBound_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {A : ℝ} :
    IsTightFusionFrameSeqWithBound V v A ↔ IsFusionFrameSeqWithBounds V v A A := by rfl

/-- `(V, v)` is a tight fusion frame sequence. -/
def IsTightFusionFrameSeq : Prop := ∃ A, IsTightFusionFrameSeqWithBound V v A

/-- Characterization of `IsTightFusionFrameSeq`. -/
@[simp] theorem isTightFusionFrameSeq_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsTightFusionFrameSeq V v ↔ ∃ A, IsTightFusionFrameSeqWithBound V v A := by rfl

/-- `(V, v)` is a Parseval fusion frame sequence. -/
def IsParsevalFusionFrameSeq : Prop := IsFusionFrameSeqWithBounds V v 1 1

/-- Characterization of `IsParsevalFusionFrameSeq`. -/
@[simp] theorem isParsevalFusionFrameSeq_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} :
    IsParsevalFusionFrameSeq V v ↔ IsFusionFrameSeqWithBounds V v 1 1 := by rfl

/-- `(V, v, φ)` is a Bessel fusion system if `(V, v)` is a Bessel fusion sequence and each
`φ i : J i → ↥(V i)` is a frame for `V i` with uniform frame bounds `0 < A ≤ A_i ≤ B_i ≤ B`. -/
def IsBesselFusionSystem {J : I → Type*} (φ : ∀ i, J i → ↥(V i)) : Prop :=
  IsBesselFusionSeq V v ∧
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ i, ∃ Aᵢ Bᵢ : ℝ, A ≤ Aᵢ ∧ Bᵢ ≤ B ∧ InnerProductSpace.IsHilbertFrame 𝕜 (φ i) Aᵢ Bᵢ

/-- Characterization of `IsBesselFusionSystem`. -/
@[simp] theorem isBesselFusionSystem_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {J : I → Type*} {φ : ∀ i, J i → ↥(V i)} :
    IsBesselFusionSystem V v φ ↔
      IsBesselFusionSeq V v ∧
        ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
          ∀ i, ∃ Aᵢ Bᵢ : ℝ, A ≤ Aᵢ ∧ Bᵢ ≤ B ∧ InnerProductSpace.IsHilbertFrame 𝕜 (φ i) Aᵢ Bᵢ :=
  by rfl

/-- `(V, v, φ)` is a fusion frame system if `(V, v)` is a fusion frame and each
`φ i : J i → ↥(V i)` is a frame for `V i` with uniform frame bounds `0 < A ≤ A_i ≤ B_i ≤ B`. -/
def IsFusionFrameSystem {J : I → Type*} (φ : ∀ i, J i → ↥(V i)) : Prop :=
  IsFusionFrame V v ∧
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ i, ∃ Aᵢ Bᵢ : ℝ, A ≤ Aᵢ ∧ Bᵢ ≤ B ∧ InnerProductSpace.IsHilbertFrame 𝕜 (φ i) Aᵢ Bᵢ

/-- Characterization of `IsFusionFrameSystem`. -/
@[simp] theorem isFusionFrameSystem_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {J : I → Type*} {φ : ∀ i, J i → ↥(V i)} :
    IsFusionFrameSystem V v φ ↔
      IsFusionFrame V v ∧
        ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
          ∀ i, ∃ Aᵢ Bᵢ : ℝ, A ≤ Aᵢ ∧ Bᵢ ≤ B ∧ InnerProductSpace.IsHilbertFrame 𝕜 (φ i) Aᵢ Bᵢ :=
  by rfl

end Subspaces

end FusionFrameDefs

/-! ### Fusion Frame Operators (Section 3) -/

section FusionOperatorDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)

/-- `D : K_H^2 →L[𝕜] H` is the fusion synthesis operator of `(V, v)` if
`D f = ∑' i, (v i : 𝕜) • (V i).starProjection (f i)` unconditionally for all `f ∈ K_H^2`. -/
def IsFusionSynthesisOp (D : AmbientDirectSum H I →L[𝕜] H) : Prop :=
  ∀ f : AmbientDirectSum H I, HasSum (fun i ↦ (v i : 𝕜) • (V i).starProjection (f i)) (D f)

/-- Characterization of `IsFusionSynthesisOp`. -/
@[simp] theorem isFusionSynthesisOp_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {D : AmbientDirectSum H I →L[𝕜] H} :
    IsFusionSynthesisOp V v D ↔
      ∀ f : AmbientDirectSum H I, HasSum (fun i ↦ (v i : 𝕜) • (V i).starProjection (f i)) (D f) :=
  by rfl

/-- `C : H →L[𝕜] K_H^2` is the fusion analysis operator of `(V, v)` if
`(C x) i = (v i : 𝕜) • (V i).starProjection x` for all `x : H` and `i : I`. -/
def IsFusionAnalysisOp (C : H →L[𝕜] AmbientDirectSum H I) : Prop :=
  ∀ (x : H) (i : I), (C x : I → H) i = (v i : 𝕜) • (V i).starProjection x

/-- Characterization of `IsFusionAnalysisOp`. -/
@[simp] theorem isFusionAnalysisOp_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {C : H →L[𝕜] AmbientDirectSum H I} :
    IsFusionAnalysisOp V v C ↔
      ∀ (x : H) (i : I), (C x : I → H) i = (v i : 𝕜) • (V i).starProjection x := by rfl

/-- `S : H →L[𝕜] H` is the fusion frame operator of `(V, v)` if
`S x = ∑' i, ((v i : 𝕜) ^ 2) • (V i).starProjection x` unconditionally for all `x : H`. -/
def IsFusionFrameOp (S : H →L[𝕜] H) : Prop :=
  ∀ x : H, HasSum (fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection x) (S x)

/-- Characterization of `IsFusionFrameOp`. -/
@[simp] theorem isFusionFrameOp_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {S : H →L[𝕜] H} :
    IsFusionFrameOp V v S ↔
      ∀ x : H, HasSum (fun i ↦ ((v i : 𝕜) ^ 2) • (V i).starProjection x) (S x) := by rfl

/-- Bounded fusion analysis operator `C_V : H →L[𝕜] K_H^2` (defined via `gAnalysisCLM`). -/
noncomputable def fusionAnalysisCLM : H →L[𝕜] AmbientDirectSum H I :=
  InnerProductSpace.gAnalysisCLM (FusionFrame.fusionGFamily V v)

/-- Definitional equation for `fusionAnalysisCLM`. -/
theorem fusionAnalysisCLM_def :
    fusionAnalysisCLM V v = InnerProductSpace.gAnalysisCLM (FusionFrame.fusionGFamily V v) :=
  by rfl

section CompleteOperators
variable [CompleteSpace H]

/-- Bounded fusion synthesis operator `D_V : K_H^2 →L[𝕜] H` (defined via `gSynthesisCLM`). -/
noncomputable def fusionSynthesisCLM : AmbientDirectSum H I →L[𝕜] H :=
  InnerProductSpace.gSynthesisCLM (FusionFrame.fusionGFamily V v)

/-- Definitional equation for `fusionSynthesisCLM`. -/
theorem fusionSynthesisCLM_def :
    fusionSynthesisCLM V v = InnerProductSpace.gSynthesisCLM (FusionFrame.fusionGFamily V v) :=
  by rfl

/-- Bounded fusion frame operator `S_V : H →L[𝕜] H` (defined via `gFrameCLM`). -/
noncomputable def fusionFrameCLM : H →L[𝕜] H :=
  InnerProductSpace.gFrameCLM (FusionFrame.fusionGFamily V v)

/-- Definitional equation for `fusionFrameCLM`. -/
theorem fusionFrameCLM_def :
    fusionFrameCLM V v = InnerProductSpace.gFrameCLM (FusionFrame.fusionGFamily V v) := by rfl

/-- Continuous linear equivalence `H ≃L[𝕜] H` induced by the fusion frame operator `S_V` of a
fusion frame `(V, v)`. -/
noncomputable def fusionFrameEquiv {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection]
    {v : I → ℝ} (hV : IsFusionFrame V v) : H ≃L[𝕜] H :=
  have hg : InnerProductSpace.IsGFrame (FusionFrame.fusionGFamily V v) :=
    let ⟨_, _, _, hAB⟩ := hV; hAB.isGFrame
  InnerProductSpace.gFrameEquiv hg

/-- Underlying continuous linear map of `fusionFrameEquiv`. -/
@[simp] theorem coe_fusionFrameEquiv {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsFusionFrame V v) :
    (fusionFrameEquiv hV : H →L[𝕜] H) = fusionFrameCLM V v := by
  exact InnerProductSpace.coe_gFrameEquiv _

/-- Evaluation of `fusionFrameEquiv`. -/
@[simp] theorem fusionFrameEquiv_apply {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} (hV : IsFusionFrame V v) (x : H) :
    fusionFrameEquiv hV x = fusionFrameCLM V v x := by
  exact InnerProductSpace.gFrameEquiv_apply _ x

end CompleteOperators

end FusionOperatorDefs

/-! ### Operators Between Hilbert Direct Sums (Subsection 3.1) -/

section DirectSumOperatorDefs

section SingleDirectSumOps
variable (𝕜 : Type*) [RCLike 𝕜] {J : Type*} (V : J → Type*)
  [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]

/-- Coordinate projection `C_{V, k} : lp V 2 →L[𝕜] V k`, `f ↦ f k`. -/
noncomputable def coordCLM (k : J) : lp V 2 →L[𝕜] V k :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  lp.evalCLM 𝕜 V 2 k

/-- Evaluation of `coordCLM`. -/
@[simp] theorem coordCLM_apply (k : J) (f : lp V 2) : coordCLM 𝕜 V k f = f k := by rfl

/-- Single-coordinate isometric inclusion `C_{V, k}^* : V k →L[𝕜] lp V 2`. -/
noncomputable def coordAdjointCLM (k : J) : V k →L[𝕜] lp V 2 :=
  (InnerProductSpace.lpFiberInclusion 𝕜 V k).toContinuousLinearMap

/-- Evaluation of `coordAdjointCLM` at the `k`-th coordinate. -/
@[simp] theorem coordAdjointCLM_apply_self (k : J) (x : V k) :
    (coordAdjointCLM 𝕜 V k x) k = x :=
  InnerProductSpace.lpFiberInclusion_apply_self k x

/-- Evaluation of `coordAdjointCLM` off the `k`-th coordinate. -/
@[simp] theorem coordAdjointCLM_apply_ne (k : J) (x : V k) {j : J} (hjk : j ≠ k) :
    (coordAdjointCLM 𝕜 V k x) j = 0 :=
  InnerProductSpace.lpFiberInclusion_apply_ne k x hjk

/-- Coordinate projection endomorphism `M_{V, k} = C_{V, k}^* ∘ C_{V, k} : lp V 2 →L[𝕜] lp V 2`. -/
noncomputable def coordProjCLM (k : J) : lp V 2 →L[𝕜] lp V 2 :=
  (coordAdjointCLM 𝕜 V k).comp (coordCLM 𝕜 V k)

/-- Evaluation of `coordProjCLM` at the `k`-th coordinate. -/
@[simp] theorem coordProjCLM_apply_self (k : J) (f : lp V 2) :
    (coordProjCLM 𝕜 V k f) k = f k := by
  simp [coordProjCLM]

/-- Evaluation of `coordProjCLM` off the `k`-th coordinate. -/
@[simp] theorem coordProjCLM_apply_ne (k : J) (f : lp V 2) {j : J} (hjk : j ≠ k) :
    (coordProjCLM 𝕜 V k f) j = 0 := by
  simp [coordProjCLM, hjk]

end SingleDirectSumOps

section BetweenDirectSums
variable {𝕜 I J : Type*} [RCLike 𝕜]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace 𝕜 (V j)]
  {W : I → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace 𝕜 (W i)]

/-- `(i, j)`-matrix entry `Q_{ij} = C_{W, i} ∘ Q ∘ C_{V, j}^* : V j →L[𝕜] W i` of `Q`. -/
noncomputable def opMatrixEntry (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) : V j →L[𝕜] W i :=
  (coordCLM 𝕜 W i).comp (Q.comp (coordAdjointCLM 𝕜 V j))

/-- Evaluation of `opMatrixEntry`. -/
@[simp] theorem opMatrixEntry_apply (Q : lp V 2 →L[𝕜] lp W 2) (i : I) (j : J) (x : V j) :
    opMatrixEntry Q i j x = Q (coordAdjointCLM 𝕜 V j x) i := by rfl

/-- `Q : lp W 2 →L[𝕜] lp W' 2` (same index set `I`) is block-diagonal if all off-diagonal
matrix entries `Q_{ij}` (`i ≠ j`) vanish. -/
def IsBlockDiagOp {W' : I → Type*} [∀ i, NormedAddCommGroup (W' i)]
    [∀ i, InnerProductSpace 𝕜 (W' i)] (Q : lp W 2 →L[𝕜] lp W' 2) : Prop :=
  ∀ i j : I, i ≠ j → opMatrixEntry Q i j = 0

/-- Characterization of `IsBlockDiagOp`. -/
@[simp] theorem isBlockDiagOp_iff {W' : I → Type*} [∀ i, NormedAddCommGroup (W' i)]
    [∀ i, InnerProductSpace 𝕜 (W' i)] {Q : lp W 2 →L[𝕜] lp W' 2} :
    IsBlockDiagOp Q ↔ ∀ i j : I, i ≠ j → opMatrixEntry Q i j = 0 := by rfl

/-- `Q : lp W 2 →L[𝕜] lp W' 2` is component preserving if it is block-diagonal and each
diagonal block `Q_{ii} : W i →L[𝕜] W' i` is surjective. -/
def IsCompPreservingOp {W' : I → Type*} [∀ i, NormedAddCommGroup (W' i)]
    [∀ i, InnerProductSpace 𝕜 (W' i)] (Q : lp W 2 →L[𝕜] lp W' 2) : Prop :=
  IsBlockDiagOp Q ∧ ∀ i : I, Function.Surjective (opMatrixEntry Q i i)

/-- Characterization of `IsCompPreservingOp`. -/
@[simp] theorem isCompPreservingOp_iff {W' : I → Type*} [∀ i, NormedAddCommGroup (W' i)]
    [∀ i, InnerProductSpace 𝕜 (W' i)] {Q : lp W 2 →L[𝕜] lp W' 2} :
    IsCompPreservingOp Q ↔ IsBlockDiagOp Q ∧ ∀ i : I, Function.Surjective (opMatrixEntry Q i i) :=
  by rfl

end BetweenDirectSums

end DirectSumOperatorDefs

/-! ### Fusion Riesz Bases, Orthonormal Fusion Bases, and Decompositions (Section 4) -/

section FusionRieszDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Fiberwise operator family `i ↦ (v i : 𝕜) • (V i).orthogonalProjectionOnto : H →L[𝕜] V i`
associated to `(V, v)`. -/
noncomputable def subspaceGFamily (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (i : I) : H →L[𝕜] ↥(V i) :=
  (v i : 𝕜) • (V i).orthogonalProjectionOnto

/-- Evaluation of `subspaceGFamily`. -/
@[simp] theorem subspaceGFamily_apply (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (i : I) (x : H) :
    subspaceGFamily V v i x = (v i : 𝕜) • (V i).orthogonalProjectionOnto x := by rfl

/-- `(V, v)` is a fusion Riesz basis for `H` with fusion Riesz bounds `0 < α ≤ β` if
`V_i ≠ ⊥` and `v_i > 0` for all `i`, `(⨆ i, V i).topologicalClosure = ⊤`, and
`α * ∑ i ∈ s, ‖f_i‖ ^ 2 ≤ ‖∑ i ∈ s, v_i f_i‖ ^ 2 ≤ β * ∑ i ∈ s, ‖f_i‖ ^ 2` for all finite
families `f_i ∈ V_i`. -/
def IsFusionRieszBasisWithBounds (V : I → Submodule 𝕜 H) (v : I → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ β ∧ (∀ i, V i ≠ ⊥) ∧ (∀ i, 0 < v i) ∧
    (⨆ i, V i).topologicalClosure = ⊤ ∧
    ∀ (s : Finset I) (f : ∀ i, ↥(V i)),
      α * (∑ i ∈ s, ‖f i‖ ^ 2) ≤ ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ∧
        ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ≤ β * (∑ i ∈ s, ‖f i‖ ^ 2)

/-- Definitional equation for `IsFusionRieszBasisWithBounds`. -/
theorem isFusionRieszBasisWithBounds_def (V : I → Submodule 𝕜 H) (v : I → ℝ) (α β : ℝ) :
    IsFusionRieszBasisWithBounds V v α β =
      (0 < α ∧ α ≤ β ∧ (∀ i, V i ≠ ⊥) ∧ (∀ i, 0 < v i) ∧
        (⨆ i, V i).topologicalClosure = ⊤ ∧
        ∀ (s : Finset I) (f : ∀ i, ↥(V i)),
          α * (∑ i ∈ s, ‖f i‖ ^ 2) ≤ ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ∧
            ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ≤ β * (∑ i ∈ s, ‖f i‖ ^ 2)) := by rfl

/-- Characterization of `IsFusionRieszBasisWithBounds`. -/
@[simp] theorem isFusionRieszBasisWithBounds_iff {V : I → Submodule 𝕜 H} {v : I → ℝ} {α β : ℝ} :
    IsFusionRieszBasisWithBounds V v α β ↔
      0 < α ∧ α ≤ β ∧ (∀ i, V i ≠ ⊥) ∧ (∀ i, 0 < v i) ∧
        (⨆ i, V i).topologicalClosure = ⊤ ∧
        ∀ (s : Finset I) (f : ∀ i, ↥(V i)),
          α * (∑ i ∈ s, ‖f i‖ ^ 2) ≤ ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ∧
            ‖∑ i ∈ s, (v i : 𝕜) • (f i : H)‖ ^ 2 ≤ β * (∑ i ∈ s, ‖f i‖ ^ 2) := by rfl

/-- `(V, v)` is a fusion Riesz basis for `H` if it admits fusion Riesz bounds `(α, β)`. -/
def IsFusionRieszBasis (V : I → Submodule 𝕜 H) (v : I → ℝ) : Prop :=
  ∃ α β, IsFusionRieszBasisWithBounds V v α β

/-- Characterization of `IsFusionRieszBasis`. -/
@[simp] theorem isFusionRieszBasis_iff {V : I → Submodule 𝕜 H} {v : I → ℝ} :
    IsFusionRieszBasis V v ↔ ∃ α β, IsFusionRieszBasisWithBounds V v α β := by rfl

/-- `(V_i)_{i ∈ I}` is an orthonormal fusion basis for `H` if `V_i ⊥ V_j` for all `i ≠ j` and
`∑' i, π_{V_i} f = f` unconditionally for every `f : H`. -/
def IsOrthonormalFusionBasis (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] : Prop :=
  Pairwise (Function.onFun Submodule.IsOrtho V) ∧
    ∀ f : H, HasSum (fun i ↦ (V i).starProjection f) f

/-- Characterization of `IsOrthonormalFusionBasis`. -/
@[simp] theorem isOrthonormalFusionBasis_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] :
    IsOrthonormalFusionBasis V ↔
      Pairwise (Function.onFun Submodule.IsOrtho V) ∧
        ∀ f : H, HasSum (fun i ↦ (V i).starProjection f) f := by rfl

/-- `(V_i)_{i ∈ I}` is a Riesz decomposition of `H` if every `f : H` has a unique representation
`f = ∑' i, f_i` (unconditionally) with `f_i ∈ V_i`. -/
def IsRieszDecomposition (V : I → Submodule 𝕜 H) : Prop :=
  ∀ f : H, ∃! u : ∀ i, ↥(V i), HasSum (fun i ↦ (u i : H)) f

/-- Characterization of `IsRieszDecomposition`. -/
@[simp] theorem isRieszDecomposition_iff {V : I → Submodule 𝕜 H} :
    IsRieszDecomposition V ↔ ∀ f : H, ∃! u : ∀ i, ↥(V i), HasSum (fun i ↦ (u i : H)) f :=
  by rfl

/-- `(V_i)_{i ∈ I}` is minimal if `V_k ∩ closure(span(V_i)_{i ≠ k}) = ⊥` for every `k ∈ I`. -/
def IsMinimalSubspaceFamily (V : I → Submodule 𝕜 H) : Prop :=
  ∀ k : I, V k ⊓ (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure = ⊥

/-- Characterization of `IsMinimalSubspaceFamily`. -/
@[simp] theorem isMinimalSubspaceFamily_iff {V : I → Submodule 𝕜 H} :
    IsMinimalSubspaceFamily V ↔
      ∀ k : I, V k ⊓ (⨆ i : {i : I // i ≠ k}, V i.1).topologicalClosure = ⊥ := by rfl

end FusionRieszDefs

/-! ### Duality in Fusion Frame Theory (Section 6) -/

section DualityDefs

variable {𝕜 H I : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- `(W, w)` is a `Q`-dual fusion frame of `(V, v)` if both are fusion frames for `H`,
`Q : K_H^2 →L[𝕜] K_H^2`, and `D_W ∘ Q ∘ C_V = id_H`. -/
def IsQDualFusionFrame (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I) : Prop :=
  IsFusionFrame V v ∧ IsFusionFrame W w ∧
    (fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v)) = 1

/-- Characterization of `IsQDualFusionFrame`. -/
@[simp] theorem isQDualFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {W : I → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I} :
    IsQDualFusionFrame V v W w Q ↔
      IsFusionFrame V v ∧ IsFusionFrame W w ∧
        (fusionSynthesisCLM W w).comp (Q.comp (fusionAnalysisCLM V v)) = 1 := by rfl

/-- `(W, w)` is a block-diagonal `Q`-dual fusion frame of `(V, v)` if `Q` is block-diagonal
and `W` is a `Q`-dual fusion frame of `V`. -/
def IsBlockDiagDualFusionFrame (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I) : Prop :=
  IsBlockDiagOp Q ∧ IsQDualFusionFrame V v W w Q

/-- Characterization of `IsBlockDiagDualFusionFrame`. -/
@[simp] theorem isBlockDiagDualFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {W : I → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I} :
    IsBlockDiagDualFusionFrame V v W w Q ↔
      IsBlockDiagOp Q ∧ IsQDualFusionFrame V v W w Q := by rfl

/-- `(W, w)` is a component-preserving `Q`-dual fusion frame of `(V, v)` if `W` is a `Q`-dual
fusion frame of `V` and `Q (M_j K_V^2) = M_j K_W^2` for every `j ∈ I`. -/
def IsCompPreservingDualFusionFrame (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : I → ℝ) (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I) : Prop :=
  IsQDualFusionFrame V v W w Q ∧
    ∀ j : I,
      LinearMap.range ((Q.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) j)).comp
        (subspaceDirectSumSubmodule V).subtypeL).toLinearMap =
      LinearMap.range ((coordProjCLM 𝕜 (fun _ : I ↦ H) j).comp
        (subspaceDirectSumSubmodule W).subtypeL).toLinearMap

/-- Characterization of `IsCompPreservingDualFusionFrame`. -/
@[simp] theorem isCompPreservingDualFusionFrame_iff {V : I → Submodule 𝕜 H}
    [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ} {W : I → Submodule 𝕜 H}
    [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I} :
    IsCompPreservingDualFusionFrame V v W w Q ↔
      IsQDualFusionFrame V v W w Q ∧
        ∀ j : I,
          LinearMap.range ((Q.comp (coordProjCLM 𝕜 (fun _ : I ↦ H) j)).comp
            (subspaceDirectSumSubmodule V).subtypeL).toLinearMap =
          LinearMap.range ((coordProjCLM 𝕜 (fun _ : I ↦ H) j).comp
            (subspaceDirectSumSubmodule W).subtypeL).toLinearMap := by rfl

/-- `(W, w, ψ)` is a dual fusion frame system of `(V, v, φ)` if both are fusion frame systems
and `(W, w)` is a `Q`-dual fusion frame of `(V, v)` with `Q = ⨁_{i ∈ I} D_{ψ^{(i)}} C_{φ^{(i)}}`
(realized on `K_H^2` via `f_i ↦ D_{ψ^{(i)}} (C_{φ^{(i)}} (π_{V_i} f_i))`). -/
def IsDualFusionFrameSystem {J : I → Type*}
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)
    (φ : ∀ i, J i → ↥(V i))
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (ψ : ∀ i, J i → ↥(W i)) : Prop :=
  IsFusionFrameSystem V v φ ∧ IsFusionFrameSystem W w ψ ∧
    ∃ Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I,
      IsQDualFusionFrame V v W w Q ∧ IsBlockDiagOp Q ∧
        ∀ i : I, opMatrixEntry Q i i =
          InnerProductSpace.gMixedFrameCLM
            (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
            (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H)))

/-- Characterization of `IsDualFusionFrameSystem`. -/
@[simp] theorem isDualFusionFrameSystem_iff {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {ψ : ∀ i, J i → ↥(W i)} :
    IsDualFusionFrameSystem V v φ W w ψ ↔
      IsFusionFrameSystem V v φ ∧ IsFusionFrameSystem W w ψ ∧
        ∃ Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I,
          IsQDualFusionFrame V v W w Q ∧ IsBlockDiagOp Q ∧
            ∀ i : I, opMatrixEntry Q i i =
              InnerProductSpace.gMixedFrameCLM
                (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
                (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H))) := by rfl

/-- `(W, w, ψ)` is a component-preserving dual fusion frame system of `(V, v, φ)` if it is a
dual fusion frame system whose block-diagonal operator `Q = ⨁_{i ∈ I} D_{ψ^{(i)}} C_{φ^{(i)}}`
maps `M_j K_V^2` onto `M_j K_W^2` for every `j ∈ I`. -/
def IsCompPreservingDualFusionFrameSystem {J : I → Type*}
    (V : I → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : I → ℝ)
    (φ : ∀ i, J i → ↥(V i))
    (W : I → Submodule 𝕜 H) [∀ i, (W i).HasOrthogonalProjection] (w : I → ℝ)
    (ψ : ∀ i, J i → ↥(W i)) : Prop :=
  IsFusionFrameSystem V v φ ∧ IsFusionFrameSystem W w ψ ∧
    ∃ Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I,
      IsCompPreservingDualFusionFrame V v W w Q ∧ IsBlockDiagOp Q ∧
        ∀ i : I, opMatrixEntry Q i i =
          InnerProductSpace.gMixedFrameCLM
            (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
            (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H)))

/-- Characterization of `IsCompPreservingDualFusionFrameSystem`. -/
@[simp] theorem isCompPreservingDualFusionFrameSystem_iff {J : I → Type*}
    {V : I → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : I → ℝ}
    {φ : ∀ i, J i → ↥(V i)}
    {W : I → Submodule 𝕜 H} [∀ i, (W i).HasOrthogonalProjection] {w : I → ℝ}
    {ψ : ∀ i, J i → ↥(W i)} :
    IsCompPreservingDualFusionFrameSystem V v φ W w ψ ↔
      IsFusionFrameSystem V v φ ∧ IsFusionFrameSystem W w ψ ∧
        ∃ Q : AmbientDirectSum H I →L[𝕜] AmbientDirectSum H I,
          IsCompPreservingDualFusionFrame V v W w Q ∧ IsBlockDiagOp Q ∧
            ∀ i : I, opMatrixEntry Q i i =
              InnerProductSpace.gMixedFrameCLM
                (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (ψ i j : H)))
                (InnerProductSpace.scalarGFamily 𝕜 (fun j ↦ (φ i j : H))) := by rfl

end DualityDefs

end Papers.arxiv_2303_01202
