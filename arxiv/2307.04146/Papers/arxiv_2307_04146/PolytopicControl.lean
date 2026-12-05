module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Houska, "Intrinsic Separation
   Principles", arXiv:2307.04146 (v1), https://arxiv.org/abs/2307.04146. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04146.DualControl
public import Papers.arxiv_2307_04146.PolytopicEnsemble
public import Mathlib.Data.EReal.Basic

/-!
# Polytopic Meta Learning, Dual Control, Complexity, and Rigid Dual MPC

Formalization of Sections 6.3, 6.5, 6.6, and 6.7 of Boris Houska, *Intrinsic Separation
Principles* (`arXiv:2307.04146v1`), under standard Lean axioms. (The Section 6.8 numerical
illustration is formalized in `Papers.arxiv_2307_04146.PolytopicExample`.)

## Main declarations

- Section 6.3: `blockMatrix`,
  `blockVec`, `IsPolytopicSensorEnsemble`, `HasTightBlockIntersection`,
  `polytopicSetFamily_inter_sensorEnsemble_eq`, `polytopicSetFamily_inter_sensorEnsemble_subset`,
  `intersectionRelaxation_without_tightness_counterexample`.
- Section 6.5: `polytopicStepSet`, `polytopic_tube_soundness` (Theorem 3).
- Section 6.6: `IsPolytopicDualControlFeasible`,
  `polytopicDualControlObj`, `dualControl_sound_of_polytopic`, `IsPolytopicInvariantFeasible`,
  `isControlInvariant_of_polytopicInvariant`,
  `isInformationTube_of_polytopicDualControl_with_terminal`,
  `isDualControlFeasible_of_polytopic_with_terminal`,
  `polytopic_qp_terminal_unconstrained_counterexample`.
- Section 6.7: `polytopicOptDim`,
  `polytopicConPaper`, `polytopicConExact`, `rigidTightenedStateSet`, `rigidTightenedInputSet`,
  `IsRigidDualMPCFeasible`, `polytopicFeasible_of_rigidDualMPC`, and the joint 1D control witness
  instantiating Sections 6.3, 6.5, 6.6, and 6.7 simultaneously.
-/

public section

namespace Papers.arxiv_2307_04146

open Set Filter Topology TopologicalSpace Metric
open scoped Matrix

/-! ### Section 6.3: Block matrices and polytopic meta learning -/

section PolytopicMetaLearning

/-- Vertical block matrix `(Z₁ᵀ, Z₂ᵀ)ᵀ : Matrix (Fin (l₁ + l₂)) (Fin m) ℝ`. -/
def blockMatrix {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) : Matrix (Fin (l₁ + l₂)) (Fin m) ℝ :=
  (Matrix.fromRows Z₁ Z₂).submatrix finSumFinEquiv.symm id

/-- Unapplied unfolding of `blockMatrix`. -/
theorem blockMatrix_def {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) :
    blockMatrix Z₁ Z₂ = (Matrix.fromRows Z₁ Z₂).submatrix finSumFinEquiv.symm id := by
  unfold blockMatrix; rfl

/-- Concatenated block vector `(z₁, z₂) : Fin (l₁ + l₂) → ℝ`. -/
def blockVec {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) : Fin (l₁ + l₂) → ℝ :=
  Sum.elim z₁ z₂ ∘ finSumFinEquiv.symm

/-- Unapplied unfolding of `blockVec`. -/
theorem blockVec_def {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) :
    blockVec z₁ z₂ = Sum.elim z₁ z₂ ∘ finSumFinEquiv.symm := by
  unfold blockVec; rfl

/-- Left-block evaluation of `blockVec` in `Fin.castAdd` normal form. -/
@[simp, grind =]
theorem blockVec_castAdd {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (r : Fin l₁) :
    blockVec z₁ z₂ (Fin.castAdd l₂ r) = z₁ r := by
  unfold blockVec; rw [Function.comp_apply, ← finSumFinEquiv_apply_left]; simp

/-- Right-block evaluation of `blockVec` in `Fin.natAdd` normal form. -/
@[simp, grind =]
theorem blockVec_natAdd {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (r : Fin l₂) :
    blockVec z₁ z₂ (Fin.natAdd l₁ r) = z₂ r := by
  unfold blockVec; rw [Function.comp_apply, ← finSumFinEquiv_apply_right]; simp

/-- Left-block evaluation of `blockVec`. -/
theorem blockVec_inl {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (r : Fin l₁) :
    blockVec z₁ z₂ (finSumFinEquiv (Sum.inl r)) = z₁ r := by
  rw [finSumFinEquiv_apply_left, blockVec_castAdd]

/-- Right-block evaluation of `blockVec`. -/
theorem blockVec_inr {l₁ l₂ : ℕ} (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (r : Fin l₂) :
    blockVec z₁ z₂ (finSumFinEquiv (Sum.inr r)) = z₂ r := by
  rw [finSumFinEquiv_apply_right, blockVec_natAdd]

/-- Left-block evaluation of `blockMatrix Z₁ Z₂ *ᵥ y` in `Fin.castAdd` normal form. -/
@[simp, grind =]
theorem blockMatrix_mulVec_castAdd {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) (y : Fin m → ℝ) (r : Fin l₁) :
    (blockMatrix Z₁ Z₂ *ᵥ y) (Fin.castAdd l₂ r) = (Z₁ *ᵥ y) r := by
  unfold blockMatrix; rw [← finSumFinEquiv_apply_left]; simp [Matrix.mulVec, dotProduct]

/-- Right-block evaluation of `blockMatrix Z₁ Z₂ *ᵥ y` in `Fin.natAdd` normal form. -/
@[simp, grind =]
theorem blockMatrix_mulVec_natAdd {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) (y : Fin m → ℝ) (r : Fin l₂) :
    (blockMatrix Z₁ Z₂ *ᵥ y) (Fin.natAdd l₁ r) = (Z₂ *ᵥ y) r := by
  unfold blockMatrix; rw [← finSumFinEquiv_apply_right]; simp [Matrix.mulVec, dotProduct]

/-- Left-block evaluation of `blockMatrix Z₁ Z₂ *ᵥ y`. -/
theorem blockMatrix_mulVec_inl {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) (y : Fin m → ℝ) (r : Fin l₁) :
    (blockMatrix Z₁ Z₂ *ᵥ y) (finSumFinEquiv (Sum.inl r)) = (Z₁ *ᵥ y) r := by
  rw [finSumFinEquiv_apply_left, blockMatrix_mulVec_castAdd]

/-- Right-block evaluation of `blockMatrix Z₁ Z₂ *ᵥ y`. -/
theorem blockMatrix_mulVec_inr {l₁ l₂ m : ℕ} (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) (y : Fin m → ℝ) (r : Fin l₂) :
    (blockMatrix Z₁ Z₂ *ᵥ y) (finSumFinEquiv (Sum.inr r)) = (Z₂ *ᵥ y) r := by
  rw [finSumFinEquiv_apply_right, blockMatrix_mulVec_natAdd]

/-- Blockwise inequality characterization for `blockMatrix Z₁ Z₂ *ᵥ y ≤ blockVec z₁ z₂`. -/
theorem blockMatrix_mulVec_le_iff {l₁ l₂ m : ℕ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {y : Fin m → ℝ} {z₁ : Fin l₁ → ℝ} {z₂ : Fin l₂ → ℝ} :
    (∀ i : Fin (l₁ + l₂), (blockMatrix Z₁ Z₂ *ᵥ y) i ≤ blockVec z₁ z₂ i) ↔
      (∀ r : Fin l₁, (Z₁ *ᵥ y) r ≤ z₁ r) ∧ (∀ r : Fin l₂, (Z₂ *ᵥ y) r ≤ z₂ r) := by
  refine ⟨fun h ↦ ⟨fun r ↦ by simpa using h (Fin.castAdd l₂ r),
      fun r ↦ by simpa using h (Fin.natAdd l₁ r)⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with r | r <;> simp [h1, h2]

private lemma blockVec_split {l₁ l₂ : ℕ} (z : Fin (l₁ + l₂) → ℝ) :
    z = blockVec (fun r ↦ z (finSumFinEquiv (Sum.inl r)))
      (fun r ↦ z (finSumFinEquiv (Sum.inr r))) := by
  ext i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rcases s with r | r
  · rw [blockVec_inl]
  · rw [blockVec_inr]

/-- Polytopic representation of the sensor ensemble `𝔙` (`paper.tex` lines 1091--1098). -/
def IsPolytopicSensorEnsemble {m n n_G n_v l₁ : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) (𝕍 : Compacts (StateSpace n_v))
    (Z₁ : Matrix (Fin l₁) (Fin m) ℝ) (vbar : Fin l₁ → ℝ) : Prop :=
  ∀ X : Compacts (StateSpace n),
    X ∈ sensorEnsemble C 𝕍 ↔
      ∃ y ∈ configCone G, (X : Set (StateSpace n)) ⊆ polytopeSet Y y ∧
        ∀ r : Fin l₁, (Z₁ *ᵥ y) r ≤ vbar r

/-- Unapplied unfolding of `IsPolytopicSensorEnsemble`. -/
theorem isPolytopicSensorEnsemble_iff {m n n_G n_v l₁ : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {𝕍 : Compacts (StateSpace n_v)}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {vbar : Fin l₁ → ℝ} :
    IsPolytopicSensorEnsemble Y G C 𝕍 Z₁ vbar ↔
      ∀ X : Compacts (StateSpace n),
        X ∈ sensorEnsemble C 𝕍 ↔
          ∃ y ∈ configCone G, (X : Set (StateSpace n)) ⊆ polytopeSet Y y ∧
            ∀ r : Fin l₁, (Z₁ *ᵥ y) r ≤ vbar r := by
  unfold IsPolytopicSensorEnsemble; rfl

/-- Exact block-intersection compatibility (`paper.tex` lines 1099--1106). -/
def HasTightBlockIntersection {m n n_G n_v l₁ l₂ : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (C : Matrix (Fin n_v) (Fin n) ℝ) (𝕍 : Compacts (StateSpace n_v))
    (Z₁ : Matrix (Fin l₁) (Fin m) ℝ) (Z₂ : Matrix (Fin l₂) (Fin m) ℝ)
    (vbar : Fin l₁ → ℝ) : Prop :=
  ∀ (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (X : Compacts (StateSpace n)),
    X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) →
    X ∈ sensorEnsemble C 𝕍 →
    ∃ y ∈ configCone G, (X : Set (StateSpace n)) ⊆ polytopeSet Y y ∧
      (∀ r : Fin l₁, (Z₁ *ᵥ y) r ≤ min (z₁ r) (vbar r)) ∧
      (∀ r : Fin l₂, (Z₂ *ᵥ y) r ≤ z₂ r)

/-- Unapplied unfolding of `HasTightBlockIntersection`. -/
theorem hasTightBlockIntersection_iff {m n n_G n_v l₁ l₂ : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {𝕍 : Compacts (StateSpace n_v)}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ}
    {vbar : Fin l₁ → ℝ} :
    HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar ↔
      ∀ (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) (X : Compacts (StateSpace n)),
        X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) →
        X ∈ sensorEnsemble C 𝕍 →
        ∃ y ∈ configCone G, (X : Set (StateSpace n)) ⊆ polytopeSet Y y ∧
          (∀ r : Fin l₁, (Z₁ *ᵥ y) r ≤ min (z₁ r) (vbar r)) ∧
          (∀ r : Fin l₂, (Z₂ *ᵥ y) r ≤ z₂ r) := by
  unfold HasTightBlockIntersection; rfl

/-- **Exact intersection formula** (`paper.tex` lines 1100--1106):
`𝔓(z₁, z₂) ∩ 𝔙 = 𝔓(min z₁ vbar, z₂)`. -/
theorem polytopicSetFamily_inter_sensorEnsemble_eq {m n n_G n_v l₁ l₂ : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {𝕍 : Compacts (StateSpace n_v)}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {vbar : Fin l₁ → ℝ}
    (hSens : IsPolytopicSensorEnsemble Y G C 𝕍 Z₁ vbar)
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    (z₁ : Fin l₁ → ℝ) (z₂ : Fin l₂ → ℝ) :
    polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) ∩
        (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) =
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂)
        (blockVec (fun r ↦ min (z₁ r) (vbar r)) z₂) := by
  ext X
  rw [mem_inter_iff, SetLike.mem_coe]
  refine ⟨fun ⟨hP, hV⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hyG, hXy, hy1, hy2⟩ := hTight z₁ z₂ X hP hV
    exact mem_polytopicSetFamily_iff.mpr
      ⟨y, mem_paramPolytope_iff.mpr ⟨hyG, blockMatrix_mulVec_le_iff.mpr ⟨hy1, hy2⟩⟩, hXy⟩
  · obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp h
    obtain ⟨hyG, hy12⟩ := mem_paramPolytope_iff.mp hy
    obtain ⟨hy1, hy2⟩ := blockMatrix_mulVec_le_iff.mp hy12
    exact ⟨mem_polytopicSetFamily_iff.mpr ⟨y, mem_paramPolytope_iff.mpr
      ⟨hyG, blockMatrix_mulVec_le_iff.mpr ⟨fun r ↦ (hy1 r).trans (min_le_left _ _), hy2⟩⟩, hXy⟩,
      (hSens X).mpr ⟨y, hyG, hXy, fun r ↦ (hy1 r).trans (min_le_right _ _)⟩⟩

/-- **Convex relaxation** (`\label{eq::IntersectionRelaxation}`, `paper.tex` lines 1109--1122):
if `vbar ≤ ζ₁` and `z₂ ≤ ζ₂`, then `𝔓(z₁, z₂) ∩ 𝔙 ⊆ 𝔓(ζ₁, ζ₂)`. -/
theorem polytopicSetFamily_inter_sensorEnsemble_subset {m n n_G n_v l₁ l₂ : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {𝕍 : Compacts (StateSpace n_v)}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {vbar : Fin l₁ → ℝ}
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    {z₁ ζ₁ : Fin l₁ → ℝ} {z₂ ζ₂ : Fin l₂ → ℝ}
    (h1 : ∀ r : Fin l₁, vbar r ≤ ζ₁ r) (h2 : ∀ r : Fin l₂, z₂ r ≤ ζ₂ r) :
    polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) ∩
        (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) ⊆
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec ζ₁ ζ₂) := by
  intro X ⟨hP, hV⟩
  obtain ⟨y, hyG, hXy, hy1, hy2⟩ := hTight z₁ z₂ X hP hV
  exact mem_polytopicSetFamily_iff.mpr ⟨y, mem_paramPolytope_iff.mpr ⟨hyG,
    blockMatrix_mulVec_le_iff.mpr ⟨fun r ↦ ((hy1 r).trans (min_le_right _ _)).trans (h1 r),
      fun r ↦ (hy2 r).trans (h2 r)⟩⟩, hXy⟩

/-- Counterexample showing `HasTightBlockIntersection` cannot be dropped in
`polytopicSetFamily_inter_sensorEnsemble_subset`, even when `IsPolytopicSensorEnsemble` holds. -/
theorem intersectionRelaxation_without_tightness_counterexample :
    let Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun | 0 => ![1] | 1 => ![-1] | 2 => ![0]
    let G : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ ↦ ![0, 0, -1]
    let C : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let 𝕍 : Compacts (StateSpace 1) := closedBallCompact 1
    let Z₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ ↦ ![1, 1, 1]
    let Z₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ ↦ ![0, 0, -1]
    let vbar : Fin 1 → ℝ := fun _ ↦ 2
    let z₁ : Fin 1 → ℝ := fun _ ↦ 5
    let z₂ : Fin 1 → ℝ := fun _ ↦ -5
    IsPolytopicSensorEnsemble Y G C 𝕍 Z₁ vbar ∧
      ¬ (polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) ∩
          (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace 1))) ⊆
        polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec vbar z₂)) := by
  intro Y G C 𝕍 Z₁ Z₂ vbar z₁ z₂
  have hCx : ∀ x : StateSpace 1, (matLin C x) 0 = x 0 := fun x ↦ by
    rw [matLin_apply_coord]; simp [C, Matrix.mulVec, dotProduct]
  have hSens : IsPolytopicSensorEnsemble Y G C 𝕍 Z₁ vbar := by
    intro X; rw [mem_sensorEnsemble_iff]; constructor
    · rintro ⟨η, hη⟩
      refine ⟨![η 0 + 1, 1 - η 0, 0], ?_, fun x hx ↦ mem_polytopeSet_iff.mpr fun i ↦ ?_,
        fun r ↦ ?_⟩
      · rw [mem_configCone_iff]; intro r; simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · have hmem := mem_closedBallCompact_one_iff.mp (hη x hx)
        simp only [PiLp.sub_apply, hCx] at hmem
        fin_cases i <;> simp [Y, Matrix.mulVec, dotProduct] <;> linarith [hmem.1, hmem.2]
      · fin_cases r; simp [Z₁, vbar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith
    · rintro ⟨y, hyG, hXy, hy1⟩
      have hg := (mem_configCone_iff.mp hyG) 0
      have hv0 := hy1 0
      simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hg
      simp [Z₁, vbar, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hv0
      refine ⟨EuclideanSpace.single 0 (y 0 - 1), fun x hx ↦ mem_closedBallCompact_one_iff.mpr ?_⟩
      have hx0 := (mem_polytopeSet_iff.mp (hXy hx)) 0
      have hx1 := (mem_polytopeSet_iff.mp (hXy hx)) 1
      simp [Y, Matrix.mulVec, dotProduct] at hx0 hx1
      simp only [PiLp.sub_apply, hCx, show (EuclideanSpace.single (0 : Fin 1) (y 0 - 1)) 0 =
        y 0 - 1 by simp]
      constructor <;> linarith
  refine ⟨hSens, fun hsub ↦ ?_⟩
  have hP : ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) ∈
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (blockVec z₁ z₂) := by
    refine mem_polytopicSetFamily_iff.mpr ⟨![0, 0, 5], mem_paramPolytope_iff.mpr ⟨?_, ?_⟩,
      fun x hx ↦ mem_polytopeSet_iff.mpr fun i ↦ ?_⟩
    · rw [mem_configCone_iff]; intro r; simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [blockMatrix_mulVec_le_iff]; refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> fin_cases r <;>
        simp [Z₁, Z₂, z₁, z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hx0 : x = 0 := hx; subst hx0; fin_cases i <;> simp [Y, Matrix.mulVec, dotProduct]
  have hV : ({(0 : StateSpace 1)} : Compacts (StateSpace 1)) ∈ sensorEnsemble C 𝕍 :=
    singleton_mem_sensorEnsemble C ⟨0, mem_closedBallCompact_one_iff.mpr (by simp)⟩ 0
  obtain ⟨y, hy, hyX⟩ := mem_polytopicSetFamily_iff.mp (hsub ⟨hP, hV⟩)
  rw [mem_paramPolytope_iff, mem_configCone_iff, blockMatrix_mulVec_le_iff] at hy
  have hy0 := (mem_polytopeSet_iff.mp (hyX (mem_singleton 0))) 0
  have hy1 := (mem_polytopeSet_iff.mp (hyX (mem_singleton 0))) 1
  have hz1 := hy.2.1 0; have hz2 := hy.2.2 0
  simp [Y, Z₁, Z₂, vbar, z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hy0 hy1 hz1 hz2
  linarith

end PolytopicMetaLearning

/-! ### Section 6.5: Polytopic information tubes and Theorem 3 -/

section PolytopicInfoTubes

private theorem exists_convex_weights_of_mem_convexHull_range {E : Type*}
    [AddCommGroup E] [Module ℝ E] {kJ : ℕ} (v : Fin kJ → E) {y : E}
    (hy : y ∈ convexHull ℝ (Set.range v)) :
    ∃ θ : Fin kJ → ℝ, (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j = 1) ∧ ∑ j, θ j • v j = y := by
  let S : Set E := {w | ∃ θ : Fin kJ → ℝ, (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j = 1) ∧ ∑ j, θ j • v j = w}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨θ₁, h1nn, h1s, rfl⟩ _ ⟨θ₂, h2nn, h2s, rfl⟩ a b ha hb hab
    refine ⟨fun j ↦ a * θ₁ j + b * θ₂ j,
      fun j ↦ add_nonneg (mul_nonneg ha (h1nn j)) (mul_nonneg hb (h2nn j)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1s, h2s, mul_one, hab]
    · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  have hrange : Set.range v ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, fun i ↦ by by_cases hij : i = j <;> simp [hij], by simp, by simp⟩
  exact convexHull_min hrange hS_conv hy

/-- Convex auxiliary transition set `\mathcal{F}` (Section 6.5, `paper.tex` lines 1169--1177). -/
def polytopicStepSet {m n n_G n_u l₁ l₂ n_H ν kJ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z₁ : Matrix (Fin l₁) (Fin m) ℝ) (Z₂ : Matrix (Fin l₂) (Fin m) ℝ)
    (H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ) (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ) (𝕌 : Compacts (StateSpace n_u))
    (wbar : Fin m → ℝ) (vbar : Fin l₁ → ℝ) :
    Set ((Fin (l₁ + l₂) → ℝ) × (Fin (l₁ + l₂) → ℝ)) :=
  {p | ∃ (ζ₁ : Fin l₁ → ℝ) (ζ₂ : Fin l₂ → ℝ)
      (ξ : Fin kJ → (Fin m → ℝ)) (u : Fin kJ → StateSpace n_u),
      (∀ j : Fin kJ, u j ∈ (𝕌 : Set (StateSpace n_u))) ∧
      (∀ r : Fin l₁, vbar r ≤ ζ₁ r) ∧
      (∀ r : Fin l₂, p.1 (finSumFinEquiv (Sum.inr r)) ≤ ζ₂ r) ∧
      (∀ (i : Fin ν) (j : Fin kJ) (r : Fin m),
        (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁ ζ₂)) + B *ᵥ (u j).ofLp) + wbar) r ≤ ξ j r) ∧
      (∀ j : Fin kJ, ξ j ∈ configCone G) ∧ blockVec ζ₁ ζ₂ ∈ metaCone H ∧
      (∀ (j : Fin kJ) (r : Fin (l₁ + l₂)), (blockMatrix Z₁ Z₂ *ᵥ ξ j) r ≤ p.2 r)}

/-- Membership characterization for `polytopicStepSet`. -/
theorem mem_polytopicStepSet_iff {m n n_G n_u l₁ l₂ n_H ν kJ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ}
    {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ} {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ} {𝕌 : Compacts (StateSpace n_u)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ} {z zPlus : Fin (l₁ + l₂) → ℝ} :
    (z, zPlus) ∈ polytopicStepSet A B Y G Z₁ Z₂ H Λ Ω 𝕌 wbar vbar ↔
      ∃ (ζ₁ : Fin l₁ → ℝ) (ζ₂ : Fin l₂ → ℝ)
        (ξ : Fin kJ → (Fin m → ℝ)) (u : Fin kJ → StateSpace n_u),
        (∀ j : Fin kJ, u j ∈ (𝕌 : Set (StateSpace n_u))) ∧
        (∀ r : Fin l₁, vbar r ≤ ζ₁ r) ∧
        (∀ r : Fin l₂, z (finSumFinEquiv (Sum.inr r)) ≤ ζ₂ r) ∧
        (∀ (i : Fin ν) (j : Fin kJ) (r : Fin m),
          (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁ ζ₂)) + B *ᵥ (u j).ofLp) + wbar) r ≤
            ξ j r) ∧
        (∀ j : Fin kJ, ξ j ∈ configCone G) ∧ blockVec ζ₁ ζ₂ ∈ metaCone H ∧
        (∀ (j : Fin kJ) (r : Fin (l₁ + l₂)), (blockMatrix Z₁ Z₂ *ᵥ ξ j) r ≤ zPlus r) := by
  unfold polytopicStepSet; rfl

/-- **Theorem 3** (`\label{thm::F}`, `paper.tex` lines 1200--1238): every pair
`(z, z⁺) ∈ \mathcal{F}` yields an admissible policy `μ` satisfying `F(𝔓(z), μ) ⊆ 𝔓(z⁺)`. -/
theorem polytopic_tube_soundness {m n n_G n_u n_v l₁ l₂ n_H ν kJ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕌 : Compacts (StateSpace n_u)} {𝕎 : Compacts (StateSpace n)}
    {𝕍 : Compacts (StateSpace n_v)} {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ}
    (hΛ : IsVertexRepresentation Y G Λ) (hU : Convex ℝ (𝕌 : Set (StateSpace n_u)))
    (hW : polytopeSet Y wbar = (𝕎 : Set (StateSpace n))) (hkJ : Nonempty (Fin kJ))
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    {z zPlus : Fin (l₁ + l₂) → ℝ}
    (hF : (z, zPlus) ∈ polytopicStepSet A B Y G Z₁ Z₂ H Λ Ω 𝕌 wbar vbar) :
    ∃ μ : PolicySpace n n_u, IsAdmissiblePolicy 𝕌 μ ∧
      infoStep A B C 𝕎 𝕍 (polytopicSetFamily Y G (blockMatrix Z₁ Z₂) z) μ ⊆
        polytopicSetFamily Y G (blockMatrix Z₁ Z₂) zPlus := by
  classical
  obtain ⟨ζ₁, ζ₂, ξ, u, hu_U, hv_le, hz2_le, hstep, hξ_cone, hζ_meta, hξ_zPlus⟩ :=
    mem_polytopicStepSet_iff.mp hF
  let ζ : Fin (l₁ + l₂) → ℝ := blockVec ζ₁ ζ₂
  have hrelax : polytopicSetFamily Y G (blockMatrix Z₁ Z₂) z ∩
        (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) ⊆
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂) ζ := by
    rw [blockVec_split z]
    exact polytopicSetFamily_inter_sensorEnsemble_subset hTight hv_le hz2_le
  have hweights : ∀ X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) ζ,
      ∃ θ : Fin kJ → ℝ, (∀ j, 0 ≤ θ j) ∧ (∑ j, θ j = 1) ∧
        (X : Set (StateSpace n)) ⊆ polytopeSet Y (∑ j, θ j • (Ω j *ᵥ ζ)) := by
    intro X hX
    obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
    obtain ⟨y', hy'_hull, hyy'⟩ := hΩ_dom ζ hζ_meta y hy
    obtain ⟨θ, hθnn, hθsum, rfl⟩ := exists_convex_weights_of_mem_convexHull_range _ hy'_hull
    exact ⟨θ, hθnn, hθsum, hXy.trans hyy'⟩
  let j₀ : Fin kJ := Classical.arbitrary (Fin kJ)
  let μ : PolicySpace n n_u := fun X ↦
    if hX : X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) ζ then
      ∑ j : Fin kJ, (hweights X hX).choose j • u j
    else u j₀
  refine ⟨μ, isAdmissiblePolicy_iff.mpr fun X ↦ ?_, ?_⟩
  · dsimp only [μ]; split_ifs with hX
    · obtain ⟨hθnn, hθsum, _⟩ := (hweights X hX).choose_spec
      exact hU.sum_mem (fun j _ ↦ hθnn j) hθsum (fun j _ ↦ hu_U j)
    · exact hu_U j₀
  · intro XPlus hXPlus
    rw [mem_infoStep_iff] at hXPlus
    rcases hXPlus with ⟨X, ⟨hXz, hXV⟩, hXPlus_le⟩
    have hXζ : X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) ζ := hrelax ⟨hXz, hXV⟩
    let θ := (hweights X hXζ).choose
    obtain ⟨hθnn, hθsum, hX_sub⟩ := (hweights X hXζ).choose_spec
    have hμ_eq : μ X = ∑ j : Fin kJ, θ j • u j := by dsimp only [μ]; split_ifs; rfl
    let ξX : Fin m → ℝ := ∑ j : Fin kJ, θ j • ξ j
    have hξX_param : ξX ∈ paramPolytope G (blockMatrix Z₁ Z₂) zPlus := by
      rw [mem_paramPolytope_iff]
      refine ⟨(convex_configCone G).sum_mem (fun j _ ↦ hθnn j) hθsum
          (fun j _ ↦ hξ_cone j), fun r ↦ ?_⟩
      dsimp only [ξX]; rw [Matrix.mulVec_sum, Finset.sum_apply]
      calc ∑ j : Fin kJ, (blockMatrix Z₁ Z₂ *ᵥ (θ j • ξ j)) r
          = ∑ j : Fin kJ, θ j * (blockMatrix Z₁ Z₂ *ᵥ ξ j) r := by
            simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        _ ≤ ∑ j : Fin kJ, θ j * zPlus r :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hξ_zPlus j r) (hθnn j)
        _ = zPlus r := by rw [← Finset.sum_mul, hθsum, one_mul]
    refine mem_polytopicSetFamily_iff.mpr ⟨ξX, hξX_param, fun xPlus hxPlus ↦ ?_⟩
    have hxPlus' := hXPlus_le hxPlus
    rw [← SetLike.mem_coe, coe_compactAdd, Set.mem_add] at hxPlus'
    rcases hxPlus' with ⟨_, hx_aff, w, hwW, rfl⟩
    rw [coe_compactAffineMap] at hx_aff
    rcases hx_aff with ⟨x, hxX, rfl⟩
    have hy'_cone : (∑ j, θ j • (Ω j *ᵥ ζ)) ∈ configCone G :=
      (convex_configCone G).sum_mem (fun j _ ↦ hθnn j) hθsum (fun j _ ↦ hΩ_cone ζ hζ_meta j)
    have hx_hull : x ∈ convexHull ℝ
        (Set.range fun i : Fin ν ↦ WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ))) := by
      rw [← polytopeSet_eq_convexHull_of_isVertexRepresentation hΛ hy'_cone]
      exact hX_sub hxX
    let S : Set (StateSpace n) :=
      {z' : StateSpace n | matLin A z' + matLin B (μ X) + w ∈ polytopeSet Y ξX}
    have hS_conv : Convex ℝ S := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have hlin : matLin A (a • z₁ + b • z₂) + matLin B (μ X) + w =
          a • (matLin A z₁ + matLin B (μ X) + w) + b • (matLin A z₂ + matLin B (μ X) + w) := by
        have hBw : a • (matLin B (μ X) + w) + b • (matLin B (μ X) + w) =
            matLin B (μ X) + w := by rw [← add_smul, hab, one_smul]
        rw [map_add, map_smul, map_smul, add_assoc, ← hBw]; simp only [smul_add]; abel
      change matLin A (a • z₁ + b • z₂) + matLin B (μ X) + w ∈ polytopeSet Y ξX
      rw [hlin]; exact convex_polytopeSet Y ξX hz₁ hz₂ ha hb hab
    have hvert : Set.range
        (fun i : Fin ν ↦ WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ))) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      change matLin A (WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ))) +
        matLin B (μ X) + w ∈ polytopeSet Y ξX
      rw [mem_polytopeSet_iff]; intro r
      have hw_bar : (Y *ᵥ w.ofLp) r ≤ wbar r :=
        (mem_polytopeSet_iff.mp (hW ▸ hwW : w ∈ polytopeSet Y wbar)) r
      have hcoord : (Y *ᵥ (matLin A (WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ))) +
            matLin B (μ X) + w).ofLp) r =
          (∑ j : Fin kJ, θ j * (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ ζ)) + B *ᵥ (u j).ofLp)) r) +
            (Y *ᵥ w.ofLp) r := by
        have hA_lp : (matLin A (WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ)))).ofLp =
            A *ᵥ (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ)) := by ext k; rw [matLin_apply_coord]
        have hB_lp : (matLin B (μ X)).ofLp = B *ᵥ ∑ j : Fin kJ, θ j • (u j).ofLp := by
          ext k; rw [matLin_apply_coord, hμ_eq]; simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
        rw [show (matLin A _ + matLin B (μ X) + w).ofLp =
            (matLin A _).ofLp + (matLin B (μ X)).ofLp + w.ofLp from rfl, hA_lp, hB_lp,
          Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
        congr 1
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_add,
          Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
      rw [hcoord]
      have hw_sum : wbar r = ∑ j : Fin kJ, θ j * wbar r := by
        rw [← Finset.sum_mul, hθsum, one_mul]
      calc _ ≤ (∑ j : Fin kJ, θ j *
            (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ ζ)) + B *ᵥ (u j).ofLp) + wbar) r) := by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; linarith [hw_bar, hw_sum]
        _ ≤ ∑ j : Fin kJ, θ j * ξ j r :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep i j r) (hθnn j)
        _ = ξX r := by dsimp only [ξX]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact convexHull_min hvert hS_conv hx_hull

end PolytopicInfoTubes

/-! ### Section 6.6: Polytopic dual control and invariance -/

section PolytopicDualControl

/-- Feasibility predicate for the convex polytopic dual control problem `\label{eq::qp}`
(`paper.tex` lines 1248--1259). -/
def IsPolytopicDualControlFeasible {m n n_G n_u l₁ l₂ n_H ν kJ N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z₁ : Matrix (Fin l₁) (Fin m) ℝ) (Z₂ : Matrix (Fin l₂) (Fin m) ℝ)
    (H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ) (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ)
    (𝕏 : Set (StateSpace n)) (𝕌 : Set (StateSpace n_u))
    (wbar : Fin m → ℝ) (vbar : Fin l₁ → ℝ) (yhat : Fin m → ℝ)
    (z : Fin (N + 1) → Fin (l₁ + l₂) → ℝ)
    (ζ₁ : Fin N → Fin l₁ → ℝ) (ζ₂ : Fin N → Fin l₂ → ℝ)
    (ξ : Fin N → Fin kJ → Fin m → ℝ) (u : Fin N → Fin kJ → StateSpace n_u) : Prop :=
  (∀ r : Fin (l₁ + l₂), (blockMatrix Z₁ Z₂ *ᵥ yhat) r ≤ z 0 r) ∧
  ∀ k : Fin N,
    (∀ j : Fin kJ, u k j ∈ 𝕌) ∧
    (∀ (i : Fin ν) (j : Fin kJ),
      (WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ blockVec (ζ₁ k) (ζ₂ k))) : StateSpace n) ∈ 𝕏) ∧
    (∀ r : Fin l₁, vbar r ≤ ζ₁ k r) ∧
    (∀ r : Fin l₂, z k.castSucc (finSumFinEquiv (Sum.inr r)) ≤ ζ₂ k r) ∧
    (∀ (i : Fin ν) (j : Fin kJ) (r : Fin m),
      (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ blockVec (ζ₁ k) (ζ₂ k))) + B *ᵥ (u k j).ofLp) + wbar) r ≤
        ξ k j r) ∧
    (∀ j : Fin kJ, ξ k j ∈ configCone G) ∧ blockVec (ζ₁ k) (ζ₂ k) ∈ metaCone H ∧
    (∀ (j : Fin kJ) (r : Fin (l₁ + l₂)), (blockMatrix Z₁ Z₂ *ᵥ ξ k j) r ≤ z k.succ r)

/-- Objective function of `\label{eq::qp}` (`paper.tex` line 1248). -/
def polytopicDualControlObj {l n_u kJ N : ℕ}
    (ℓ : (Fin l → ℝ) → (Fin kJ → StateSpace n_u) → ℝ) (m_term : (Fin l → ℝ) → ℝ)
    (z : Fin (N + 1) → Fin l → ℝ) (u : Fin N → Fin kJ → StateSpace n_u) : ℝ :=
  (∑ k : Fin N, ℓ (z k.castSucc) (u k)) + m_term (z ⟨N, Nat.lt_succ_self N⟩)

/-- Feasibility predicate for the polytopic control invariant ensemble problem
`\label{eq::qpInvariant}` (`paper.tex` lines 1290--1300). -/
def IsPolytopicInvariantFeasible {m n n_G n_u l₁ l₂ n_H ν kJ : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin n_G) (Fin m) ℝ)
    (Z₁ : Matrix (Fin l₁) (Fin m) ℝ) (Z₂ : Matrix (Fin l₂) (Fin m) ℝ)
    (H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ) (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ)
    (𝕏 : Set (StateSpace n)) (𝕌 : Set (StateSpace n_u))
    (wbar : Fin m → ℝ) (vbar : Fin l₁ → ℝ)
    (zS : Fin (l₁ + l₂) → ℝ) (ζ₁S : Fin l₁ → ℝ) (ζ₂S : Fin l₂ → ℝ)
    (ξS : Fin kJ → Fin m → ℝ) (uS : Fin kJ → StateSpace n_u) : Prop :=
  (∀ j : Fin kJ, uS j ∈ 𝕌) ∧
  (∀ (i : Fin ν) (j : Fin kJ),
    (WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) : StateSpace n) ∈ 𝕏) ∧
  (∀ r : Fin l₁, vbar r ≤ ζ₁S r) ∧
  (∀ r : Fin l₂, zS (finSumFinEquiv (Sum.inr r)) ≤ ζ₂S r) ∧
  (∀ (i : Fin ν) (j : Fin kJ) (r : Fin m),
    (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) + B *ᵥ (uS j).ofLp) + wbar) r ≤ ξS j r) ∧
  (∀ j : Fin kJ, ξS j ∈ configCone G) ∧ blockVec ζ₁S ζ₂S ∈ metaCone H ∧
  (∀ (j : Fin kJ) (r : Fin (l₁ + l₂)), (blockMatrix Z₁ Z₂ *ᵥ ξS j) r ≤ zS r)

private theorem biUnion_polytopicSetFamily_subset_of_vertices {m n n_G l₁ l₂ n_H ν kJ : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ}
    {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ} {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} (hX_conv : Convex ℝ 𝕏) (hΛ : IsVertexRepresentation Y G Λ)
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    {ζ : Fin (l₁ + l₂) → ℝ} (hζ : ζ ∈ metaCone H)
    (hvert : ∀ (i : Fin ν) (j : Fin kJ),
      (WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ ζ)) : StateSpace n) ∈ 𝕏) :
    ∀ X ∈ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) ζ, (X : Set (StateSpace n)) ⊆ 𝕏 := by
  intro X hX
  obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
  obtain ⟨y', hy'_hull, hyy'⟩ := hΩ_dom ζ hζ y hy
  obtain ⟨θ, hθnn, hθsum, rfl⟩ := exists_convex_weights_of_mem_convexHull_range _ hy'_hull
  have hy'_cone : (∑ j, θ j • (Ω j *ᵥ ζ)) ∈ configCone G :=
    (convex_configCone G).sum_mem (fun j _ ↦ hθnn j) hθsum (fun j _ ↦ hΩ_cone ζ hζ j)
  refine hXy.trans (hyy'.trans ?_)
  rw [polytopeSet_eq_convexHull_of_isVertexRepresentation hΛ hy'_cone]
  refine convexHull_min ?_ hX_conv
  rintro _ ⟨i, rfl⟩
  have hsum_vec : (WithLp.toLp 2 (Λ i *ᵥ ∑ j, θ j • (Ω j *ᵥ ζ)) : StateSpace n) =
      ∑ j : Fin kJ, θ j • WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ ζ)) := by
    ext k; simp [Matrix.mulVec_sum, Matrix.mulVec_smul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  dsimp only; rw [hsum_vec]
  exact hX_conv.sum_mem (fun j _ ↦ hθnn j) hθsum (fun j _ ↦ hvert i j)

/-- **Soundness of `\label{eq::qp}`** (`paper.tex` lines 1261--1269): under nonempty measurement
noise `(hV : (𝕍 : Set (StateSpace n_v)).Nonempty)`, any feasible solution of `\label{eq::qp}`
generates a polytopic information tube `𝔛_k = 𝔓(z_k)` containing `X₀` at `k = 0`, with
`F(𝔛_k, μ_k) ⊆ 𝔛_{k+1}` and `X ⊆ 𝕏` for all `X ∈ 𝔛_k` (`k < N`). -/
theorem dualControl_sound_of_polytopic {m n n_G n_u n_v l₁ l₂ n_H ν kJ N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {𝕌 : Compacts (StateSpace n_u)}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ} {yhat : Fin m → ℝ} {X₀ : Compacts (StateSpace n)}
    {z : Fin (N + 1) → Fin (l₁ + l₂) → ℝ} {ζ₁ : Fin N → Fin l₁ → ℝ} {ζ₂ : Fin N → Fin l₂ → ℝ}
    {ξ : Fin N → Fin kJ → Fin m → ℝ} {u : Fin N → Fin kJ → StateSpace n_u}
    (hX₀_sub : (X₀ : Set (StateSpace n)) ⊆ polytopeSet Y yhat) (hyhat : yhat ∈ configCone G)
    (hΛ : IsVertexRepresentation Y G Λ)
    (hU : Convex ℝ (𝕌 : Set (StateSpace n_u))) (hX_conv : Convex ℝ 𝕏)
    (hW : polytopeSet Y wbar = (𝕎 : Set (StateSpace n)))
    (hV : (𝕍 : Set (StateSpace n_v)).Nonempty) (hkJ : Nonempty (Fin kJ))
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    (hfeas : IsPolytopicDualControlFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar yhat z ζ₁ ζ₂ ξ u) :
    let 𝔛 : Fin (N + 1) → Set (Compacts (StateSpace n)) :=
      fun k ↦ polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (z k)
    X₀ ∈ 𝔛 0 ∧ (∀ k : Fin (N + 1), IsInformationEnsemble (𝔛 k)) ∧
      (∀ k : Fin N, ∃ μ : PolicySpace n n_u, IsAdmissiblePolicy 𝕌 μ ∧
        infoStep A B C 𝕎 𝕍 (𝔛 k.castSucc) μ ⊆ 𝔛 k.succ) ∧
      (∀ k : Fin N, ∀ X ∈ 𝔛 k.castSucc, (X : Set (StateSpace n)) ⊆ 𝕏) := by
  intro 𝔛; rcases hfeas with ⟨hz0, hk_feas⟩
  refine ⟨mem_polytopicSetFamily_iff.mpr ⟨yhat, mem_paramPolytope_iff.mpr ⟨hyhat, hz0⟩, hX₀_sub⟩,
    fun k ↦ isInformationEnsemble_polytopicSetFamily _ _ _ _ ?_, fun k ↦ ?_, fun k X hX x hx ↦ ?_⟩
  · rcases k with ⟨k_val, _⟩; cases k_val with
    | zero => exact ⟨yhat, mem_paramPolytope_iff.mpr ⟨hyhat, hz0⟩⟩
    | succ k' =>
      let j₀ : Fin kJ := Classical.arbitrary (Fin kJ)
      have hkf := hk_feas ⟨k', by omega⟩
      exact ⟨ξ ⟨k', by omega⟩ j₀, mem_paramPolytope_iff.mpr
        ⟨hkf.2.2.2.2.2.1 j₀, hkf.2.2.2.2.2.2.2 j₀⟩⟩
  · have hkf := hk_feas k
    exact polytopic_tube_soundness hΛ hU hW hkJ hΩ_cone hΩ_dom hTight
      (mem_polytopicStepSet_iff.mpr
        ⟨ζ₁ k, ζ₂ k, ξ k, u k, hkf.1, hkf.2.2.1, hkf.2.2.2.1, hkf.2.2.2.2.1,
          hkf.2.2.2.2.2.1, hkf.2.2.2.2.2.2.1, hkf.2.2.2.2.2.2.2⟩)
  · have hkf := hk_feas k
    obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
    have hx_P : ({x} : Compacts (StateSpace n)) ∈
        polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (z k.castSucc) :=
      mem_polytopicSetFamily_iff.mpr ⟨y, hy, fun z hz ↦ hXy (mem_singleton_iff.mp hz ▸ hx)⟩
    have hx_V : ({x} : Compacts (StateSpace n)) ∈
        (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) :=
      singleton_mem_sensorEnsemble C hV x
    rw [blockVec_split (z k.castSucc)] at hx_P
    exact biUnion_polytopicSetFamily_subset_of_vertices hX_conv hΛ hΩ_cone hΩ_dom
      hkf.2.2.2.2.2.2.1 hkf.2.1 {x}
      (polytopicSetFamily_inter_sensorEnsemble_subset hTight hkf.2.2.1 hkf.2.2.2.1 ⟨hx_P, hx_V⟩)
      (mem_singleton x)

/-- **Invariant ensemble soundness** (`\label{eq::qpInvariant}`, `paper.tex` lines 1290--1303):
under nonempty measurement noise `hV`, any feasible tuple of `\label{eq::qpInvariant}` produces a
control invariant polytopic information ensemble `𝔛ˢ = 𝔓(zˢ)` whose sets satisfy `X ⊆ 𝕏`. -/
theorem isControlInvariant_of_polytopicInvariant {m n n_G n_u n_v l₁ l₂ n_H ν kJ : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {𝕌 : Compacts (StateSpace n_u)}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ}
    {zS : Fin (l₁ + l₂) → ℝ} {ζ₁S : Fin l₁ → ℝ} {ζ₂S : Fin l₂ → ℝ}
    {ξS : Fin kJ → Fin m → ℝ} {uS : Fin kJ → StateSpace n_u}
    (hΛ : IsVertexRepresentation Y G Λ)
    (hU : Convex ℝ (𝕌 : Set (StateSpace n_u))) (hX_conv : Convex ℝ 𝕏)
    (hW : polytopeSet Y wbar = (𝕎 : Set (StateSpace n)))
    (hV : (𝕍 : Set (StateSpace n_v)).Nonempty) (hkJ : Nonempty (Fin kJ))
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    (hfeas : IsPolytopicInvariantFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar zS ζ₁S ζ₂S ξS uS) :
    let 𝔛S : Set (Compacts (StateSpace n)) := polytopicSetFamily Y G (blockMatrix Z₁ Z₂) zS
    IsControlInvariant A B C 𝕌 𝕎 𝕍 𝔛S ∧
      ∀ X ∈ 𝔛S, (X : Set (StateSpace n)) ⊆ 𝕏 := by
  intro 𝔛S; rcases hfeas with ⟨huS, hvert, hv_le, hz2_le, hstep, hξ_cone, hζ_meta, hzS⟩
  let j₀ : Fin kJ := Classical.arbitrary (Fin kJ)
  refine ⟨isControlInvariant_iff.mpr ⟨isInformationEnsemble_polytopicSetFamily _ _ _ _
    ⟨ξS j₀, mem_paramPolytope_iff.mpr ⟨hξ_cone j₀, hzS j₀⟩⟩,
    polytopic_tube_soundness hΛ hU hW hkJ hΩ_cone hΩ_dom hTight (mem_polytopicStepSet_iff.mpr
      ⟨ζ₁S, ζ₂S, ξS, uS, huS, hv_le, hz2_le, hstep, hξ_cone, hζ_meta, hzS⟩)⟩, fun X hX x hx ↦ ?_⟩
  obtain ⟨y, hy, hXy⟩ := mem_polytopicSetFamily_iff.mp hX
  have hx_P : ({x} : Compacts (StateSpace n)) ∈
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂) zS :=
    mem_polytopicSetFamily_iff.mpr ⟨y, hy, fun z hz ↦ hXy (mem_singleton_iff.mp hz ▸ hx)⟩
  have hx_V : ({x} : Compacts (StateSpace n)) ∈
      (sensorEnsemble C 𝕍 : Set (Compacts (StateSpace n))) :=
    singleton_mem_sensorEnsemble C hV x
  rw [blockVec_split zS] at hx_P
  exact biUnion_polytopicSetFamily_subset_of_vertices hX_conv hΛ hΩ_cone hΩ_dom hζ_meta hvert {x}
    (polytopicSetFamily_inter_sensorEnsemble_subset hTight hv_le hz2_le ⟨hx_P, hx_V⟩)
    (mem_singleton x)

/-- Extending a feasible finite-horizon `\label{eq::qp}` solution satisfying `z_N ≤ zˢ` by
an invariant terminal ensemble `\label{eq::qpInvariant}` yields a full `ℕ`-indexed
`IsInformationTube` satisfying `X ⊆ 𝕏` for every `k : ℕ` and `X ∈ 𝔛 k`
(`paper.tex` lines 1261--1303, 1488--1497). -/
theorem isInformationTube_of_polytopicDualControl_with_terminal
    {m n n_G n_u n_v l₁ l₂ n_H ν kJ N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {𝕌 : Compacts (StateSpace n_u)}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ} {yhat : Fin m → ℝ} {X₀ : Compacts (StateSpace n)}
    {z : Fin (N + 1) → Fin (l₁ + l₂) → ℝ} {ζ₁ : Fin N → Fin l₁ → ℝ} {ζ₂ : Fin N → Fin l₂ → ℝ}
    {ξ : Fin N → Fin kJ → Fin m → ℝ} {u : Fin N → Fin kJ → StateSpace n_u}
    {zS : Fin (l₁ + l₂) → ℝ} {ζ₁S : Fin l₁ → ℝ} {ζ₂S : Fin l₂ → ℝ}
    {ξS : Fin kJ → Fin m → ℝ} {uS : Fin kJ → StateSpace n_u}
    (hX₀_sub : (X₀ : Set (StateSpace n)) ⊆ polytopeSet Y yhat) (hyhat : yhat ∈ configCone G)
    (hΛ : IsVertexRepresentation Y G Λ)
    (hU : Convex ℝ (𝕌 : Set (StateSpace n_u))) (hX_conv : Convex ℝ 𝕏)
    (hW : polytopeSet Y wbar = (𝕎 : Set (StateSpace n)))
    (hV : (𝕍 : Set (StateSpace n_v)).Nonempty) (hkJ : Nonempty (Fin kJ))
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    (hfeas : IsPolytopicDualControlFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar yhat z ζ₁ ζ₂ ξ u)
    (hinv : IsPolytopicInvariantFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar zS ζ₁S ζ₂S ξS uS)
    (hterm : ∀ r : Fin (l₁ + l₂), z ⟨N, Nat.lt_succ_self N⟩ r ≤ zS r) :
    let 𝔛 : ℕ → Set (Compacts (StateSpace n)) := fun k ↦
      if hk : k ≤ N then polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (z ⟨k, Nat.lt_succ_of_le hk⟩)
      else polytopicSetFamily Y G (blockMatrix Z₁ Z₂) zS
    X₀ ∈ 𝔛 0 ∧ IsInformationTube A B C 𝕌 𝕎 𝕍 𝔛 ∧
      ∀ k : ℕ, ∀ X ∈ 𝔛 k, (X : Set (StateSpace n)) ⊆ 𝕏 := by
  classical
  intro 𝔛
  obtain ⟨hX₀, hEns_fin, hstep_fin, hstate_fin⟩ := dualControl_sound_of_polytopic hX₀_sub hyhat
    hΛ hU hX_conv hW hV hkJ hΩ_cone hΩ_dom hTight hfeas
  obtain ⟨hInv, hstate_S⟩ :=
    isControlInvariant_of_polytopicInvariant hΛ hU hX_conv hW hV hkJ hΩ_cone hΩ_dom hTight hinv
  obtain ⟨hEns_S, μ_s, hμ_adm, hinv_sub⟩ := isControlInvariant_iff.mp hInv
  have h𝔛_le : ∀ k (hk : k ≤ N), 𝔛 k =
      polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (z ⟨k, Nat.lt_succ_of_le hk⟩) :=
    fun k hk ↦ by dsimp only [𝔛]; split_ifs; rfl
  have h𝔛_gt : ∀ k, N < k → 𝔛 k = polytopicSetFamily Y G (blockMatrix Z₁ Z₂) zS :=
    fun k hk ↦ by dsimp only [𝔛]; exact dite_eq_right_iff.mpr fun h ↦ False.elim (by omega)
  choose μ_fin hμ_fin_adm hμ_fin_sub using hstep_fin
  let μ : ℕ → PolicySpace n n_u := fun k ↦ if hk : k < N then μ_fin ⟨k, hk⟩ else μ_s
  refine ⟨by rw [h𝔛_le 0 (Nat.zero_le N)]; exact hX₀,
    isInformationTube_iff.mpr ⟨fun k ↦ by
      dsimp only [𝔛]; split_ifs with hk
      · exact hEns_fin ⟨k, Nat.lt_succ_of_le hk⟩
      · exact hEns_S, μ, fun k ↦ ?_⟩,
    fun k X hX ↦ ?_⟩
  · by_cases hk : k < N
    · have hμk : μ k = μ_fin ⟨k, hk⟩ := by dsimp only [μ]; split_ifs; rfl
      rw [hμk, h𝔛_le k (Nat.le_of_lt hk), h𝔛_le (k + 1) (Nat.succ_le_of_lt hk)]
      exact ⟨hμ_fin_adm ⟨k, hk⟩, hμ_fin_sub ⟨k, hk⟩⟩
    · have hμk : μ k = μ_s := by
        dsimp only [μ]; exact dite_eq_right_iff.mpr fun h ↦ False.elim (hk h)
      rw [hμk, h𝔛_gt (k + 1) (by omega)]
      refine ⟨hμ_adm, ?_⟩
      by_cases hkN : k = N
      · subst hkN; rw [h𝔛_le k le_rfl]
        exact (infoStep_mono A B C 𝕎 𝕍
          (polytopicSetFamily_mono Y G (blockMatrix Z₁ Z₂) hterm) μ_s).trans hinv_sub
      · rw [h𝔛_gt k (by omega)]; exact hinv_sub
  · by_cases hk : k < N
    · rw [h𝔛_le k (Nat.le_of_lt hk)] at hX; exact hstate_fin ⟨k, hk⟩ X hX
    · by_cases hkN : k = N
      · subst hkN; rw [h𝔛_le k le_rfl] at hX
        exact hstate_S X (polytopicSetFamily_mono Y G (blockMatrix Z₁ Z₂) hterm hX)
      · rw [h𝔛_gt k (by omega)] at hX; exact hstate_S X hX

/-- **Bridge to Section 5 `IsDualControlFeasible`**: packaging a compact feasible `\label{eq::qp}`
solution satisfying the terminal constraint `z_N ≤ zˢ` produces a
feasible finite-horizon `CompactEnsemble` dual control trajectory in `\label{eq::dcp}`. -/
theorem isDualControlFeasible_of_polytopic_with_terminal
    {m n n_G n_u n_v l₁ l₂ n_H ν kJ N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {C : Matrix (Fin n_v) (Fin n) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    {G : Matrix (Fin n_G) (Fin m) ℝ} {Z₁ : Matrix (Fin l₁) (Fin m) ℝ}
    {Z₂ : Matrix (Fin l₂) (Fin m) ℝ} {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {𝕌 : Compacts (StateSpace n_u)}
    {𝕎 : Compacts (StateSpace n)} {𝕍 : Compacts (StateSpace n_v)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ} {yhat : Fin m → ℝ} {X₀ : Compacts (StateSpace n)}
    {z : Fin (N + 1) → Fin (l₁ + l₂) → ℝ} {ζ₁ : Fin N → Fin l₁ → ℝ} {ζ₂ : Fin N → Fin l₂ → ℝ}
    {ξ : Fin N → Fin kJ → Fin m → ℝ} {u : Fin N → Fin kJ → StateSpace n_u}
    {zS : Fin (l₁ + l₂) → ℝ} {ζ₁S : Fin l₁ → ℝ} {ζ₂S : Fin l₂ → ℝ}
    {ξS : Fin kJ → Fin m → ℝ} {uS : Fin kJ → StateSpace n_u}
    (hX₀_sub : (X₀ : Set (StateSpace n)) ⊆ polytopeSet Y yhat) (hyhat : yhat ∈ configCone G)
    (hΛ : IsVertexRepresentation Y G Λ)
    (hU : Convex ℝ (𝕌 : Set (StateSpace n_u))) (hX_conv : Convex ℝ 𝕏)
    (hW : polytopeSet Y wbar = (𝕎 : Set (StateSpace n)))
    (hV : (𝕍 : Set (StateSpace n_v)).Nonempty) (hkJ : Nonempty (Fin kJ))
    (hΩ_cone : ∀ ζ ∈ metaCone H, ∀ j : Fin kJ, Ω j *ᵥ ζ ∈ configCone G)
    (hΩ_dom : ∀ ζ ∈ metaCone H, ∀ y ∈ paramPolytope G (blockMatrix Z₁ Z₂) ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin kJ ↦ Ω j *ᵥ ζ),
        polytopeSet Y y ⊆ polytopeSet Y y')
    (hTight : HasTightBlockIntersection Y G C 𝕍 Z₁ Z₂ vbar)
    (hfeas : IsPolytopicDualControlFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar yhat z ζ₁ ζ₂ ξ u)
    (hinv : IsPolytopicInvariantFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 (𝕌 : Set (StateSpace n_u))
      wbar vbar zS ζ₁S ζ₂S ξS uS)
    (hterm : ∀ r : Fin (l₁ + l₂), z ⟨N, Nat.lt_succ_self N⟩ r ≤ zS r)
    (hcomp_z : ∀ k : Fin (N + 1), IsCompact (polytopicSetFamily Y G (blockMatrix Z₁ Z₂) (z k))) :
    have hne : ∀ k : Fin (N + 1), (paramPolytope G (blockMatrix Z₁ Z₂) (z k)).Nonempty := by
      intro k
      rcases k with ⟨k_val, _⟩
      cases k_val with
      | zero => exact ⟨yhat, mem_paramPolytope_iff.mpr ⟨hyhat, hfeas.1⟩⟩
      | succ k' =>
        let j₀ : Fin kJ := Classical.arbitrary (Fin kJ)
        have hkf := hfeas.2 ⟨k', by omega⟩
        exact ⟨ξ ⟨k', by omega⟩ j₀, mem_paramPolytope_iff.mpr
          ⟨hkf.2.2.2.2.2.1 j₀, hkf.2.2.2.2.2.2.2 j₀⟩⟩
    let 𝔛 : Fin (N + 1) → CompactEnsemble (StateSpace n) := fun k ↦
      polytopicEnsemble Y G (blockMatrix Z₁ Z₂) (z k) (hne k) (hcomp_z k)
    ∃ μ : Fin N → PolicySpace n n_u, IsDualControlFeasible N A B C 𝕌 𝕎 𝕍 𝕏 X₀ 𝔛 μ := by
  classical
  intro hne 𝔛
  obtain ⟨hX₀, _, hstep_fin, hstate_fin⟩ := dualControl_sound_of_polytopic hX₀_sub hyhat
    hΛ hU hX_conv hW hV hkJ hΩ_cone hΩ_dom hTight hfeas
  obtain ⟨_, hstate_S⟩ :=
    isControlInvariant_of_polytopicInvariant hΛ hU hX_conv hW hV hkJ hΩ_cone hΩ_dom hTight hinv
  choose μ hμ_adm hμ_sub using hstep_fin
  have hX₀' : X₀ ∈ 𝔛 0 := by
    change X₀ ∈ (polytopicEnsemble Y G (blockMatrix Z₁ Z₂) (z 0) (hne 0) (hcomp_z 0) :
      Set (Compacts (StateSpace n)))
    rw [coe_polytopicEnsemble]
    exact hX₀
  have hsub' : ∀ k : Fin N, infoStep A B C 𝕎 𝕍
      (𝔛 k.castSucc : Set (Compacts (StateSpace n))) (μ k) ⊆
      (𝔛 k.succ : Set (Compacts (StateSpace n))) := fun k ↦ by
    change infoStep A B C 𝕎 𝕍 (polytopicEnsemble Y G (blockMatrix Z₁ Z₂) (z k.castSucc)
      (hne k.castSucc) (hcomp_z k.castSucc) : Set (Compacts (StateSpace n))) (μ k) ⊆
      (polytopicEnsemble Y G (blockMatrix Z₁ Z₂) (z k.succ) (hne k.succ) (hcomp_z k.succ) :
        Set (Compacts (StateSpace n)))
    rw [coe_polytopicEnsemble, coe_polytopicEnsemble]
    exact hμ_sub k
  refine ⟨μ, isDualControlFeasible_iff.mpr ⟨hX₀', fun k ↦ ⟨hμ_adm k, hsub' k⟩, fun k X hX ↦ ?_⟩⟩
  change X ∈ (polytopicEnsemble Y G (blockMatrix Z₁ Z₂) (z k) (hne k) (hcomp_z k) :
    Set (Compacts (StateSpace n))) at hX
  rw [coe_polytopicEnsemble] at hX
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
  · exact hstate_fin ⟨k.1, hk⟩ X hX
  · have hk_eq : k = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hk
    subst hk_eq
    exact hstate_S X (polytopicSetFamily_mono Y G (blockMatrix Z₁ Z₂) hterm hX)

/-- When measurement noise `𝕍 = ⊥`, `sensorEnsemble C ⊥ = {⊥}`, so any condition restricted to
`𝔛 ∩ sensorEnsemble C ⊥` is vacuously trivial for state constraints. -/
theorem sensorEnsemble_bot_eq_singleton {n n_v : ℕ} (C : Matrix (Fin n_v) (Fin n) ℝ) :
    (sensorEnsemble C (⊥ : Compacts (StateSpace n_v)) : Set (Compacts (StateSpace n))) =
      {⊥} := by
  ext X
  rw [SetLike.mem_coe, mem_sensorEnsemble_iff, mem_singleton_iff]
  refine ⟨fun ⟨η, hη⟩ ↦ Compacts.ext (eq_empty_iff_forall_notMem.mpr fun x hx ↦ hη x hx),
    fun h ↦ ⟨0, fun x hx ↦ False.elim (by rw [h] at hx; exact hx)⟩⟩

/-- Counterexample showing literal `\label{eq::qp}` (`IsPolytopicDualControlFeasible`) does not
constrain `z_N` against `𝕏`: with `N = 1`, all constraints of `IsPolytopicDualControlFeasible` hold
for `𝕏 = {x | x₀ ≤ 2}`, yet `[-3, 3] ∈ 𝔓(z_1)` exits `𝕏`. -/
theorem polytopic_qp_terminal_unconstrained_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Z₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let Z₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
    let 𝕏 : Set (StateSpace 1) := {x | x 0 ≤ 2}
    let 𝕌 : Set (StateSpace 1) := (closedBallCompact (n := 1) 1 : Set (StateSpace 1))
    let wbar : Fin 2 → ℝ := ![0, 0]
    let vbar : Fin 1 → ℝ := ![2]
    let yhat : Fin 2 → ℝ := ![0, 0]
    let z : Fin 2 → Fin 3 → ℝ := ![ ![0, 0, 0], ![6, 3, 3] ]
    let ζ₁ : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![2]
    let ζ₂ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let ξ : Fin 1 → Fin 4 → Fin 2 → ℝ := fun _ _ ↦ ![0, 0]
    let u : Fin 1 → Fin 4 → StateSpace 1 := fun _ _ ↦ 0
    IsPolytopicDualControlFeasible A B ex1DY ex1DG Z₁ Z₂ ex1DH ex1DΛ ex1DΩ 𝕏 𝕌
      wbar vbar yhat z ζ₁ ζ₂ ξ u ∧
      ∃ X ∈ polytopicSetFamily ex1DY ex1DG (blockMatrix Z₁ Z₂) (z 1),
        ¬ ((X : Set (StateSpace 1)) ⊆ 𝕏) := by
  intro A B Z₁ Z₂ 𝕏 𝕌 wbar vbar yhat z ζ₁ ζ₂ ξ u
  have h0_idx : (finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 2) : Fin 3) = 0 := by
    rw [finSumFinEquiv_apply_left]; rfl
  have h1_idx : (finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) : Fin 3) = 1 := by
    rw [finSumFinEquiv_apply_right]; rfl
  have h2_idx : (finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2) : Fin 3) = 2 := by
    rw [finSumFinEquiv_apply_right]; rfl
  have hZeq : blockMatrix Z₁ Z₂ = ex1DZ := by
    ext (i : Fin (1 + 2)) j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rw [blockMatrix_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
    rcases s with r | r <;> fin_cases r <;> dsimp
    · rw [h0_idx]; fin_cases j <;> simp [Z₁, ex1DZ_def]
    · rw [h1_idx]; fin_cases j <;> simp [Z₂, ex1DZ_def]
    · rw [h2_idx]; fin_cases j <;> simp [Z₂, ex1DZ_def]
  have hζ : blockVec (ζ₁ 0) (ζ₂ 0) = ![2, 1, 1] := by
    ext q
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    rcases s with r | r <;> fin_cases r <;> dsimp
    · rw [blockVec_inl, h0_idx]; simp [ζ₁]
    · rw [blockVec_inr, h1_idx]; simp [ζ₂]
    · rw [blockVec_inr, h2_idx]; simp [ζ₂]
  refine ⟨⟨fun r ↦ by
    rw [hZeq]; fin_cases r <;> simp [ex1DZ_def, yhat, z, Matrix.mulVec, dotProduct],
    fun k ↦ ?_⟩, ?_⟩
  · fin_cases k
    refine ⟨fun _ ↦ by dsimp [𝕌, u]; rw [SetLike.mem_coe, mem_closedBallCompact_one_iff]; simp,
      fun i j ↦ ?_, fun r ↦ by fin_cases r; simp [vbar, ζ₁], fun r ↦ ?_,
      fun i j r ↦ ?_, fun j ↦ ?_, ?_, fun j r ↦ ?_⟩
    · change ((ex1DΛ i *ᵥ (ex1DΩ j *ᵥ blockVec (ζ₁ 0) (ζ₂ 0))) : Fin 1 → ℝ) 0 ≤ 2
      rw [hζ]
      fin_cases i <;> fin_cases j <;>
        simp [ex1DΛ_def, ex1DΩ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two] <;> norm_num
    · fin_cases r <;> dsimp
      · rw [h1_idx]; simp [z, ζ₂]
      · rw [h2_idx]; simp [z, ζ₂]
    · have h0 : (ex1DY *ᵥ (A *ᵥ (ex1DΛ i *ᵥ (ex1DΩ j *ᵥ blockVec (ζ₁ 0) (ζ₂ 0))) +
          B *ᵥ (u 0 j).ofLp) + wbar) r = 0 := by
        fin_cases r <;> simp [A, B, u, wbar, ex1DY_def]
      rw [h0]; fin_cases r <;> simp [ξ]
    · rw [mem_configCone_ex1DG_iff]; simp [ξ]
    · rw [mem_metaCone_ex1DH_iff, hζ]; constructor <;> norm_num
    · rw [hZeq]; fin_cases r <;> simp [ex1DZ_def, ξ, z, Matrix.mulVec, dotProduct]
  · refine ⟨polytopeCompact ex1DY ![3, 3] (isBounded_polytopeSet_ex1DY _), ?_, fun hsub ↦ ?_⟩
    · refine mem_polytopicSetFamily_iff.mpr ⟨![3, 3], mem_paramPolytope_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_configCone_ex1DG_iff]; norm_num
      · rw [hZeq]; intro r; fin_cases r <;>
          simp [ex1DZ_def, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      · rw [coe_polytopeCompact]
    · have h3 : WithLp.toLp 2 ![(3 : ℝ)] ∈
          (polytopeCompact ex1DY ![3, 3] (isBounded_polytopeSet_ex1DY _) : Set (StateSpace 1)) := by
        rw [coe_polytopeCompact, mem_polytopeSet_ex1DY_iff]; norm_num
      have hbad : (3 : ℝ) ≤ 2 := hsub h3
      norm_num at hbad

end PolytopicDualControl

/-! ### Section 6.7: Algebraic-geometric consistency and Rigid Dual MPC -/

section RigidDualMPC

/-- Tightened central state constraint set `\overline{X}` (Section 6.7, line 1357):
`{xbar | ∀ i j, xbar + Λ_i Ω_j ζˢ ∈ 𝕏}`. -/
def rigidTightenedStateSet {m n l₁ l₂ ν kJ : ℕ}
    (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ) (Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ)
    (𝕏 : Set (StateSpace n)) (ζ₁S : Fin l₁ → ℝ) (ζ₂S : Fin l₂ → ℝ) : Set (StateSpace n) :=
  {xbar | ∀ (i : Fin ν) (j : Fin kJ),
    xbar + WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) ∈ 𝕏}

/-- Membership characterization for `rigidTightenedStateSet`. -/
@[simp, grind =]
theorem mem_rigidTightenedStateSet_iff {m n l₁ l₂ ν kJ : ℕ}
    {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ} {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {ζ₁S : Fin l₁ → ℝ} {ζ₂S : Fin l₂ → ℝ} {xbar : StateSpace n} :
    xbar ∈ rigidTightenedStateSet Λ Ω 𝕏 ζ₁S ζ₂S ↔
      ∀ (i : Fin ν) (j : Fin kJ),
        xbar + WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) ∈ 𝕏 := by
  unfold rigidTightenedStateSet; rfl

/-- Tightened central input constraint set `\overline{𝕌}` (Section 6.7, line 1364):
`{ubar | ∀ j, ubar + u_jˢ ∈ 𝕌}`. -/
def rigidTightenedInputSet {n_u kJ : ℕ} (𝕌 : Set (StateSpace n_u))
    (uS : Fin kJ → StateSpace n_u) : Set (StateSpace n_u) :=
  {ubar | ∀ j : Fin kJ, ubar + uS j ∈ 𝕌}

/-- Membership characterization for `rigidTightenedInputSet`. -/
@[simp, grind =]
theorem mem_rigidTightenedInputSet_iff {n_u kJ : ℕ} {𝕌 : Set (StateSpace n_u)}
    {uS : Fin kJ → StateSpace n_u} {ubar : StateSpace n_u} :
    ubar ∈ rigidTightenedInputSet 𝕌 uS ↔ ∀ j : Fin kJ, ubar + uS j ∈ 𝕌 := by
  unfold rigidTightenedInputSet; rfl

/-- Feasibility predicate for Rigid Dual MPC `\label{eq::RDC}` (`paper.tex` lines 1344--1353). -/
def IsRigidDualMPCFeasible {m n n_u l₁ l₂ ν kJ N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n_u) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (Z₁ : Matrix (Fin l₁) (Fin m) ℝ)
    (Z₂ : Matrix (Fin l₂) (Fin m) ℝ) (Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ)
    (Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ)
    (𝕏 : Set (StateSpace n)) (𝕌 : Set (StateSpace n_u)) (yhat : Fin m → ℝ)
    (zS : Fin (l₁ + l₂) → ℝ) (ζ₁S : Fin l₁ → ℝ) (ζ₂S : Fin l₂ → ℝ)
    (uS : Fin kJ → StateSpace n_u)
    (xbar : Fin (N + 1) → StateSpace n) (ubar : Fin N → StateSpace n_u) : Prop :=
  (∀ r : Fin (l₁ + l₂),
    (blockMatrix Z₁ Z₂ *ᵥ yhat) r ≤ ((blockMatrix Z₁ Z₂ * Y) *ᵥ (xbar 0).ofLp + zS) r) ∧
  ∀ k : Fin N,
    xbar k.succ = matLin A (xbar k.castSucc) + matLin B (ubar k) ∧
    ubar k ∈ rigidTightenedInputSet 𝕌 uS ∧
    xbar k.castSucc ∈ rigidTightenedStateSet Λ Ω 𝕏 ζ₁S ζ₂S

/-- **Rigid Dual MPC reduction** (`paper.tex` lines 1334--1355): under an invariant tuple
`(zˢ, ζ₁ˢ, ζ₂ˢ, ξˢ, uˢ)` of `\label{eq::qpInvariant}` and center-shift consistency
`G * Y = 0`, `Z₁ * Y = 0`, `H * (Z * Y) = 0`, `Λ_i * Y = 1`, `Ω_j * (Z * Y) = Y`, shifting the
invariant tube by `(x̄, ū)` of `\label{eq::RDC}` yields feasibility in `\label{eq::qp}`. -/
theorem polytopicFeasible_of_rigidDualMPC {m n n_G n_u l₁ l₂ n_H ν kJ N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n_u) ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {G : Matrix (Fin n_G) (Fin m) ℝ}
    {Z₁ : Matrix (Fin l₁) (Fin m) ℝ} {Z₂ : Matrix (Fin l₂) (Fin m) ℝ}
    {H : Matrix (Fin n_H) (Fin (l₁ + l₂)) ℝ} {Λ : Fin ν → Matrix (Fin n) (Fin m) ℝ}
    {Ω : Fin kJ → Matrix (Fin m) (Fin (l₁ + l₂)) ℝ}
    {𝕏 : Set (StateSpace n)} {𝕌 : Set (StateSpace n_u)}
    {wbar : Fin m → ℝ} {vbar : Fin l₁ → ℝ} {yhat : Fin m → ℝ}
    {zS : Fin (l₁ + l₂) → ℝ} {ζ₁S : Fin l₁ → ℝ} {ζ₂S : Fin l₂ → ℝ}
    {ξS : Fin kJ → Fin m → ℝ} {uS : Fin kJ → StateSpace n_u}
    {xbar : Fin (N + 1) → StateSpace n} {ubar : Fin N → StateSpace n_u}
    (hinv : IsPolytopicInvariantFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 𝕌 wbar vbar zS ζ₁S ζ₂S ξS uS)
    (hGY : G * Y = 0) (hZ₁Y : Z₁ * Y = 0) (hHZY : H * (blockMatrix Z₁ Z₂ * Y) = 0)
    (hΛY : ∀ i : Fin ν, Λ i * Y = 1) (hΩZY : ∀ j : Fin kJ, Ω j * (blockMatrix Z₁ Z₂ * Y) = Y)
    (hrdc : IsRigidDualMPCFeasible A B Y Z₁ Z₂ Λ Ω 𝕏 𝕌 yhat zS ζ₁S ζ₂S uS xbar ubar) :
    let Z := blockMatrix Z₁ Z₂
    IsPolytopicDualControlFeasible A B Y G Z₁ Z₂ H Λ Ω 𝕏 𝕌 wbar vbar yhat
      (fun k ↦ (Z * Y) *ᵥ (xbar k).ofLp + zS) (fun _ ↦ ζ₁S)
      (fun k ↦ (Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp + ζ₂S)
      (fun k j ↦ Y *ᵥ (xbar k.succ).ofLp + ξS j) (fun k j ↦ ubar k + uS j) := by
  intro Z; rcases hinv with ⟨_, _, hvS, hz2S, hstepS, hξS, hζS, hzS⟩
  rcases hrdc with ⟨hz0, hk_rdc⟩
  have hZY_inl : ∀ (x : StateSpace n) (r : Fin l₁),
      ((Z * Y) *ᵥ x.ofLp) (finSumFinEquiv (Sum.inl r)) = 0 := fun x r ↦ by
    dsimp only [Z]
    rw [← Matrix.mulVec_mulVec, blockMatrix_mulVec_inl, Matrix.mulVec_mulVec, hZ₁Y,
      Matrix.zero_mulVec, Pi.zero_apply]
  have hZY_inr : ∀ (x : StateSpace n) (r : Fin l₂),
      ((Z * Y) *ᵥ x.ofLp) (finSumFinEquiv (Sum.inr r)) = ((Z₂ * Y) *ᵥ x.ofLp) r := fun x r ↦ by
    dsimp only [Z]; rw [← Matrix.mulVec_mulVec, blockMatrix_mulVec_inr, Matrix.mulVec_mulVec]
  have hζ_eq : ∀ k : Fin N, blockVec ζ₁S ((Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp + ζ₂S) =
      (Z * Y) *ᵥ (xbar k.castSucc).ofLp + blockVec ζ₁S ζ₂S := fun k ↦ by
    ext i; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i; rcases s with r | r
    · rw [blockVec_inl]; change _ = ((Z * Y) *ᵥ _) _ + blockVec _ _ _
      rw [blockVec_inl, hZY_inl, zero_add]
    · rw [blockVec_inr]; change _ = ((Z * Y) *ᵥ _) _ + blockVec _ _ _
      rw [blockVec_inr, hZY_inr]; rfl
  have hΛΩ : ∀ (k : Fin N) (i : Fin ν) (j : Fin kJ),
      Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ((Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp + ζ₂S)) =
        (xbar k.castSucc).ofLp + Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S) := fun k i j ↦ by
    rw [hζ_eq k, Matrix.mulVec_add, Matrix.mulVec_add]; congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hΩZY j, hΛY i,
      Matrix.one_mulVec]
  refine ⟨hz0, fun k ↦ ?_⟩
  rcases hk_rdc k with ⟨hx_dyn, hu_bar, hx_bar⟩
  have hxsucc : (xbar k.succ).ofLp = A *ᵥ (xbar k.castSucc).ofLp + B *ᵥ (ubar k).ofLp := by
    ext r; rw [hx_dyn]; simp only [PiLp.add_apply, matLin_apply_coord, Pi.add_apply]
  refine ⟨fun j ↦ (mem_rigidTightenedInputSet_iff.mp hu_bar) j, fun i j ↦ ?_,
    hvS, fun r ↦ ?_, fun i j r ↦ ?_, fun j ↦ ?_, ?_, fun j r ↦ ?_⟩
  · have hvec : (WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ
          blockVec ζ₁S ((Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp + ζ₂S))) : StateSpace n) =
        xbar k.castSucc + WithLp.toLp 2 (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) := by
      ext r; simp [hΛΩ k i j]
    rw [hvec]; exact (mem_rigidTightenedStateSet_iff.mp hx_bar) i j
  · change ((Z * Y) *ᵥ (xbar k.castSucc).ofLp) (finSumFinEquiv (Sum.inr r)) +
        zS (finSumFinEquiv (Sum.inr r)) ≤ ((Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp) r + ζ₂S r
    rw [hZY_inr]; exact add_le_add_right (hz2S r) _
  · have hLHS : Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ
          blockVec ζ₁S ((Z₂ * Y) *ᵥ (xbar k.castSucc).ofLp + ζ₂S))) +
          B *ᵥ (ubar k + uS j).ofLp) + wbar = Y *ᵥ (xbar k.succ).ofLp +
        (Y *ᵥ (A *ᵥ (Λ i *ᵥ (Ω j *ᵥ blockVec ζ₁S ζ₂S)) + B *ᵥ (uS j).ofLp) + wbar) := by
      rw [hΛΩ k i j, show (ubar k + uS j).ofLp = (ubar k).ofLp + (uS j).ofLp from rfl, hxsucc]
      simp only [Matrix.mulVec_add]; abel
    rw [hLHS]; exact add_le_add_right (hstepS i j r) _
  · rw [mem_configCone_iff]; intro r
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hGY, Matrix.zero_mulVec, zero_add]
    exact (mem_configCone_iff.mp (hξS j)) r
  · rw [mem_metaCone_iff]; intro r
    rw [hζ_eq k, Matrix.mulVec_add, Matrix.mulVec_mulVec, hHZY, Matrix.zero_mulVec, zero_add]
    exact (mem_metaCone_iff.mp hζS) r
  · change (Z *ᵥ (Y *ᵥ (xbar k.succ).ofLp + ξS j)) r ≤
      ((Z * Y) *ᵥ (xbar k.succ).ofLp) r + zS r
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply]; exact add_le_add_right (hzS j r) _

end RigidDualMPC

/-! ### Section 6.7 complexity counts (`paper.tex` lines 1319--1322) -/

section PolytopicComplexity

/-- Number of scalar optimization variables `n_opt` of `\label{eq::qp}`
(`paper.tex` line 1320). -/
def polytopicOptDim (N l kJ n_u m : ℕ) : ℕ :=
  (2 * N + 1) * l + N * kJ * (n_u + m)

/-- Exact variable count accounting over `z`, `ζ`, `ξ`, and `u`. -/
theorem polytopicOptDim_eq (N l kJ n_u m : ℕ) :
    (N + 1) * l + N * l + N * kJ * m + N * kJ * n_u = polytopicOptDim N l kJ n_u m := by
  unfold polytopicOptDim; ring

/-- Constraint count `n_con` printed in `paper.tex` line 1321 (overcounting `H ζ_k ≤ 0` by
`(|𝕁| - 1) * n_H` per stage `k`). -/
def polytopicConPaper (N l n_G n_H kJ n_U ν m n_X : ℕ) : ℕ :=
  N * (l + kJ * (n_G + n_H + l + n_U + ν * (m + n_X))) + l

/-- Exact constraint count of `\label{eq::qp}` (`paper.tex` lines 1252--1258): `H ζ_k ≤ 0` appears
once per stage `k`, rather than `|𝕁|` times. -/
def polytopicConExact (N l n_G n_H kJ n_U ν m n_X : ℕ) : ℕ :=
  N * (l + n_H + kJ * (n_G + l + n_U + ν * (m + n_X))) + l

/-- Exact gap between `polytopicConPaper` (`paper.tex` line 1321) and `polytopicConExact`:
`polytopicConPaper` exceeds `polytopicConExact` by `N * (kJ - 1) * n_H`. -/
theorem polytopicConPaper_eq_add {N l n_G n_H kJ n_U ν m n_X : ℕ} (hkJ : 1 ≤ kJ) :
    polytopicConPaper N l n_G n_H kJ n_U ν m n_X =
      polytopicConExact N l n_G n_H kJ n_U ν m n_X + N * (kJ - 1) * n_H := by
  unfold polytopicConPaper polytopicConExact
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hkJ
  simp only [Nat.add_sub_cancel]; ring

/-- Strict overcount `polytopicConExact < polytopicConPaper` when `N ≥ 1`, `kJ ≥ 2`, `n_H ≥ 1`. -/
theorem polytopicConExact_lt_polytopicConPaper {N l n_G n_H kJ n_U ν m n_X : ℕ}
    (hN : 1 ≤ N) (hkJ : 2 ≤ kJ) (hnH : 1 ≤ n_H) :
    polytopicConExact N l n_G n_H kJ n_U ν m n_X <
      polytopicConPaper N l n_G n_H kJ n_U ν m n_X := by
  rw [polytopicConPaper_eq_add (le_trans (by decide) hkJ)]
  have hpos : 0 < N * (kJ - 1) * n_H :=
    Nat.mul_pos (Nat.mul_pos hN (Nat.sub_pos_of_lt hkJ)) hnH
  omega

end PolytopicComplexity

/-! ### Joint non-vacuity witness for Sections 6.3, 6.5, 6.6, and 6.7 -/

section PolytopicControlWitness1D

/-- 1D system dynamics `A = [1/2]`. -/
noncomputable def ex1DA : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 2]]

/-- 1D control matrix `B = [1]`. -/
def ex1DB : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]

/-- 1D sensor matrix `C = [1]`. -/
def ex1DC : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]

/-- Top sensor block `Z₁ = [1, 1]` of `ex1DZ`. -/
def ex1DZ₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]

/-- Bottom state/shape block `Z₂ = I₂` of `ex1DZ`. -/
def ex1DZ₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]

private lemma finSum12_0 :
    (finSumFinEquiv (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 2) : Fin 3) = 0 := by
  rw [finSumFinEquiv_apply_left]; rfl

private lemma finSum12_1 :
    (finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2) : Fin 3) = 1 := by
  rw [finSumFinEquiv_apply_right]; rfl

private lemma finSum12_2 :
    (finSumFinEquiv (Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2) : Fin 3) = 2 := by
  rw [finSumFinEquiv_apply_right]; rfl

/-- Block decomposition `ex1DZ = blockMatrix ex1DZ₁ ex1DZ₂`. -/
theorem ex1DZ_eq_blockMatrix : ex1DZ = blockMatrix ex1DZ₁ ex1DZ₂ := by
  ext (i : Fin (1 + 2)) j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  rw [blockMatrix_def, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
  rcases s with r | r <;> fin_cases r <;> dsimp
  · rw [finSum12_0]; fin_cases j <;> simp [ex1DZ₁, ex1DZ_def]
  · rw [finSum12_1]; fin_cases j <;> simp [ex1DZ₂, ex1DZ_def]
  · rw [finSum12_2]; fin_cases j <;> simp [ex1DZ₂, ex1DZ_def]

/-- Algebraic-geometric identity `ex1DZ₁ * ex1DY = 0`. -/
theorem ex1DZ₁_mul_ex1DY : ex1DZ₁ * ex1DY = 0 := by
  ext i j; fin_cases i; fin_cases j
  simp [ex1DZ₁, ex1DY_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- 1D state constraint `𝕏 = [-3, 3]`. -/
def ex1DX : Set (StateSpace 1) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3}

/-- 1D input constraint `𝕌 = [-2, 2]`. -/
noncomputable def ex1DU : Compacts (StateSpace 1) := closedBallCompact 2

/-- 1D disturbance set `𝕎 = [-1/2, 1/2]`. -/
noncomputable def ex1DW : Compacts (StateSpace 1) := closedBallCompact (1 / 2)

/-- Facet offset parameter `w̄ = [1/2, 1/2]` representing `[-1/2, 1/2]`. -/
noncomputable def ex1DWBar : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- 1D sensor noise set `𝕍 = [-1, 1]`. -/
noncomputable def ex1DV : Compacts (StateSpace 1) := closedBallCompact 1

/-- Sensor parameter `v̄ = [2]` representing `diam [-1, 1] = 2`. -/
def ex1DVBar : Fin 1 → ℝ := ![2]

/-- Initial information set `X₀ = [0, 2]`. -/
noncomputable def ex1DX0 : Compacts (StateSpace 1) :=
  polytopeCompact ex1DY ![2, 0] (isBounded_polytopeSet_ex1DY _)

private lemma convex_ex1DX : Convex ℝ ex1DX := fun x hx y hy a b ha hb hab ↦ by
  change (a • x + b • y) 0 ∈ Set.Icc (-3 : ℝ) 3
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private lemma convex_ex1DU : Convex ℝ (ex1DU : Set (StateSpace 1)) := by
  dsimp only [ex1DU]; rw [coe_closedBallCompact]; exact convex_closedBall 0 2

private lemma polytopeSet_ex1DY_ex1DWBar_eq :
    polytopeSet ex1DY ex1DWBar = (ex1DW : Set (StateSpace 1)) := by
  ext x; dsimp only [ex1DW]
  rw [mem_polytopeSet_ex1DY_iff, SetLike.mem_coe, mem_closedBallCompact_one_iff]
  simp only [ex1DWBar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma isBounded_paramPolytope_ex1D (z : Fin 3 → ℝ) :
    Bornology.IsBounded (paramPolytope ex1DG ex1DZ z) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
  refine ⟨|z 1| + |z 2|, fun y hy ↦ ?_⟩
  rw [mem_paramPolytope_iff, mem_configCone_ex1DG_iff] at hy
  have hz1 := hy.2 1; have hz2 := hy.2 2
  simp only [ex1DZ_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_two] at hz1 hz2
  have hy0_le : y 0 ≤ z 1 := by linarith
  have hy1_le : y 1 ≤ z 2 := by linarith
  have hy_cone : -y 1 ≤ y 0 := hy.1
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  intro i; fin_cases i <;> dsimp <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (z 1), le_abs_self (z 2), neg_le_abs (z 1), neg_le_abs (z 2)]

/-- Polytopic representation of the 1D sensor ensemble `IsPolytopicSensorEnsemble`. -/
theorem ex1D_sensorEnsemble_eq :
    IsPolytopicSensorEnsemble ex1DY ex1DG ex1DC ex1DV ex1DZ₁ ex1DVBar := by
  have hCx : ∀ x : StateSpace 1, (matLin ex1DC x) 0 = x 0 := fun x ↦ by
    rw [matLin_apply_coord]; simp [ex1DC, Matrix.mulVec, dotProduct]
  intro X; rw [mem_sensorEnsemble_iff]; constructor
  · rintro ⟨η, hη⟩
    refine ⟨![η 0 + 1, 1 - η 0], mem_configCone_ex1DG_iff.mpr (by dsimp; linarith),
      fun x hx ↦ ?_, fun r ↦ ?_⟩
    · rw [mem_polytopeSet_ex1DY_iff]
      have hmem := mem_closedBallCompact_one_iff.mp (hη x hx)
      simp only [PiLp.sub_apply, hCx] at hmem
      exact ⟨by dsimp; linarith [hmem.2], by dsimp; linarith [hmem.1]⟩
    · fin_cases r; simp [ex1DZ₁, ex1DVBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
  · rintro ⟨y, _, hXy, hy1⟩
    have hv := hy1 0
    simp only [ex1DZ₁, ex1DVBar, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two] at hv
    refine ⟨EuclideanSpace.single 0 ((y 0 - y 1) / 2), fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe]
    dsimp only [ex1DV]
    rw [mem_closedBallCompact_one_iff]
    obtain ⟨hl, hu⟩ := mem_polytopeSet_ex1DY_iff.mp (hXy hx)
    have hη0 : (EuclideanSpace.single (0 : Fin 1) ((y 0 - y 1) / 2) : StateSpace 1) 0 =
        (y 0 - y 1) / 2 := by simp
    rw [PiLp.sub_apply, hCx, hη0]; constructor <;> linarith

/-- Tight block intersection for the 1D system template `(ex1DY, ex1DG, ex1DZ₁, ex1DZ₂)`. -/
theorem ex1D_tightBlockIntersection :
    HasTightBlockIntersection ex1DY ex1DG ex1DC ex1DV ex1DZ₁ ex1DZ₂ ex1DVBar := by
  have hCx : ∀ x : StateSpace 1, (matLin ex1DC x) 0 = x 0 := fun x ↦ by
    rw [matLin_apply_coord]; simp [ex1DC, Matrix.mulVec, dotProduct]
  intro z₁ z₂ X hP hV
  obtain ⟨yA, hyA, hXyA⟩ := mem_polytopicSetFamily_iff.mp hP
  obtain ⟨hyAG, hZ⟩ := mem_paramPolytope_iff.mp hyA
  obtain ⟨hZ1, hZ2⟩ := blockMatrix_mulVec_le_iff.mp hZ
  have hyAG' : -yA 1 ≤ yA 0 := mem_configCone_ex1DG_iff.mp hyAG
  have hz1_0 : yA 0 + yA 1 ≤ z₁ 0 := by
    simpa [ex1DZ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hZ1 0
  have hz2_0 : yA 0 ≤ z₂ 0 := by
    simpa [ex1DZ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hZ2 0
  have hz2_1 : yA 1 ≤ z₂ 1 := by
    simpa [ex1DZ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hZ2 1
  obtain ⟨η, hη⟩ := mem_sensorEnsemble_iff.mp hV
  rcases (X : Set (StateSpace 1)).eq_empty_or_nonempty with hXe | ⟨x₀, hx₀⟩
  · refine ⟨![z₂ 0, -z₂ 0], mem_configCone_ex1DG_iff.mpr (by dsimp; linarith),
      fun x hx ↦ False.elim (by rw [hXe] at hx; exact hx), fun r ↦ ?_, fun r ↦ ?_⟩
    · fin_cases r; dsimp
      simp only [ex1DZ₁, ex1DVBar, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
      exact le_min (by linarith) (by norm_num)
    · fin_cases r <;> dsimp <;>
        simp only [ex1DZ₂, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two] <;> linarith
  · have hx₀_yA := mem_polytopeSet_ex1DY_iff.mp (hXyA hx₀)
    have hx₀_V := mem_closedBallCompact_one_iff.mp (hη x₀ hx₀)
    simp only [PiLp.sub_apply, hCx] at hx₀_V
    let y' : Fin 2 → ℝ := ![min (yA 0) (η 0 + 1), min (yA 1) (1 - η 0)]
    refine ⟨y', mem_configCone_ex1DG_iff.mpr ?_, fun x hx ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
    · have hy'0 : x₀ 0 ≤ y' 0 := le_min hx₀_yA.2 (by linarith [hx₀_V.1])
      have hy'1 : -x₀ 0 ≤ y' 1 := le_min (by linarith [hx₀_yA.1]) (by linarith [hx₀_V.2])
      linarith
    · have hx_yA := mem_polytopeSet_ex1DY_iff.mp (hXyA hx)
      have hx_V := mem_closedBallCompact_one_iff.mp (hη x hx)
      simp only [PiLp.sub_apply, hCx] at hx_V
      rw [mem_polytopeSet_ex1DY_iff]
      have hy'1_lo : -x 0 ≤ y' 1 := le_min (by linarith [hx_yA.1]) (by linarith [hx_V.2])
      exact ⟨by linarith, le_min hx_yA.2 (by linarith [hx_V.1])⟩
    · fin_cases r; dsimp [y']
      simp only [ex1DZ₁, ex1DVBar, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two]
      exact le_min (by linarith [min_le_left (yA 0) (η 0 + 1), min_le_left (yA 1) (1 - η 0)])
        (by linarith [min_le_right (yA 0) (η 0 + 1), min_le_right (yA 1) (1 - η 0)])
    · fin_cases r <;> dsimp [y'] <;>
        simp only [ex1DZ₂, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, one_mul, zero_mul,
          add_zero, zero_add]
      · exact (min_le_left _ _).trans hz2_0
      · exact (min_le_left _ _).trans hz2_1

/-- **Joint non-vacuity witness for Sections 6.3, 6.5, 6.6, and 6.7**: simultaneously
satisfies `IsPolytopicSensorEnsemble`, `HasTightBlockIntersection`, `IsPolytopicInvariantFeasible`,
`IsRigidDualMPCFeasible`, `polytopicFeasible_of_rigidDualMPC`, `polytopic_tube_soundness`,
`isControlInvariant_of_polytopicInvariant`,
`isInformationTube_of_polytopicDualControl_with_terminal`, and
`isDualControlFeasible_of_polytopic_with_terminal` on a non-degenerate 1D linear system with
initial interval `X₀ = [0, 2]`. -/
theorem ex1D_polytopic_joint_witness :
    let zS : Fin 3 → ℝ := ![2, 1, 1]
    let ζ₁S : Fin 1 → ℝ := ![2]
    let ζ₂S : Fin 2 → ℝ := ![1, 1]
    let ξS : Fin 4 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let uS : Fin 4 → StateSpace 1 :=
      ![0, 0, WithLp.toLp 2 ![-1 / 2], WithLp.toLp 2 ![1 / 2]]
    let xbar : Fin 2 → StateSpace 1 := ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![0]]
    let ubar : Fin 1 → StateSpace 1 := ![WithLp.toLp 2 ![-1 / 2]]
    let Z := blockMatrix ex1DZ₁ ex1DZ₂
    let z : Fin 2 → Fin 3 → ℝ := fun k ↦ (Z * ex1DY) *ᵥ (xbar k).ofLp + zS
    let ζ₁ : Fin 1 → Fin 1 → ℝ := fun _ ↦ ζ₁S
    let ζ₂ : Fin 1 → Fin 2 → ℝ := fun k ↦ (ex1DZ₂ * ex1DY) *ᵥ (xbar k.castSucc).ofLp + ζ₂S
    let ξ : Fin 1 → Fin 4 → Fin 2 → ℝ := fun k j ↦ ex1DY *ᵥ (xbar k.succ).ofLp + ξS j
    let u : Fin 1 → Fin 4 → StateSpace 1 := fun k j ↦ ubar k + uS j
    IsPolytopicSensorEnsemble ex1DY ex1DG ex1DC ex1DV ex1DZ₁ ex1DVBar ∧
    HasTightBlockIntersection ex1DY ex1DG ex1DC ex1DV ex1DZ₁ ex1DZ₂ ex1DVBar ∧
    IsPolytopicInvariantFeasible ex1DA ex1DB ex1DY ex1DG ex1DZ₁ ex1DZ₂ ex1DH ex1DΛ ex1DΩ
      ex1DX (ex1DU : Set (StateSpace 1)) ex1DWBar ex1DVBar zS ζ₁S ζ₂S ξS uS ∧
    IsRigidDualMPCFeasible ex1DA ex1DB ex1DY ex1DZ₁ ex1DZ₂ ex1DΛ ex1DΩ
      ex1DX (ex1DU : Set (StateSpace 1)) ![2, 0] zS ζ₁S ζ₂S uS xbar ubar ∧
    IsPolytopicDualControlFeasible ex1DA ex1DB ex1DY ex1DG ex1DZ₁ ex1DZ₂ ex1DH ex1DΛ ex1DΩ
      ex1DX (ex1DU : Set (StateSpace 1)) ex1DWBar ex1DVBar ![2, 0] z ζ₁ ζ₂ ξ u ∧
    (∃ μ₀ : PolicySpace 1 1, IsAdmissiblePolicy ex1DU μ₀ ∧
      infoStep ex1DA ex1DB ex1DC ex1DW ex1DV (polytopicSetFamily ex1DY ex1DG Z (z 0)) μ₀ ⊆
        polytopicSetFamily ex1DY ex1DG Z (z 1)) ∧
    (IsControlInvariant ex1DA ex1DB ex1DC ex1DU ex1DW ex1DV
        (polytopicSetFamily ex1DY ex1DG Z zS) ∧
      ∀ X ∈ polytopicSetFamily ex1DY ex1DG Z zS, (X : Set (StateSpace 1)) ⊆ ex1DX) ∧
    (let 𝔛 : ℕ → Set (Compacts (StateSpace 1)) := fun k ↦
        if hk : k ≤ 1 then polytopicSetFamily ex1DY ex1DG Z (z ⟨k, Nat.lt_succ_of_le hk⟩)
        else polytopicSetFamily ex1DY ex1DG Z zS;
      ex1DX0 ∈ 𝔛 0 ∧ IsInformationTube ex1DA ex1DB ex1DC ex1DU ex1DW ex1DV 𝔛 ∧
        ∀ k : ℕ, ∀ X ∈ 𝔛 k, (X : Set (StateSpace 1)) ⊆ ex1DX) ∧
    (∃ (hne : ∀ k : Fin 2, (paramPolytope ex1DG Z (z k)).Nonempty)
        (hc : ∀ k : Fin 2, IsCompact (polytopicSetFamily ex1DY ex1DG Z (z k)))
        (μ : Fin 1 → PolicySpace 1 1),
      IsDualControlFeasible 1 ex1DA ex1DB ex1DC ex1DU ex1DW ex1DV ex1DX ex1DX0
        (fun k ↦ polytopicEnsemble ex1DY ex1DG Z (z k) (hne k) (hc k)) μ) := by
  intro zS ζ₁S ζ₂S ξS uS xbar ubar Z z ζ₁ ζ₂ ξ u
  have hZ_eq : Z = ex1DZ := ex1DZ_eq_blockMatrix.symm
  have hV_ne : (ex1DV : Set (StateSpace 1)).Nonempty :=
    ⟨0, by dsimp [ex1DV]; rw [coe_closedBallCompact]; simp⟩
  have hζS : blockVec ζ₁S ζ₂S = ![2, 1, 1] := by
    ext q; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    rcases s with r | r <;> fin_cases r <;> dsimp
    · rw [blockVec_inl, finSum12_0]; simp [ζ₁S]
    · rw [blockVec_inr, finSum12_1]; simp [ζ₂S]
    · rw [blockVec_inr, finSum12_2]; simp [ζ₂S]
  have hinv : IsPolytopicInvariantFeasible ex1DA ex1DB ex1DY ex1DG ex1DZ₁ ex1DZ₂ ex1DH ex1DΛ
      ex1DΩ ex1DX (ex1DU : Set (StateSpace 1)) ex1DWBar ex1DVBar zS ζ₁S ζ₂S ξS uS := by
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_, fun r ↦ by fin_cases r; simp [ex1DVBar, ζ₁S],
      fun r ↦ ?_, fun i j r ↦ ?_, fun j ↦ ?_, ?_, fun j r ↦ ?_⟩
    · dsimp [ex1DU]; rw [coe_closedBallCompact, Metric.mem_closedBall, dist_zero_right,
        EuclideanSpace.norm_eq]
      fin_cases j <;> simp [uS] <;> norm_num
    · change ((ex1DΛ i *ᵥ (ex1DΩ j *ᵥ blockVec ζ₁S ζ₂S)) : Fin 1 → ℝ) 0 ∈ Set.Icc (-3 : ℝ) 3
      rw [hζS]
      fin_cases i <;> fin_cases j <;>
        simp [ex1DΛ_def, ex1DΩ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two] <;> norm_num
    · fin_cases r <;> dsimp
      · rw [finSum12_1]; simp [zS, ζ₂S]
      · rw [finSum12_2]; simp [zS, ζ₂S]
    · rw [hζS]
      fin_cases i <;> fin_cases j <;> fin_cases r <;>
        simp [ex1DA, ex1DB, ex1DY_def, ex1DΛ_def, ex1DΩ_def, ex1DWBar, uS, ξS,
          dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [mem_configCone_ex1DG_iff]; simp [ξS]
    · rw [mem_metaCone_ex1DH_iff, hζS]; constructor <;> norm_num
    · rw [show blockMatrix ex1DZ₁ ex1DZ₂ = ex1DZ from ex1DZ_eq_blockMatrix.symm]
      fin_cases r <;>
        simp [ex1DZ_def, ξS, zS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hrdc : IsRigidDualMPCFeasible ex1DA ex1DB ex1DY ex1DZ₁ ex1DZ₂ ex1DΛ ex1DΩ
      ex1DX (ex1DU : Set (StateSpace 1)) ![2, 0] zS ζ₁S ζ₂S uS xbar ubar := by
    refine ⟨fun r ↦ ?_, fun k ↦ ?_⟩
    · change (blockMatrix ex1DZ₁ ex1DZ₂ *ᵥ ![2, 0]) r ≤
        ((blockMatrix ex1DZ₁ ex1DZ₂ * ex1DY) *ᵥ (xbar 0).ofLp + zS) r
      rw [show blockMatrix ex1DZ₁ ex1DZ₂ = ex1DZ from ex1DZ_eq_blockMatrix.symm]
      fin_cases r <;>
        simp [ex1DZ_def, ex1DY_def, xbar, zS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases k; refine ⟨?_, fun j ↦ ?_, fun i j ↦ ?_⟩
      · ext q; fin_cases q; rw [PiLp.add_apply, matLin_apply_coord, matLin_apply_coord]
        simp [ex1DA, ex1DB, xbar, ubar, Matrix.mulVec, dotProduct]; norm_num
      · dsimp [ex1DU]; rw [coe_closedBallCompact, Metric.mem_closedBall, dist_zero_right,
          EuclideanSpace.norm_eq]
        fin_cases j <;> simp [ubar, uS] <;> norm_num
      · change ((xbar 0).ofLp + (ex1DΛ i *ᵥ (ex1DΩ j *ᵥ blockVec ζ₁S ζ₂S))) 0 ∈
          Set.Icc (-3 : ℝ) 3
        rw [hζS]
        fin_cases i <;> fin_cases j <;>
          simp [xbar, ex1DΛ_def, ex1DΩ_def, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hHZY : ex1DH * (Z * ex1DY) = 0 := by rw [hZ_eq]; exact ex1DH_mul_ex1DZ_mul_ex1DY
  have hΩZY : ∀ j : Fin 4, ex1DΩ j * (Z * ex1DY) = ex1DY := fun j ↦ by
    rw [hZ_eq]; exact ex1DΩ_mul_ex1DZ_mul_ex1DY j
  have hfeas : IsPolytopicDualControlFeasible ex1DA ex1DB ex1DY ex1DG ex1DZ₁ ex1DZ₂ ex1DH
      ex1DΛ ex1DΩ ex1DX (ex1DU : Set (StateSpace 1)) ex1DWBar ex1DVBar ![2, 0] z ζ₁ ζ₂ ξ u :=
    polytopicFeasible_of_rigidDualMPC hinv ex1DG_mul_ex1DY ex1DZ₁_mul_ex1DY hHZY
      ex1DΛ_mul_ex1DY hΩZY hrdc
  have hΩ_cone : ∀ ζ ∈ metaCone ex1DH, ∀ j : Fin 4, ex1DΩ j *ᵥ ζ ∈ configCone ex1DG := by
    intro ζ hζ j
    have hm : ex1DΩ j *ᵥ ζ ∈ paramPolytope ex1DG ex1DZ ζ := by
      rw [paramPolytope_eq_convexHull_of_isMetaVertexRepresentation
        ex1D_isMetaVertexRepresentation hζ]
      exact subset_convexHull ℝ _ ⟨j, rfl⟩
    exact (mem_paramPolytope_iff.mp hm).1
  have hΩ_dom : ∀ ζ ∈ metaCone ex1DH, ∀ y ∈ paramPolytope ex1DG Z ζ,
      ∃ y' ∈ convexHull ℝ (Set.range fun j : Fin 4 ↦ ex1DΩ j *ᵥ ζ),
        polytopeSet ex1DY y ⊆ polytopeSet ex1DY y' := by
    intro ζ hζ y hy
    rw [hZ_eq, paramPolytope_eq_convexHull_of_isMetaVertexRepresentation
      ex1D_isMetaVertexRepresentation hζ] at hy
    exact ⟨y, hy, Subset.rfl⟩
  have hX0_sub : (ex1DX0 : Set (StateSpace 1)) ⊆ polytopeSet ex1DY ![2, 0] := by
    dsimp only [ex1DX0]; rw [coe_polytopeCompact]
  have hyhat : (![2, 0] : Fin 2 → ℝ) ∈ configCone ex1DG := by
    rw [mem_configCone_ex1DG_iff]; norm_num
  have hx1_zero : (xbar 1).ofLp = 0 := by ext i; fin_cases i; simp [xbar]
  have hterm : ∀ r : Fin 3, z ⟨1, by decide⟩ r ≤ zS r := fun r ↦ by
    change ((Z * ex1DY) *ᵥ (xbar 1).ofLp + zS) r ≤ zS r
    rw [hx1_zero, Matrix.mulVec_zero, zero_add]
  have hcomp_z : ∀ k : Fin 2, IsCompact (polytopicSetFamily ex1DY ex1DG Z (z k)) := fun k ↦ by
    rw [hZ_eq]
    exact isCompact_polytopicSetFamily_of_isBounded ex1DY ex1DG ex1DZ (z k)
      (isBounded_paramPolytope_ex1D (z k)) isBounded_polytopeSet_ex1DY
  have hkf0 := hfeas.2 0
  have hstep : (z 0, z 1) ∈ polytopicStepSet ex1DA ex1DB ex1DY ex1DG ex1DZ₁ ex1DZ₂ ex1DH
      ex1DΛ ex1DΩ ex1DU ex1DWBar ex1DVBar :=
    mem_polytopicStepSet_iff.mpr ⟨ζ₁ 0, ζ₂ 0, ξ 0, u 0, hkf0.1, hkf0.2.2.1, hkf0.2.2.2.1,
      hkf0.2.2.2.2.1, hkf0.2.2.2.2.2.1, hkf0.2.2.2.2.2.2.1, hkf0.2.2.2.2.2.2.2⟩
  refine ⟨ex1D_sensorEnsemble_eq, ex1D_tightBlockIntersection, hinv, hrdc, hfeas,
    polytopic_tube_soundness ex1D_isVertexRepresentation convex_ex1DU polytopeSet_ex1DY_ex1DWBar_eq
      ⟨0⟩ hΩ_cone hΩ_dom ex1D_tightBlockIntersection hstep,
    isControlInvariant_of_polytopicInvariant ex1D_isVertexRepresentation convex_ex1DU convex_ex1DX
      polytopeSet_ex1DY_ex1DWBar_eq hV_ne ⟨0⟩ hΩ_cone hΩ_dom ex1D_tightBlockIntersection hinv,
    isInformationTube_of_polytopicDualControl_with_terminal hX0_sub hyhat
      ex1D_isVertexRepresentation convex_ex1DU convex_ex1DX polytopeSet_ex1DY_ex1DWBar_eq hV_ne ⟨0⟩
      hΩ_cone hΩ_dom ex1D_tightBlockIntersection hfeas hinv hterm,
    ⟨_, hcomp_z, isDualControlFeasible_of_polytopic_with_terminal hX0_sub hyhat
      ex1D_isVertexRepresentation convex_ex1DU convex_ex1DX polytopeSet_ex1DY_ex1DWBar_eq hV_ne ⟨0⟩
      hΩ_cone hΩ_dom ex1D_tightBlockIntersection hfeas hinv hterm hcomp_z⟩⟩

end PolytopicControlWitness1D

end Papers.arxiv_2307_04146
