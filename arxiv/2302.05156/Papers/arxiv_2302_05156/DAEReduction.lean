module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.Defs
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear DAE Equivalence, Normal Forms, Pencil Ranks, and Trajectory Gluing

Linear-algebraic and trajectory-level reduction lemmas for `(d/dt)(E x) = A x + B u`
(`arXiv:2302.05156v1`, Subsection 2.2).
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ENNReal

local notation "M[" a ", " b ", " R "]" => Matrix (Fin a) (Fin b) R
local notation "V[" a ", " R "]" => Fin a → R

/-! ### 1. Block Vector and `2 × 2` Block Matrix Operations -/
/-- Concatenation `(v₁, v₂)` of `v₁ : Fin n₁ → R` and `v₂ : Fin n₂ → R` on `Fin (n₁ + n₂)`. -/
def appendVec {R : Type*} {n₁ n₂ : ℕ} (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) : V[n₁ + n₂, R] :=
  Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm
/-- First `n₁` coordinates of `v : Fin (n₁ + n₂) → R`. -/
def fstVec {R : Type*} {n₁ n₂ : ℕ} (v : V[n₁ + n₂, R]) : V[n₁, R] := fun i ↦ v (Fin.castAdd n₂ i)
/-- Last `n₂` coordinates of `v : Fin (n₁ + n₂) → R`. -/
def sndVec {R : Type*} {n₁ n₂ : ℕ} (v : V[n₁ + n₂, R]) : V[n₂, R] := fun i ↦ v (Fin.natAdd n₁ i)
/-- Vertical concatenation `[M₁; M₂]` of an `ℓ₁ × n` matrix and an `ℓ₂ × n` matrix. -/
def blockRows2 {R : Type*} {ℓ₁ ℓ₂ n : ℕ} (M₁ : M[ℓ₁, n, R]) (M₂ : M[ℓ₂, n, R]) :
    M[ℓ₁ + ℓ₂, n, R] := (fromRows M₁ M₂).submatrix finSumFinEquiv.symm id
/-- `2 × 2` block matrix on `Fin (ℓ₁ + ℓ₂) × Fin (n₁ + n₂)` via `finSumFinEquiv`. -/
def blockMat2x2 {R : Type*} {ℓ₁ ℓ₂ n₁ n₂ : ℕ} (M₁₁ : M[ℓ₁, n₁, R]) (M₁₂ : M[ℓ₁, n₂, R])
    (M₂₁ : M[ℓ₂, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) : M[ℓ₁ + ℓ₂, n₁ + n₂, R] :=
  (fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Continuous `ℝ`-linear map `v ↦ M *ᵥ v` for `[RCLike 𝕜]`. -/
noncomputable def mulVecCLM {𝕜 : Type*} [RCLike 𝕜] {a b : ℕ} (M : M[b, a, 𝕜]) :
    V[a, 𝕜] →L[ℝ] V[b, 𝕜] := (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap

section BlockOps
variable {R S : Type*} {ℓ ℓ₁ ℓ₂ m₁ m₂ n n₁ n₂ p : ℕ}
@[simp] lemma appendVec_castAdd (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) (i : Fin n₁) :
    appendVec v₁ v₂ (Fin.castAdd n₂ i) = v₁ i := by simp [appendVec]
@[simp] lemma appendVec_natAdd (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) (i : Fin n₂) :
    appendVec v₁ v₂ (Fin.natAdd n₁ i) = v₂ i := by simp [appendVec]
@[simp] lemma fstVec_zero [Zero R] : fstVec (0 : V[n₁ + n₂, R]) = 0 := by ext; simp [fstVec]
@[simp] lemma sndVec_zero [Zero R] : sndVec (0 : V[n₁ + n₂, R]) = 0 := by ext; simp [sndVec]
@[simp] lemma fstVec_appendVec (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) : fstVec (appendVec v₁ v₂) = v₁ :=
  by ext; simp [fstVec]
@[simp] lemma sndVec_appendVec (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) : sndVec (appendVec v₁ v₂) = v₂ :=
  by ext; simp [sndVec]
@[simp] lemma appendVec_fstVec_sndVec (v : V[n₁ + n₂, R]) : appendVec (fstVec v) (sndVec v) = v :=
  by ext j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective j <;> simp [fstVec, sndVec]
@[simp] lemma appendVec_zero_zero [Zero R] : appendVec (0 : V[n₁, R]) (0 : V[n₂, R]) = 0 := by
  ext j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective j <;> simp
@[simp] lemma appendVec_add [Add R] (u₁ v₁ : V[n₁, R]) (u₂ v₂ : V[n₂, R]) :
    appendVec (u₁ + v₁) (u₂ + v₂) = appendVec u₁ u₂ + appendVec v₁ v₂ := by
  ext j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective j <;> simp
lemma continuous_appendVec {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → V[n₁, R]} {g : X → V[n₂, R]} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ appendVec (f x) (g x)) := continuous_pi fun i ↦ by
  obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective i
  exacts [by simpa [Function.comp_def] using (continuous_apply s).comp hf,
    by simpa [Function.comp_def] using (continuous_apply s).comp hg]
lemma continuous_fstVec {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → V[n₁ + n₂, R]} (hf : Continuous f) : Continuous (fun x ↦ fstVec (f x)) :=
  continuous_pi fun i ↦ (continuous_apply (Fin.castAdd n₂ i)).comp hf
lemma continuous_sndVec {X : Type*} [TopologicalSpace X] [TopologicalSpace R]
    {f : X → V[n₁ + n₂, R]} (hf : Continuous f) : Continuous (fun x ↦ sndVec (f x)) :=
  continuous_pi fun i ↦ (continuous_apply (Fin.natAdd n₁ i)).comp hf
lemma ext_of_mulVec [Semiring R] {M N : M[ℓ, n, R]} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j; simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i
private lemma mulVec_cancel_left [Semiring R] {P : M[ℓ₁, ℓ₂, R]} {P' : M[ℓ₂, ℓ₁, R]}
    (hP'P : P' * P = 1) {u v : V[ℓ₂, R]} (h : P *ᵥ u = P *ᵥ v) : u = v := by
  simpa [mulVec_mulVec, hP'P] using congrArg (P' *ᵥ ·) h
lemma blockCols2_eq_zero_iff [Zero R] {M₁ : M[ℓ, n₁, R]} {M₂ : M[ℓ, n₂, R]} :
    blockCols2 M₁ M₂ = 0 ↔ M₁ = 0 ∧ M₂ = 0 :=
  ⟨fun h ↦ ⟨ext fun i j ↦ by simpa using congrFun (congrFun h i) (Fin.castAdd n₂ j),
    ext fun i j ↦ by simpa using congrFun (congrFun h i) (Fin.natAdd n₁ j)⟩,
   fun ⟨h₁, h₂⟩ ↦ by ext i j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective j <;> simp [h₁, h₂]⟩
@[simp] lemma blockCols2_zero [Zero R] : blockCols2 (0 : M[ℓ, n₁, R]) (0 : M[ℓ, n₂, R]) = 0 :=
  blockCols2_eq_zero_iff.mpr ⟨rfl, rfl⟩
@[simp] lemma blockCols2_mulVec_appendVec [NonUnitalNonAssocSemiring R] (M₁ : M[ℓ, n₁, R])
    (M₂ : M[ℓ, n₂, R]) (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) :
    blockCols2 M₁ M₂ *ᵥ appendVec v₁ v₂ = M₁ *ᵥ v₁ + M₂ *ᵥ v₂ := by
  ext i; simp [blockCols2_def, appendVec, mulVec, dotProduct, ← finSumFinEquiv.sum_comp]
lemma blockCols2_mulVec [NonUnitalNonAssocSemiring R] (M₁ : M[ℓ, n₁, R]) (M₂ : M[ℓ, n₂, R])
    (v : V[n₁ + n₂, R]) : blockCols2 M₁ M₂ *ᵥ v = M₁ *ᵥ fstVec v + M₂ *ᵥ sndVec v := by
  nth_rw 1 [← appendVec_fstVec_sndVec v]; exact blockCols2_mulVec_appendVec _ _ _ _
lemma blockCols3_mulVec [NonUnitalNonAssocSemiring R] (E A : M[ℓ, n, R]) (B : M[ℓ, p, R])
    (u : V[n + n + p, R]) : blockCols3 E A B *ᵥ u =
    E *ᵥ fstVec (fstVec u) + A *ᵥ sndVec (fstVec u) + B *ᵥ sndVec u := by
  rw [blockCols3_def, blockCols2_mulVec, blockCols2_mulVec]
@[simp] lemma blockRows2_mulVec [NonUnitalNonAssocSemiring R] (M₁ : M[ℓ₁, n, R])
    (M₂ : M[ℓ₂, n, R]) (v : V[n, R]) :
    blockRows2 M₁ M₂ *ᵥ v = appendVec (M₁ *ᵥ v) (M₂ *ᵥ v) := by
  ext i; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [blockRows2, mulVec, dotProduct]
@[simp] lemma blockRows2_mul [NonUnitalNonAssocSemiring R] (M₁ : M[ℓ₁, n, R])
    (M₂ : M[ℓ₂, n, R]) (N : M[n, p, R]) :
    blockRows2 M₁ M₂ * N = blockRows2 (M₁ * N) (M₂ * N) := by
  ext i j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [blockRows2, Matrix.mul_apply]
@[simp] lemma blockCols2_mul_blockRows2 [NonUnitalNonAssocSemiring R] (M₁ : M[ℓ, n₁, R])
    (M₂ : M[ℓ, n₂, R]) (N₁ : M[n₁, p, R]) (N₂ : M[n₂, p, R]) :
    blockCols2 M₁ M₂ * blockRows2 N₁ N₂ = M₁ * N₁ + M₂ * N₂ := by
  ext i j; simp [blockCols2_def, blockRows2, Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
@[simp] lemma blockRows2_map (f : R → S) (M₁ : M[ℓ₁, n, R]) (M₂ : M[ℓ₂, n, R]) :
    (blockRows2 M₁ M₂).map f = blockRows2 (M₁.map f) (M₂.map f) := by
  rw [blockRows2, blockRows2, ← submatrix_map, fromRows_map]
@[simp] lemma blockRows2_zero [Zero R] : blockRows2 (0 : M[ℓ₁, n, R]) (0 : M[ℓ₂, n, R]) = 0 := by
  ext i j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective i <;> simp [blockRows2]
lemma blockRows2_proj_id [Semiring R] (X : M[n₁ + n₂, p, R]) : blockRows2
    (blockCols2 (1 : M[n₁, n₁, R]) 0 * X) (blockCols2 0 (1 : M[n₂, n₂, R]) * X) = X := by
  ext i j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective i <;>
    simp [blockRows2, blockCols2_def, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Matrix.one_apply]
lemma blockCols2_blockRows2_eq (X₁ : M[ℓ₁, n₁, R]) (X₂ : M[ℓ₂, n₁, R]) (Y₁ : M[ℓ₁, n₂, R])
    (Y₂ : M[ℓ₂, n₂, R]) : blockCols2 (blockRows2 X₁ X₂) (blockRows2 Y₁ Y₂) =
      blockRows2 (blockCols2 X₁ Y₁) (blockCols2 X₂ Y₂) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockRows2, blockCols2_def]
lemma blockMat2x2_eq_blockRows2 (M₁₁ : M[ℓ₁, n₁, R]) (M₁₂ : M[ℓ₁, n₂, R]) (M₂₁ : M[ℓ₂, n₁, R])
    (M₂₂ : M[ℓ₂, n₂, R]) : blockMat2x2 M₁₁ M₁₂ M₂₁ M₂₂ =
      blockRows2 (blockCols2 M₁₁ M₁₂) (blockCols2 M₂₁ M₂₂) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp [blockMat2x2, blockRows2, blockCols2_def]
@[simp] lemma blockMat2x2_add [Add R] (A₁₁ B₁₁ : M[ℓ₁, n₁, R]) (A₁₂ B₁₂ : M[ℓ₁, n₂, R])
    (A₂₁ B₂₁ : M[ℓ₂, n₁, R]) (A₂₂ B₂₂ : M[ℓ₂, n₂, R]) : blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ +
    blockMat2x2 B₁₁ B₁₂ B₂₁ B₂₂ = blockMat2x2 (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockMat2x2]
@[simp] lemma blockMat2x2_sub [Sub R] (A₁₁ B₁₁ : M[ℓ₁, n₁, R]) (A₁₂ B₁₂ : M[ℓ₁, n₂, R])
    (A₂₁ B₂₁ : M[ℓ₂, n₁, R]) (A₂₂ B₂₂ : M[ℓ₂, n₂, R]) : blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ -
    blockMat2x2 B₁₁ B₁₂ B₂₁ B₂₂ = blockMat2x2 (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockMat2x2]
@[simp] lemma blockMat2x2_smul [SMul S R] (c : S) (M₁₁ : M[ℓ₁, n₁, R]) (M₁₂ : M[ℓ₁, n₂, R])
    (M₂₁ : M[ℓ₂, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) : c • blockMat2x2 M₁₁ M₁₂ M₂₁ M₂₂ =
      blockMat2x2 (c • M₁₁) (c • M₁₂) (c • M₂₁) (c • M₂₂) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockMat2x2]
@[simp] lemma blockMat2x2_mulVec_appendVec [NonUnitalNonAssocSemiring R] (M₁₁ : M[ℓ₁, n₁, R])
    (M₁₂ : M[ℓ₁, n₂, R]) (M₂₁ : M[ℓ₂, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) (v₁ : V[n₁, R]) (v₂ : V[n₂, R]) :
    blockMat2x2 M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ appendVec v₁ v₂ =
      appendVec (M₁₁ *ᵥ v₁ + M₁₂ *ᵥ v₂) (M₂₁ *ᵥ v₁ + M₂₂ *ᵥ v₂) := by
  simp [blockMat2x2_eq_blockRows2]
lemma blockMat2x2_mulVec [NonUnitalNonAssocSemiring R] (M₁₁ : M[ℓ₁, n₁, R]) (M₁₂ : M[ℓ₁, n₂, R])
    (M₂₁ : M[ℓ₂, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) (v : V[n₁ + n₂, R]) :
    blockMat2x2 M₁₁ M₁₂ M₂₁ M₂₂ *ᵥ v =
      appendVec (M₁₁ *ᵥ fstVec v + M₁₂ *ᵥ sndVec v) (M₂₁ *ᵥ fstVec v + M₂₂ *ᵥ sndVec v) := by
  nth_rw 1 [← appendVec_fstVec_sndVec v]; exact blockMat2x2_mulVec_appendVec _ _ _ _ _ _
@[simp] lemma blockMat2x2_mul [NonUnitalNonAssocSemiring R] (A₁₁ : M[ℓ₁, m₁, R])
    (A₁₂ : M[ℓ₁, m₂, R]) (A₂₁ : M[ℓ₂, m₁, R]) (A₂₂ : M[ℓ₂, m₂, R]) (B₁₁ : M[m₁, n₁, R])
    (B₁₂ : M[m₁, n₂, R]) (B₂₁ : M[m₂, n₁, R]) (B₂₂ : M[m₂, n₂, R]) : blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ *
    blockMat2x2 B₁₁ B₁₂ B₂₁ B₂₂ = blockMat2x2 (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
    (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  simp only [blockMat2x2, submatrix_mul_equiv, fromBlocks_multiply]
@[simp] lemma blockCols2_mul_blockMat2x2 [NonUnitalNonAssocSemiring R] (A₁ : M[ℓ, m₁, R])
    (A₂ : M[ℓ, m₂, R]) (B₁₁ : M[m₁, n₁, R]) (B₁₂ : M[m₁, n₂, R]) (B₂₁ : M[m₂, n₁, R])
    (B₂₂ : M[m₂, n₂, R]) : blockCols2 A₁ A₂ * blockMat2x2 B₁₁ B₁₂ B₂₁ B₂₂ =
      blockCols2 (A₁ * B₁₁ + A₂ * B₂₁) (A₁ * B₁₂ + A₂ * B₂₂) := by
  ext i j; obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [blockCols2_def, blockMat2x2, Matrix.mul_apply, ← finSumFinEquiv.sum_comp]
@[simp] lemma blockMat2x2_mul_blockRows2 [NonUnitalNonAssocSemiring R] (A₁₁ : M[ℓ₁, m₁, R])
    (A₁₂ : M[ℓ₁, m₂, R]) (A₂₁ : M[ℓ₂, m₁, R]) (A₂₂ : M[ℓ₂, m₂, R]) (B₁ : M[m₁, n, R])
    (B₂ : M[m₂, n, R]) : blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ * blockRows2 B₁ B₂ =
      blockRows2 (A₁₁ * B₁ + A₁₂ * B₂) (A₂₁ * B₁ + A₂₂ * B₂) := by simp [blockMat2x2_eq_blockRows2]
@[simp] lemma blockMat2x2_one [Zero R] [One R] :
    blockMat2x2 (1 : M[n₁, n₁, R]) 0 0 (1 : M[n₂, n₂, R]) = 1 := by
  rw [blockMat2x2, fromBlocks_one, submatrix_one_equiv]
@[simp] lemma blockMat2x2_map (f : R → S) (M₁₁ : M[ℓ₁, n₁, R]) (M₁₂ : M[ℓ₁, n₂, R])
    (M₂₁ : M[ℓ₂, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) : (blockMat2x2 M₁₁ M₁₂ M₂₁ M₂₂).map f =
      blockMat2x2 (M₁₁.map f) (M₁₂.map f) (M₂₁.map f) (M₂₂.map f) := by
  rw [blockMat2x2, blockMat2x2, ← submatrix_map, fromBlocks_map]
@[simp] lemma rank_blockMat2x2_diag [Field R] (M₁₁ : M[ℓ₁, n₁, R]) (M₂₂ : M[ℓ₂, n₂, R]) :
    (blockMat2x2 M₁₁ 0 0 M₂₂).rank = M₁₁.rank + M₂₂.rank := by
  rw [blockMat2x2, rank_submatrix, rank_fromBlocks_zero]
lemma split_blockMat2x2 [Semiring R] (M : M[ℓ₁ + ℓ₂, n₁ + n₂, R]) :
    M = blockMat2x2 (blockCols2 1 0 * M * blockRows2 1 0) (blockCols2 1 0 * M * blockRows2 0 1)
      (blockCols2 0 1 * M * blockRows2 1 0) (blockCols2 0 1 * M * blockRows2 0 1) := by
  ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockMat2x2, blockCols2_def,
      blockRows2, Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Matrix.one_apply]
lemma range_blockCols2 [CommRing R] (M₁ : M[ℓ, n₁, R]) (M₂ : M[ℓ, n₂, R]) :
    LinearMap.range (blockCols2 M₁ M₂).mulVecLin =
      LinearMap.range M₁.mulVecLin ⊔ LinearMap.range M₂.mulVecLin := by
  ext y; simp only [LinearMap.mem_range, Submodule.mem_sup, mulVecLin_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨M₁ *ᵥ fstVec v, ⟨fstVec v, rfl⟩, M₂ *ᵥ sndVec v, ⟨sndVec v, rfl⟩,
    by rw [← hv, ← blockCols2_mulVec_appendVec, appendVec_fstVec_sndVec]⟩,
    fun ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, h⟩ ↦ ⟨_, h ▸ blockCols2_mulVec_appendVec M₁ M₂ v₁ v₂⟩⟩
lemma rank_blockCols2_le_left [Field R] (M₁ : M[ℓ, n₁, R]) (M₂ : M[ℓ, n₂, R]) :
    M₁.rank ≤ (blockCols2 M₁ M₂).rank := by
  change Module.finrank R ↥(LinearMap.range M₁.mulVecLin) ≤
    Module.finrank R ↥(LinearMap.range (blockCols2 M₁ M₂).mulVecLin)
  rw [range_blockCols2]; exact Submodule.finrank_mono le_sup_left
end BlockOps

/-! ### 2. Trajectory Gluing and Complex Pencil Integrating Factor -/
lemma mem_of_isClosed_of_continuousAt_of_ae_mem {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsClosed S) {g : ℝ → E} {t₀ : ℝ} (hcont : ContinuousAt g t₀)
    (hae : ∀ᵐ t ∂volume, g t ∈ S) : g t₀ ∈ S := by_contra fun hnot ↦
  have ⟨_, hδ, h⟩ :=
    Metric.eventually_nhds_iff.mp <| hcont.eventually (hS.isOpen_compl.mem_nhds hnot)
  (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)).not_ge
    ((measure_mono fun _ ht ↦ h ht).trans_eq (ae_iff.mp hae))
lemma eq_zero_of_continuousAt_of_ae_eq_zero {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {t₀ : ℝ} (hcont : ContinuousAt g t₀) (hae : ∀ᵐ t ∂volume, g t = 0) : g t₀ = 0 :=
  mem_of_isClosed_of_continuousAt_of_ae_mem isClosed_singleton hcont hae
lemma eq_of_continuousAt_of_lt {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀) (h : ∀ t < t₀, f t = g t) : f t₀ = g t₀ :=
  tendsto_nhds_unique (hf.mono_left (nhdsWithin_le_nhds (s := Set.Iio t₀)))
    ((hg.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ ht ↦ (h _ ht).symm))
lemma eq_of_continuousAt_of_gt {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀) (h : ∀ t > t₀, f t = g t) : f t₀ = g t₀ :=
  tendsto_nhds_unique (hf.mono_left (nhdsWithin_le_nhds (s := Set.Ioi t₀)))
    ((hg.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ ht ↦ (h _ ht).symm))
private lemma map_mulVec_rclike {𝕜 : Type*} [RCLike 𝕜] {ℓ p : ℕ} (M : M[ℓ, p, 𝕜]) (v : V[p, 𝕜]) :
    (fun i ↦ rclikeToComplex 𝕜 ((M *ᵥ v) i)) =
      M.map (rclikeToComplex 𝕜) *ᵥ (fun j ↦ rclikeToComplex 𝕜 (v j)) := by
  ext; simp [mulVec, dotProduct]

section Trajectories
variable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
lemma continuous_mulVec_of_mem_daeBehavior {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {xu : (ℝ → V[n, 𝕜]) × (ℝ → V[m, 𝕜])} (hxu : xu ∈ daeBehavior E A B) :
    Continuous (fun t ↦ E *ᵥ xu.1 t) := continuousOn_univ.mp
  (((mem_daeBehavior_iff (x := xu.1) (u := xu.2)).mp hxu).2.2.1.continuousOn isOpen_univ)
lemma mem_daeBehavior_of_continuous_hasDerivAt {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {x : ℝ → V[n, 𝕜]} {u : ℝ → V[m, 𝕜]} (hx : Continuous x) (hu : Continuous u)
    (hd : ∀ t : ℝ, HasDerivAt (fun s ↦ E *ᵥ x s) (A *ᵥ x t + B *ᵥ u t) t) :
    (x, u) ∈ daeBehavior E A B :=
  (mem_daeBehavior_iff (x := x) (u := u)).mpr ⟨hx.locallyIntegrable, hu.locallyIntegrable,
    locallyAbsolutelyContinuousOn_iff.mpr fun a b _ _ ↦
      ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        ((mulVecCLM E).continuous.comp hx).continuousOn Set.countable_empty (fun t _ ↦ hd t)
        ((((mulVecCLM A).continuous.comp hx).add ((mulVecCLM B).continuous.comp hu)
          ).intervalIntegrable a b), Eventually.of_forall hd⟩
lemma daeBehavior_map_linear {ℓ' n' m' : ℕ} {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {E' A' : M[ℓ', n', 𝕜]} {B' : M[ℓ', m', 𝕜]} (P : M[ℓ', ℓ, 𝕜]) (Rx : M[n', n, 𝕜])
    (Ru : M[m', m, 𝕜]) (Fx : M[m', n, 𝕜]) {x : ℝ → V[n, 𝕜]} {u : ℝ → V[m, 𝕜]}
    (hxu : (x, u) ∈ daeBehavior E A B) (hE : ∀ s : ℝ, E' *ᵥ (Rx *ᵥ x s) = P *ᵥ (E *ᵥ x s))
    (hd_eq : ∀ᵐ t ∂volume, P *ᵥ (A *ᵥ x t + B *ᵥ u t) =
      A' *ᵥ (Rx *ᵥ x t) + B' *ᵥ (Ru *ᵥ u t + Fx *ᵥ x t)) :
    (fun t ↦ Rx *ᵥ x t, fun t ↦ Ru *ᵥ u t + Fx *ᵥ x t) ∈ daeBehavior E' A' B' := by
  obtain ⟨hx, hu, hac, hd⟩ := (mem_daeBehavior_iff (x := x) (u := u)).mp hxu
  have hli {a b : ℕ} (M : M[b, a, 𝕜]) {g : ℝ → V[a, 𝕜]} (hg : LocallyIntegrable g volume) :=
    locallyIntegrable_iff.mpr fun _ hK ↦
      (mulVecCLM M).integrable_comp (hg.integrableOn_isCompact hK)
  rw [mem_daeBehavior_iff]; refine ⟨hli Rx hx, (hli Ru hu).add (hli Fx hx),
    locallyAbsolutelyContinuousOn_iff.mpr fun a b _ _ ↦ ((mulVecCLM P).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval (hac.absolutelyContinuousOnInterval a b)).congr
        fun s _ ↦ (hE s).symm, hd.mp <| hd_eq.mono fun t hdt ht ↦ ?_⟩
  rw [show (fun s ↦ E' *ᵥ (Rx *ᵥ x s)) = mulVecCLM P ∘ (fun s ↦ E *ᵥ x s) from funext hE]
  exact (((mulVecCLM P).hasFDerivAt (x := E *ᵥ x t)).comp_hasDerivAt t ht).congr_deriv hdt
/-- Gluing two trajectories in `daeBehavior E A B` at `t₀ ∈ ℝ` when `E x` matches at `t₀`. -/
theorem daeBehavior_piecewise_Iio {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {xu₁ xu₂ : (ℝ → V[n, 𝕜]) × (ℝ → V[m, 𝕜])} (t₀ : ℝ) (h₁ : xu₁ ∈ daeBehavior E A B)
    (h₂ : xu₂ ∈ daeBehavior E A B) (hmatch : E *ᵥ xu₁.1 t₀ = E *ᵥ xu₂.1 t₀) :
    (fun t ↦ if t < t₀ then xu₁.1 t else xu₂.1 t,
     fun t ↦ if t < t₀ then xu₁.2 t else xu₂.2 t) ∈ daeBehavior E A B := by
  obtain ⟨hx₁, hu₁, hac₁, hd₁⟩ := (mem_daeBehavior_iff (x := xu₁.1) (u := xu₁.2)).mp h₁
  obtain ⟨hx₂, hu₂, hac₂, hd₂⟩ := (mem_daeBehavior_iff (x := xu₂.1) (u := xu₂.2)).mp h₂
  have hli {F : Type u_1} [NormedAddCommGroup F] {f₁ f₂ : ℝ → F}
      (hf₁ : LocallyIntegrable f₁ volume) (hf₂ : LocallyIntegrable f₂ volume) :
      LocallyIntegrable (fun t ↦ if t < t₀ then f₁ t else f₂ t) volume :=
    (show (fun t ↦ if t < t₀ then f₁ t else f₂ t) = (Set.Iio t₀).indicator f₁ +
      (Set.Ici t₀).indicator f₂ by ext t; split_ifs with ht <;> simp [ht, not_le.mpr, not_lt.mp]) ▸
      (hf₁.indicator measurableSet_Iio).add (hf₂.indicator measurableSet_Ici)
  have hsub (a b : ℝ) (hab : a ≤ b) (hc : b ≤ t₀ ∨ t₀ ≤ a) : AbsolutelyContinuousOnInterval
      (fun t ↦ E *ᵥ if t < t₀ then xu₁.1 t else xu₂.1 t) a b := by
    rcases hc with hb | ha
    · exact (hac₁.absolutelyContinuousOnInterval a b).congr fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; rcases lt_or_eq_of_le (ht.2.trans hb) with h | rfl
        exacts [by simp [h], by simp [hmatch]]
    · exact (hac₂.absolutelyContinuousOnInterval a b).congr fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; simp [not_lt.mpr (ha.trans ht.1)]
  rw [mem_daeBehavior_iff]; refine ⟨hli hx₁ hx₂, hli hu₁ hu₂,
    locallyAbsolutelyContinuousOn_iff.mpr fun a b h _ ↦ if hb : b ≤ t₀ then hsub a b h (.inl hb)
      else if ha : t₀ ≤ a then hsub a b h (.inr ha)
      else (hsub a t₀ (le_of_not_ge ha) (.inl le_rfl)).trans
        (hsub t₀ b (le_of_not_ge hb) (.inr le_rfl)), ?_⟩
  filter_upwards [Measure.ae_ne volume t₀, hd₁, hd₂] with t ht hdt₁ hdt₂
  rcases lt_or_gt_of_ne ht with h | h
  · simpa [h] using hdt₁.congr_of_eventuallyEq
      (mem_of_superset (Iio_mem_nhds h) fun s (hs : s < t₀) ↦ by simp [hs])
  · simpa [not_lt.mpr h.le] using hdt₂.congr_of_eventuallyEq
      (mem_of_superset (Ioi_mem_nhds h) fun s (hs : t₀ < s) ↦ by simp [not_lt.mpr hs.le])
/-- Three-piece concatenation in `daeBehavior E A B` across `(-∞, 0)`, `[0, T]`, and `[T, ∞)`. -/
theorem daeBehavior_piecewise_Ioo {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {xu₁ xu_mid xu₂ : (ℝ → V[n, 𝕜]) × (ℝ → V[m, 𝕜])} {T : ℝ} (hT : 0 < T)
    (h₁ : xu₁ ∈ daeBehavior E A B) (hmid : xu_mid ∈ daeBehavior E A B)
    (h₂ : xu₂ ∈ daeBehavior E A B) (hm0 : E *ᵥ xu₁.1 0 = E *ᵥ xu_mid.1 0)
    (hmT : E *ᵥ xu_mid.1 T = E *ᵥ xu₂.1 T) :
    ∃ xu ∈ daeBehavior E A B, (∀ t : ℝ, t < 0 → xu.1 t = xu₁.1 t ∧ xu.2 t = xu₁.2 t) ∧
      (∀ t : ℝ, T < t → xu.1 t = xu₂.1 t ∧ xu.2 t = xu₂.2 t) :=
  ⟨(fun t ↦ if t < T then (if t < (0 : ℝ) then xu₁.1 t else xu_mid.1 t) else xu₂.1 t,
    fun t ↦ if t < T then (if t < (0 : ℝ) then xu₁.2 t else xu_mid.2 t) else xu₂.2 t),
    daeBehavior_piecewise_Iio T (daeBehavior_piecewise_Iio 0 h₁ hmid hm0) h₂
      (by simpa [not_lt.mpr hT.le] using hmT),
    fun t ht ↦ by simp [ht, ht.trans hT], fun t ht ↦ by simp [not_lt.mpr ht.le]⟩
private lemma daePencilComplex_transpose_mulVec_zero {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]} {z : ℂ}
    {w : V[ℓ, ℂ]} (hw : (daePencilComplex E A B z)ᵀ *ᵥ w = 0) :
    (∀ y : V[n, ℂ], w ⬝ᵥ (A.map (rclikeToComplex 𝕜) *ᵥ y) =
      z * (w ⬝ᵥ (E.map (rclikeToComplex 𝕜) *ᵥ y))) ∧
    (∀ v : V[m, ℂ], w ⬝ᵥ (B.map (rclikeToComplex 𝕜) *ᵥ v) = 0) :=
  have hall (u) : w ⬝ᵥ (daePencilComplex E A B z *ᵥ u) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hw, zero_dotProduct]
  ⟨fun y ↦ by
    have h := hall (appendVec y 0)
    rw [daePencilComplex_def, blockCols2_mulVec_appendVec, mulVec_zero, add_zero, sub_mulVec,
      smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h; exact h.symm,
   fun v ↦ by simpa [daePencilComplex_def] using hall (appendVec 0 v)⟩
/-- Exponential integrating-factor identity for `(daePencilComplex E A B z)ᵀ *ᵥ w = 0`. -/
theorem daePencilComplex_dotProduct_mulVec_eq_exp_mul {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]} {z : ℂ}
    {w : V[ℓ, ℂ]} (hw : (daePencilComplex E A B z)ᵀ *ᵥ w = 0)
    {xu : (ℝ → V[n, 𝕜]) × (ℝ → V[m, 𝕜])} (hxu : xu ∈ daeBehavior E A B) (t : ℝ) :
    w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 ((E *ᵥ xu.1 t) i)) =
      Complex.exp (z * t) * w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 ((E *ᵥ xu.1 0) i)) := by
  obtain ⟨_, _, hac, hd⟩ := (mem_daeBehavior_iff (x := xu.1) (u := xu.2)).mp hxu
  obtain ⟨hwA, hwB⟩ := daePencilComplex_transpose_mulVec_zero hw
  let _ : Module ℝ ℂ := NormedSpace.complexToReal.toModule
  let Lc : V[ℓ, 𝕜] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 (y i))
      map_add' := fun _ _ ↦ by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        change w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 (r • y i)) = (r : ℂ) * _
        simp [dotProduct, Algebra.smul_def, Finset.mul_sum, mul_left_comm] }
  let ψ : ℝ → ℂ := fun s ↦ Lc (E *ᵥ xu.1 s)
  have hae : ∀ᵐ s ∂volume, HasDerivAt (fun r : ℝ ↦ Complex.exp (-z * r) * ψ r) 0 s :=
    hd.mono fun s hs ↦ by
      have hdψ : HasDerivAt ψ (z * ψ s) s :=
        ((Lc.hasFDerivAt (x := E *ᵥ xu.1 s)).comp_hasDerivAt s hs).congr_deriv <| by
          rw [map_add]; change w ⬝ᵥ _ + w ⬝ᵥ _ = z * ψ s
          rw [map_mulVec_rclike A, map_mulVec_rclike B, hwA, hwB, add_zero,
            ← map_mulVec_rclike E]; rfl
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_mul (-z)
      exact (((Complex.hasDerivAt_exp (-z * s)).comp s (by simpa using h1)).mul hdψ).congr_deriv
        (by change (Complex.exp (-z * s) * (-z) * ψ s) +
          (Complex.exp (-z * s) * (z * ψ s)) = 0; ring)
  obtain ⟨_, hC⟩ := (((Complex.contDiff_exp.comp (contDiff_const.mul
    Complex.ofRealCLM.contDiff)).contDiffOn.absolutelyContinuousOnInterval.prodMk
      (Lc.lipschitzWith.comp_absolutelyContinuousOnInterval
        (hac.absolutelyContinuousOnInterval 0 t))).comp_of_contDiffAt fun _ _ ↦
          (ContDiff.mul contDiff_fst contDiff_snd).contDiffAt).const_of_ae_hasDerivAt_zero
            (hae.mono fun _ hs _ ↦ hs)
  have heq := (hC t Set.right_mem_uIcc).trans (hC 0 Set.left_mem_uIcc).symm
  change ψ t = Complex.exp (z * t) * ψ 0
  simpa [← mul_assoc, ← Complex.exp_add] using congrArg (Complex.exp (z * t) * ·) heq
/-- Left nullvector witness when `(daePencilComplex E A B z).rank < (blockCols3 E A B).rank`. -/
theorem exists_left_nullvector_of_daePencilComplex_rank_lt {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {z : ℂ} (hlt : (daePencilComplex E A B z).rank < (blockCols3 E A B).rank) :
    ∃ (w : V[ℓ, ℂ]) (j : Fin n), (daePencilComplex E A B z)ᵀ *ᵥ w = 0 ∧
      w ⬝ᵥ (fun i ↦ rclikeToComplex 𝕜 ((E *ᵥ Pi.single j 1) i)) ≠ 0 := by
  let N := (blockCols3 E A B).map (rclikeToComplex 𝕜).toRingHom
  have hker {p : ℕ} (M : M[ℓ, p, ℂ]) : Module.finrank ℂ (LinearMap.ker Mᵀ.mulVecLin) = ℓ - M.rank :=
    by have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
       change Mᵀ.rank + _ = _ at h; rw [rank_transpose, Module.finrank_fin_fun] at h; omega
  have hNle : N.rank ≤ ℓ := by simpa [Fintype.card_fin] using rank_le_card_height N
  have hNrk : N.rank = (blockCols3 E A B).rank := rank_map _ _
  obtain ⟨w, hwM, hwN⟩ := Set.not_subset.mp fun (hle : LinearMap.ker
      (daePencilComplex E A B z)ᵀ.mulVecLin ≤ LinearMap.ker Nᵀ.mulVecLin) ↦ by
    have := Submodule.finrank_mono hle; rw [hker, hker, hNrk] at this; omega
  have hwM0 : (daePencilComplex E A B z)ᵀ *ᵥ w = 0 := LinearMap.mem_ker.mp hwM
  obtain ⟨hwA, hwB⟩ := daePencilComplex_transpose_mulVec_zero hwM0
  by_contra! hE0; apply fun h ↦ hwN (LinearMap.mem_ker.mpr h); ext col
  have hEy (y : V[n, ℂ]) : w ⬝ᵥ (E.map (rclikeToComplex 𝕜) *ᵥ y) = 0 := by
    rw [show y = ∑ j : Fin n, y j • Pi.single j 1 by ext k; simp [Pi.single_apply], mulVec_sum,
      dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : w ⬝ᵥ (E.map (rclikeToComplex 𝕜) *ᵥ Pi.single j 1) = 0 := by
      have h0 := hE0 w j hwM0
      rw [map_mulVec_rclike, show (fun k ↦ rclikeToComplex 𝕜 ((Pi.single j (1 : 𝕜) :
        V[n, 𝕜]) k)) = Pi.single j 1 by ext k; simp [Pi.single_apply]] at h0; simpa using h0
    rw [mulVec_smul, dotProduct_smul, hj, smul_zero]
  have hNmul : w ⬝ᵥ (N *ᵥ Pi.single col 1) = 0 := by
    rw [show N = blockCols3 (E.map (rclikeToComplex 𝕜)) (A.map (rclikeToComplex 𝕜))
      (B.map (rclikeToComplex 𝕜)) by simp [N, blockCols3_def], blockCols3_mulVec, dotProduct_add,
      dotProduct_add, hEy, hwA, hEy, hwB]; ring
  rw [dotProduct_mulVec] at hNmul
  simpa [vecMul, dotProduct, Pi.single_apply, mulVec_transpose] using hNmul
lemma daePencilComplex_rank_le_blockCols3 (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜]) (z : ℂ) :
    (daePencilComplex E A B z).rank ≤ (blockCols3 E A B).rank := by
  rw [← rank_map (blockCols3 E A B) (rclikeToComplex 𝕜).toRingHom]
  refine Submodule.finrank_mono ?_; rintro _ ⟨u, rfl⟩
  refine ⟨appendVec (appendVec (z • fstVec u) (-fstVec u)) (sndVec u), ?_⟩
  change ((blockCols3 E A B).map (rclikeToComplex 𝕜).toRingHom) *ᵥ _ = daePencilComplex E A B z *ᵥ u
  rw [daePencilComplex_def, blockCols2_mulVec, blockCols3_def, sub_mulVec, smul_mulVec]
  simp [sub_eq_add_neg, mulVec_smul, mulVec_neg]

/-! ### 3. DAE Equivalence, Feedback Invariance, Kernel Bases, and Rank Normal Form -/
private lemma equiv_inv_identities {R : Type*} [Ring R] {ℓ ℓ' n n' m : ℕ} (E A : M[ℓ, n, R])
    (B : M[ℓ, m, R]) {P : M[ℓ', ℓ, R]} {P' : M[ℓ, ℓ', R]} (hP'P : P' * P = 1) {Q : M[n, n', R]}
    {Q' : M[n', n, R]} (hQQ' : Q * Q' = 1) (F : M[m, n', R]) : P' * (P * E * Q) * Q' = E ∧
      P' * (P * A * Q + P * B * F) * Q' + P' * (P * B) * (-F * Q') = A ∧ P' * (P * B) = B :=
  ⟨by simp [← Matrix.mul_assoc, hP'P, Matrix.mul_assoc E, hQQ'],
   by simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hP'P, Matrix.one_mul,
        Matrix.mul_neg, Matrix.neg_mul]
      rw [add_neg_cancel_right, Matrix.mul_assoc, hQQ', Matrix.mul_one],
   by rw [← Matrix.mul_assoc, hP'P, Matrix.one_mul]⟩
/-- Simultaneous left/right matrix equivalence and state-feedback invariance of `daeBehavior`. -/
theorem daeBehavior_equiv_iff {ℓ' n' : ℕ} {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]} {P : M[ℓ', ℓ, 𝕜]}
    {P' : M[ℓ, ℓ', 𝕜]} (hP'P : P' * P = 1) {Q : M[n, n', 𝕜]} {Q' : M[n', n, 𝕜]} (hQQ' : Q * Q' = 1)
    (hQ'Q : Q' * Q = 1) (F : M[m, n', 𝕜]) (y : ℝ → V[n', 𝕜]) (v : ℝ → V[m, 𝕜]) :
    (y, v) ∈ daeBehavior (P * E * Q) (P * A * Q + P * B * F) (P * B) ↔
      (fun t ↦ Q *ᵥ y t, fun t ↦ v t + F *ᵥ y t) ∈ daeBehavior E A B := by
  have hmap {a b c d : ℕ} {E₀ A₀ : M[a, c, 𝕜]} {B₀ : M[a, m, 𝕜]} (L : M[b, a, 𝕜]) {R : M[c, d, 𝕜]}
      {R' : M[d, c, 𝕜]} (hRR' : R * R' = 1) (G : M[m, d, 𝕜]) {x : ℝ → V[c, 𝕜]} {u : ℝ → V[m, 𝕜]}
      (hxu : (x, u) ∈ daeBehavior E₀ A₀ B₀) : (fun t ↦ R' *ᵥ x t, fun t ↦ u t - G *ᵥ (R' *ᵥ x t))
      ∈ daeBehavior (L * E₀ * R) (L * A₀ * R + L * B₀ * G) (L * B₀) := by
    simpa only [one_mulVec, neg_mulVec, ← mulVec_mulVec, sub_eq_add_neg] using
      daeBehavior_map_linear (E' := L * E₀ * R) (A' := L * A₀ * R + L * B₀ * G) (B' := L * B₀)
        L R' 1 (-(G * R')) hxu
        (fun s ↦ by rw [mulVec_mulVec (x s) (L * E₀ * R) R', Matrix.mul_assoc (L * E₀) R R', hRR',
          Matrix.mul_one, ← mulVec_mulVec (x s) L E₀])
        (Eventually.of_forall fun t ↦ by
          rw [one_mulVec, neg_mulVec, ← mulVec_mulVec (x t) G R', add_mulVec, mulVec_add,
            mulVec_add (L * B₀), mulVec_neg, ← mulVec_mulVec _ (L * B₀) G,
            mulVec_mulVec (x t) (L * A₀ * R) R', Matrix.mul_assoc (L * A₀) R R', hRR',
            Matrix.mul_one, ← mulVec_mulVec (x t) L A₀, ← mulVec_mulVec (u t) L B₀]; abel)
  obtain ⟨hE, hA, hB⟩ := equiv_inv_identities E A B hP'P hQQ' F
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hmap P' hQ'Q (-F * Q') h; rw [hE, hA, hB] at h1
    simpa only [mulVec_mulVec, Matrix.mul_assoc, hQ'Q, Matrix.mul_one, neg_mulVec, sub_neg_eq_add]
      using h1
  · simpa only [mulVec_mulVec, hQ'Q, one_mulVec, add_sub_cancel_right] using hmap P hQQ' F h
/-- Left multiplication by an invertible matrix `P` preserves `daeBehavior`. -/
theorem daeBehavior_mul_left_isUnit {P : M[ℓ, ℓ, 𝕜]} (hP : IsUnit P) (E A : M[ℓ, n, 𝕜])
    (B : M[ℓ, m, 𝕜]) : daeBehavior (P * E) (P * A) (P * B) = daeBehavior E A B := by
  ext ⟨x, u⟩; simpa using daeBehavior_equiv_iff (E := E) (A := A) (B := B)
    (nonsing_inv_mul P ((isUnit_iff_isUnit_det P).mp hP)) (Q := 1) (Q' := 1) (Matrix.mul_one 1)
    (Matrix.mul_one 1) 0 x u
/-- Right state transformation by an invertible matrix `Q` transforms `daeBehavior` via `Q *ᵥ ·`. -/
theorem daeBehavior_mulVec_right_equiv {Q : M[n, n, 𝕜]} (hQ : IsUnit Q) (E A : M[ℓ, n, 𝕜])
    (B : M[ℓ, m, 𝕜]) (x : ℝ → V[n, 𝕜]) (u : ℝ → V[m, 𝕜]) :
    (x, u) ∈ daeBehavior (E * Q) (A * Q) B ↔ (fun t ↦ Q *ᵥ x t, u) ∈ daeBehavior E A B := by
  have hdet := (isUnit_iff_isUnit_det Q).mp hQ
  simpa using daeBehavior_equiv_iff (E := E) (A := A) (B := B) (P := 1) (P' := 1) (Matrix.mul_one 1)
    (mul_nonsing_inv Q hdet) (nonsing_inv_mul Q hdet) 0 x u
/-- State-to-input feedback `A ↦ A + B * F` shifts inputs in `daeBehavior` by `F *ᵥ x(t)`. -/
theorem daeBehavior_feedback (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜]) (F : M[m, n, 𝕜])
    (x : ℝ → V[n, 𝕜]) (u : ℝ → V[m, 𝕜]) :
    (x, u) ∈ daeBehavior E (A + B * F) B ↔ (x, fun t ↦ u t + F *ᵥ x t) ∈ daeBehavior E A B := by
  simpa using daeBehavior_equiv_iff (E := E) (A := A) (B := B) (P := 1) (P' := 1) (Matrix.mul_one 1)
    (Q := 1) (Q' := 1) (Matrix.mul_one 1) (Matrix.mul_one 1) F x u
end Trajectories

lemma rank_mul_left_of_inv {K : Type*} [Field K] {a b c : ℕ} {L : M[a, b, K]} {L' : M[b, a, K]}
    (h : L' * L = 1) (M : M[b, c, K]) : (L * M).rank = M.rank := le_antisymm (rank_mul_le_right L M)
  (by simpa [← Matrix.mul_assoc, h] using rank_mul_le_right L' (L * M))
lemma rank_mul_right_of_inv {K : Type*} [Field K] {a b c : ℕ} {R : M[b, c, K]} {R' : M[c, b, K]}
    (h : R * R' = 1) (M : M[a, b, K]) : (M * R).rank = M.rank := le_antisymm (rank_mul_le_left M R)
  (by simpa [Matrix.mul_assoc, h] using rank_mul_le_left (M * R) R')
lemma rank_blockCols2_blockMat2x2_blockRows2 {K : Type*} [Field K] {r d p q m : ℕ}
    (P₁₁ : M[r, p, K]) (P₁₂ : M[r, q, K]) (P₂₁ : M[d, p, K]) (P₂₂ : M[d, q, K]) (B₁ : M[r, m, K])
    (B₂ : M[d, m, K]) : (blockCols2 (blockMat2x2 P₁₁ P₁₂ P₂₁ P₂₂) (blockRows2 B₁ B₂)).rank =
      (blockMat2x2 P₁₁ (blockCols2 P₁₂ B₁) P₂₁ (blockCols2 P₂₂ B₂)).rank := by
  refine congrArg (fun W : Submodule K V[r + d, K] ↦ Module.finrank K W) ?_
  ext y; simp only [LinearMap.mem_range, mulVecLin_apply]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨appendVec (fstVec (fstVec u)) (appendVec (sndVec (fstVec u)) (sndVec u)),
    by rw [← hu]; simp [blockCols2_mulVec, blockMat2x2_mulVec, appendVec_add, add_assoc]⟩,
    fun ⟨v, hv⟩ ↦ ⟨appendVec (appendVec (fstVec v) (fstVec (sndVec v))) (sndVec (sndVec v)),
    by rw [← hv]; simp [blockCols2_mulVec, blockMat2x2_mulVec, appendVec_add, add_assoc]⟩⟩
lemma finrank_range_diag_one_sup {K : Type*} [Field K] {r d q p : ℕ} (X₁ : M[r, p, K])
    (X₂ : M[d, p, K]) : Module.finrank K ↥(LinearMap.range
      (blockMat2x2 (1 : M[r, r, K]) 0 0 (0 : M[d, q, K])).mulVecLin ⊔
      LinearMap.range (blockRows2 X₁ X₂).mulVecLin) = r + X₂.rank := by
  rw [← range_blockCols2]
  change (blockCols2 (blockMat2x2 (1 : M[r, r, K]) 0 0 (0 : M[d, q, K])) (blockRows2 X₁ X₂)).rank =
    r + X₂.rank
  let Y₁ := blockCols2 (0 : M[r, q, K]) X₁
  have hinv : blockMat2x2 (1 : M[r, r, K]) (-Y₁) 0 (1 : M[q + p, q + p, K]) *
      blockMat2x2 1 Y₁ 0 1 = 1 := by simp
  have hmul : blockMat2x2 (1 : M[r, r, K]) Y₁ 0 (blockCols2 0 X₂) *
      blockMat2x2 (1 : M[r, r, K]) (-Y₁) 0 1 =
      blockMat2x2 (1 : M[r, r, K]) 0 0 (blockCols2 0 X₂) := by simp
  rw [rank_blockCols2_blockMat2x2_blockRows2, ← rank_mul_right_of_inv hinv, hmul,
    rank_blockMat2x2_diag, rank_one, Fintype.card_fin, Nat.add_left_cancel_iff]
  change Module.finrank K (LinearMap.range (blockCols2 (0 : M[d, q, K]) X₂).mulVecLin) = _
  rw [range_blockCols2, show LinearMap.range (0 : M[d, q, K]).mulVecLin = ⊥ by ext v; simp,
    bot_sup_eq]; rfl
lemma daePencilRatFunc_eq_blockCols2_map {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ} (E A : M[ℓ, n, 𝕜])
    (B : M[ℓ, m, 𝕜]) : daePencilRatFunc E A B =
      blockCols2 ((algebraMap 𝕜[X] (RatFunc 𝕜) Polynomial.X) •
        E.map ((algebraMap 𝕜[X] (RatFunc 𝕜)).comp Polynomial.C) -
        A.map ((algebraMap 𝕜[X] (RatFunc 𝕜)).comp Polynomial.C))
        (B.map ((algebraMap 𝕜[X] (RatFunc 𝕜)).comp Polynomial.C)) := by
  ext i j; obtain ⟨s | s, rfl⟩ := finSumFinEquiv.surjective j
  · simp [daePencilRatFunc_def, daePencilPoly_def, Algebra.smul_def]; ring
  · simp [daePencilRatFunc_def, daePencilPoly_def]
private lemma blockMat2x2_shear_inv {R : Type*} [Ring R] {n n' m : ℕ} {Q : M[n, n', R]}
    {Q' : M[n', n, R]} (hQ : Q * Q' = 1) (F : M[m, n', R]) :
    blockMat2x2 Q 0 (-F) (1 : M[m, m, R]) * blockMat2x2 Q' 0 (F * Q') (1 : M[m, m, R]) = 1 := by
  rw [blockMat2x2_mul]; simp [hQ, Matrix.neg_mul, ← Matrix.mul_assoc, neg_add_cancel]
private lemma pencil_map_rank_equiv {𝕜 S H : Type*} [Field 𝕜] [Field S] [FunLike H 𝕜 S]
    [RingHomClass H 𝕜 S] {ℓ ℓ' n n' m : ℕ} (φ : H) (s : S) (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜])
    {P : M[ℓ', ℓ, 𝕜]} {P' : M[ℓ, ℓ', 𝕜]} (hP'P : P' * P = 1) {Q : M[n, n', 𝕜]} {Q' : M[n', n, 𝕜]}
    (hQQ' : Q * Q' = 1) (F : M[m, n', 𝕜]) :
    (blockCols2 (s • (P * E * Q).map φ - (P * A * Q + P * B * F).map φ) ((P * B).map φ)).rank =
      (blockCols2 (s • E.map φ - A.map φ) (B.map φ)).rank := by
  have hP_map : P'.map φ * P.map φ = 1 := by
    rw [← Matrix.map_mul, hP'P, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hQ_map : Q.map φ * Q'.map φ = 1 := by
    rw [← Matrix.map_mul, hQQ', Matrix.map_one _ (map_zero φ) (map_one φ)]
  have heq : blockCols2 (s • (P * E * Q).map φ - (P * A * Q + P * B * F).map φ) ((P * B).map φ) =
      P.map φ * blockCols2 (s • E.map φ - A.map φ) (B.map φ) *
        blockMat2x2 (Q.map φ) 0 (-(F.map φ)) (1 : M[m, m, S]) := by
    rw [show (P * A * Q + P * B * F).map φ = P.map φ * A.map φ * Q.map φ +
      P.map φ * B.map φ * F.map φ by simp only [Matrix.map_add _ (map_add φ), Matrix.map_mul]]
    simp only [Matrix.map_mul, mul_blockCols2, blockCols2_mul_blockMat2x2]; congr 1
    · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg]; abel_nf
    · simp
  rw [heq, rank_mul_right_of_inv (blockMat2x2_shear_inv hQ_map (F.map φ)),
    rank_mul_left_of_inv hP_map]
/-- Equivalence and feedback invariance of `blockCols2`, `blockCols3`, and DAE pencil ranks. -/
theorem rank_invariants_equiv {𝕜 : Type*} [RCLike 𝕜] {ℓ ℓ' n n' m : ℕ} (E A : M[ℓ, n, 𝕜])
    (B : M[ℓ, m, 𝕜]) {P : M[ℓ', ℓ, 𝕜]} {P' : M[ℓ, ℓ', 𝕜]} (hP'P : P' * P = 1) {Q : M[n, n', 𝕜]}
    {Q' : M[n', n, 𝕜]} (hQQ' : Q * Q' = 1) (F : M[m, n', 𝕜]) :
    (blockCols2 (P * E * Q) (P * B)).rank = (blockCols2 E B).rank ∧
    (blockCols3 (P * E * Q) (P * A * Q + P * B * F) (P * B)).rank = (blockCols3 E A B).rank ∧
    (∀ z : ℂ, (daePencilComplex (P * E * Q) (P * A * Q + P * B * F) (P * B) z).rank =
      (daePencilComplex E A B z).rank) ∧
    (daePencilRatFunc (P * E * Q) (P * A * Q + P * B * F) (P * B)).rank =
      (daePencilRatFunc E A B).rank :=
  ⟨by rw [show blockCols2 (P * E * Q) (P * B) = P * blockCols2 E B * blockMat2x2 Q 0 0 1 by
      simp [Matrix.mul_assoc], rank_mul_right_of_inv (by simp [hQQ'] :
      blockMat2x2 Q 0 0 (1 : M[m, m, 𝕜]) * blockMat2x2 Q' 0 0 (1 : M[m, m, 𝕜]) = 1),
      rank_mul_left_of_inv hP'P],
   by have hinv := blockMat2x2_shear_inv (by simp [hQQ'] : blockMat2x2 Q 0 0 Q *
        blockMat2x2 Q' 0 0 Q' = 1) (-(blockCols2 (0 : M[m, n', 𝕜]) F))
      rw [neg_neg] at hinv
      rw [show blockCols3 (P * E * Q) (P * A * Q + P * B * F) (P * B) = P * blockCols3 E A B *
        blockMat2x2 (blockMat2x2 Q 0 0 Q) 0 (blockCols2 0 F) (1 : M[m, m, 𝕜]) from
        ext_of_mulVec fun u ↦ by
          simp only [Matrix.mul_assoc P (blockCols3 E A B), ← mulVec_mulVec u P, blockCols3_mulVec,
            blockMat2x2_mulVec, blockCols2_mulVec, one_mulVec, zero_mulVec, add_zero, zero_add,
            fstVec_appendVec, sndVec_appendVec, mulVec_add, add_mulVec, ← mulVec_mulVec]; abel,
        rank_mul_right_of_inv hinv, rank_mul_left_of_inv hP'P],
   fun z ↦ by simpa only [daePencilComplex_def] using
     pencil_map_rank_equiv (rclikeToComplex 𝕜) z E A B hP'P hQQ' F,
   by rw [daePencilRatFunc_eq_blockCols2_map, daePencilRatFunc_eq_blockCols2_map]
      exact pencil_map_rank_equiv _ _ E A B hP'P hQQ' F⟩

section NormalForm
variable {𝕜 : Type*} [Field 𝕜] {ℓ ℓ' n n' m : ℕ}
/-- Equivalence of any `E` to `blockMat2x2 (1 : Matrix (Fin E.rank) (Fin E.rank) 𝕜) 0 0 0`. -/
theorem exists_rank_normal_form (E : M[ℓ, n, 𝕜]) :
    ∃ (P : M[E.rank + (ℓ - E.rank), ℓ, 𝕜]) (P' : M[ℓ, E.rank + (ℓ - E.rank), 𝕜])
      (Q : M[n, E.rank + (n - E.rank), 𝕜]) (Q' : M[E.rank + (n - E.rank), n, 𝕜]),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      P * E * Q = blockMat2x2 (1 : M[E.rank, E.rank, 𝕜]) 0 0 0 := by
  classical
  have hmi {a b : ℕ} (M : GL (Fin a) 𝕜) (e : Fin b ≃ Fin a) : ((M : M[a, a, 𝕜]).submatrix e id) *
      (((M⁻¹ : GL (Fin a) 𝕜) : M[a, a, 𝕜]).submatrix id e) = 1 := by
    rw [← submatrix_mul _ _ e id e Function.bijective_id,
      show (M : M[a, a, 𝕜]) * (M⁻¹ : GL (Fin a) 𝕜) = 1 from Units.mul_inv _, submatrix_one_equiv]
  have him {a b : ℕ} (M : GL (Fin a) 𝕜) (e : Fin b ≃ Fin a) :
      (((M⁻¹ : GL (Fin a) 𝕜) : M[a, a, 𝕜]).submatrix id e) * ((M : M[a, a, 𝕜]).submatrix e id) =
      1 := by
    rw [← submatrix_mul _ _ id e id e.bijective,
      show ((M⁻¹ : GL (Fin a) 𝕜) : M[a, a, 𝕜]) * M = 1 from Units.inv_mul _]; rfl
  obtain ⟨r, hrℓ, hrn, U, V, a, ha, hUV⟩ := exists_mul_mul_eq_rectDiagonal E
  let Dm := diagonal fun i : Fin ℓ ↦ if h : (i : ℕ) < r then (a ⟨i, h⟩)⁻¹ else 1
  let D : GL (Fin ℓ) 𝕜 := Units.mkOfMulEqOne Dm
    (diagonal fun i ↦ if h : (i : ℕ) < r then a ⟨i, h⟩ else 1) (by
      rw [diagonal_mul_diagonal]; refine (congrArg diagonal (funext fun i ↦ ?_)).trans diagonal_one
      split_ifs with h; exacts [inv_mul_cancel₀ (ha ⟨i, h⟩), mul_one 1])
  let eL := finCongr (Nat.add_sub_of_le hrℓ); let eN := finCongr (Nat.add_sub_of_le hrn)
  let P₀ := ((D * U : GL (Fin ℓ) 𝕜) : M[ℓ, ℓ, 𝕜]).submatrix eL id
  let P₀' := (((D * U)⁻¹ : GL (Fin ℓ) 𝕜) : M[ℓ, ℓ, 𝕜]).submatrix id eL
  let Q₀ := (V : M[n, n, 𝕜]).submatrix id eN
  let Q₀' := ((V⁻¹ : GL (Fin n) 𝕜) : M[n, n, 𝕜]).submatrix eN id
  have hQ₀Q₀' : Q₀ * Q₀' = 1 := by have h := him V⁻¹ eN; simp only [inv_inv] at h; exact h
  have hQ₀'Q₀ : Q₀' * Q₀ = 1 := by have h := hmi V⁻¹ eN; simp only [inv_inv] at h; exact h
  have hPEQ : P₀ * E * Q₀ = blockMat2x2 (1 : M[r, r, 𝕜]) 0 0 0 := by
    have hones : ((D * U : GL (Fin ℓ) 𝕜) : M[ℓ, ℓ, 𝕜]) * E * (V : M[n, n, 𝕜]) =
        rectDiagonal ℓ n (fun _ : Fin r ↦ (1 : 𝕜)) := by
      change (Dm * (U : M[ℓ, ℓ, 𝕜])) * E * _ = _; rw [Matrix.mul_assoc Dm, Matrix.mul_assoc Dm, hUV]
      ext i j; simp only [Dm, diagonal_mul, rectDiagonal_def, of_apply]; split_ifs with h1 h2 h3
      exacts [inv_mul_cancel₀ (ha ⟨i, h2.2⟩), mul_zero _, False.elim (h1 h3.2), one_mul 0]
    rw [show P₀ * E * Q₀ = (((D * U : GL (Fin ℓ) 𝕜) : M[ℓ, ℓ, 𝕜]) * E *
      (V : M[n, n, 𝕜])).submatrix eL eN by ext; simp [P₀, Q₀, Matrix.mul_apply], hones]
    ext i j; obtain ⟨si | si, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;>
        simp [blockMat2x2, rectDiagonal_def, eL, eN]
    · simp [Matrix.one_apply, Fin.ext_iff]
    · have := si.isLt; omega
  have hrank : E.rank = r := by
    have hr := congrArg Matrix.rank hPEQ
    rwa [rank_mul_right_of_inv hQ₀Q₀', rank_mul_left_of_inv (him (D * U) eL),
      rank_blockMat2x2_diag, rank_one, rank_zero, Fintype.card_fin, add_zero] at hr
  subst hrank; exact ⟨P₀, P₀', Q₀, Q₀', hmi (D * U) eL, him (D * U) eL, hQ₀Q₀', hQ₀'Q₀, hPEQ⟩
/-- Canonical injective kernel basis `Q * [0; I_{n - rk E}]` from a rank normal form of `E`. -/
theorem isKernelBasisMatrix_of_normal_form {E : M[ℓ, n, 𝕜]} {P : M[E.rank + (ℓ - E.rank), ℓ, 𝕜]}
    {P' : M[ℓ, E.rank + (ℓ - E.rank), 𝕜]} {Q : M[n, E.rank + (n - E.rank), 𝕜]}
    {Q' : M[E.rank + (n - E.rank), n, 𝕜]} (hP'P : P' * P = 1) (hQQ' : Q * Q' = 1)
    (hQ'Q : Q' * Q = 1) (hPEQ : P * E * Q = blockMat2x2 (1 : M[E.rank, E.rank, 𝕜]) 0 0 0) :
    IsKernelBasisMatrix E (Q * blockRows2 (0 : M[E.rank, n - E.rank, 𝕜]) 1) ∧
      Function.Injective (Q * blockRows2 (0 : M[E.rank, n - E.rank, 𝕜]) 1).mulVecLin := by
  let Z := Q * blockRows2 (0 : M[E.rank, n - E.rank, 𝕜]) 1
  refine ⟨(isKernelBasisMatrix_iff E Z).mpr (Submodule.ext fun v ↦ ⟨?_, fun hv ↦ ?_⟩),
    fun c₁ c₂ h ↦ mulVec_cancel_left (by
      rw [show (blockCols2 (0 : M[n - E.rank, E.rank, 𝕜]) 1 * Q') * Z =
        blockCols2 (0 : M[n - E.rank, E.rank, 𝕜]) 1 * (Q' * Q) * blockRows2 0 1 by
          simp [Z, Matrix.mul_assoc], hQ'Q, Matrix.mul_one]; simp) h⟩
  · rintro ⟨c, rfl⟩; change E *ᵥ (Z *ᵥ c) = 0; rw [mulVec_mulVec,
      show E * Z = P' * ((P * E * Q) * blockRows2 0 1) by simp [Z, ← Matrix.mul_assoc, hP'P], hPEQ]
    simp
  · have hv' : (P * E * Q) *ᵥ (Q' *ᵥ v) = 0 := by
      rw [mulVec_mulVec, Matrix.mul_assoc (P * E) Q Q', hQQ', Matrix.mul_one, ← mulVec_mulVec v P E]
      change P *ᵥ (E *ᵥ v) = 0; rw [show E *ᵥ v = 0 from hv, mulVec_zero]
    rw [hPEQ, blockMat2x2_mulVec] at hv'; refine ⟨sndVec (Q' *ᵥ v), ?_⟩; change Z *ᵥ _ = v
    rw [← mulVec_mulVec _ Q, blockRows2_mulVec, zero_mulVec, one_mulVec,
      ← (by simpa using congrArg fstVec hv' : fstVec (Q' *ᵥ v) = 0), appendVec_fstVec_sndVec,
      mulVec_mulVec, hQQ', one_mulVec]
/-- Existence of an injective kernel basis matrix `Z ∈ 𝕜^{n × (n - rk E)}` with `im Z = ker E`. -/
theorem exists_isKernelBasisMatrix (E : M[ℓ, n, 𝕜]) :
    ∃ Z : M[n, n - E.rank, 𝕜], IsKernelBasisMatrix E Z ∧ Function.Injective Z.mulVecLin := by
  obtain ⟨_, P', Q, _, _, hP'P, hQQ', hQ'Q, hPEQ⟩ := exists_rank_normal_form E
  exact ⟨Q * blockRows2 0 1, isKernelBasisMatrix_of_normal_form hP'P hQQ' hQ'Q hPEQ⟩
/-- Coordinate-free formula for `(blockCols3 E (A * Z) B).rank` when `IsKernelBasisMatrix E Z`. -/
theorem blockCols3_mul_isKernelBasisMatrix_rank_eq (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜])
    {Z : M[n, n - E.rank, 𝕜]} (hZ : IsKernelBasisMatrix E Z) :
    (blockCols3 E (A * Z) B).rank = Module.finrank 𝕜 ↥(LinearMap.range E.mulVecLin ⊔
      Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin) ⊔
      LinearMap.range B.mulVecLin : Submodule 𝕜 V[ℓ, 𝕜]) := by
  change Module.finrank 𝕜 (LinearMap.range (blockCols3 E (A * Z) B).mulVecLin) = _
  rw [blockCols3_def, range_blockCols2, range_blockCols2, mulVecLin_mul, LinearMap.range_comp,
    (isKernelBasisMatrix_iff E Z).mp hZ]
/-- Any two kernel basis matrices `Z₁, Z₂` of `E` yield equal `(blockCols3 E (A * Z) B).rank`. -/
theorem blockCols3_isKernelBasisMatrix_rank_congr (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜])
    {Z₁ Z₂ : M[n, n - E.rank, 𝕜]} (hZ₁ : IsKernelBasisMatrix E Z₁)
    (hZ₂ : IsKernelBasisMatrix E Z₂) :
    (blockCols3 E (A * Z₁) B).rank = (blockCols3 E (A * Z₂) B).rank := by
  rw [blockCols3_mul_isKernelBasisMatrix_rank_eq E A B hZ₁,
    blockCols3_mul_isKernelBasisMatrix_rank_eq E A B hZ₂]
/-- Equivalence and state-feedback invariance of `finrank (im E + A (ker E) + im B)`. -/
theorem finrank_sup_map_ker_equiv (E A : M[ℓ, n, 𝕜]) (B : M[ℓ, m, 𝕜]) {P : M[ℓ', ℓ, 𝕜]}
    {P' : M[ℓ, ℓ', 𝕜]} (hPP' : P * P' = 1) (hP'P : P' * P = 1) {Q : M[n, n', 𝕜]} {Q' : M[n', n, 𝕜]}
    (hQQ' : Q * Q' = 1) (F : M[m, n', 𝕜]) :
    Module.finrank 𝕜 ↥(LinearMap.range (P * E * Q).mulVecLin ⊔
      Submodule.map (P * A * Q + P * B * F).mulVecLin (LinearMap.ker (P * E * Q).mulVecLin) ⊔
      LinearMap.range (P * B).mulVecLin : Submodule 𝕜 V[ℓ', 𝕜]) =
    Module.finrank 𝕜 ↥(LinearMap.range E.mulVecLin ⊔
      Submodule.map A.mulVecLin (LinearMap.ker E.mulVecLin) ⊔
      LinearMap.range B.mulVecLin : Submodule 𝕜 V[ℓ, 𝕜]) := by
  have hle {a b c d : ℕ} (E₀ A₀ : M[a, c, 𝕜]) (B₀ : M[a, m, 𝕜]) {L : M[b, a, 𝕜]} {L' : M[a, b, 𝕜]}
      (h1 : L * L' = 1) (h2 : L' * L = 1) (R : M[c, d, 𝕜]) (G : M[m, d, 𝕜]) :
      Module.finrank 𝕜 ↥(LinearMap.range (L * E₀ * R).mulVecLin ⊔
        Submodule.map (L * A₀ * R + L * B₀ * G).mulVecLin (LinearMap.ker (L * E₀ * R).mulVecLin) ⊔
        LinearMap.range (L * B₀).mulVecLin : Submodule 𝕜 V[b, 𝕜]) ≤
      Module.finrank 𝕜 ↥(LinearMap.range E₀.mulVecLin ⊔
        Submodule.map A₀.mulVecLin (LinearMap.ker E₀.mulVecLin) ⊔
        LinearMap.range B₀.mulVecLin : Submodule 𝕜 V[a, 𝕜]) := by
    let eL : V[b, 𝕜] ≃ₗ[𝕜] V[a, 𝕜] := LinearEquiv.ofLinearMap L'.mulVecLin L.mulVecLin
      (by ext v i; simp [← mulVecLin_mul, h2]) (by ext v i; simp [← mulVecLin_mul, h1])
    have hL'L (w : V[a, 𝕜]) : L' *ᵥ (L *ᵥ w) = w := by rw [mulVec_mulVec, h2, one_mulVec]
    rw [← eL.finrank_map_eq]; refine Submodule.finrank_mono ?_; rintro _ ⟨y, hy, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨y₁₂, hy₁₂, _, ⟨u, rfl⟩, rfl⟩
    rcases Submodule.mem_sup.mp hy₁₂ with ⟨_, ⟨x₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
    have hx₂_ker : R *ᵥ x₂ ∈ LinearMap.ker E₀.mulVecLin := by
      have h0 : (L * E₀ * R) *ᵥ x₂ = 0 := hx₂; rw [← mulVec_mulVec, ← mulVec_mulVec] at h0
      exact mulVec_cancel_left h2 (by rwa [mulVec_zero])
    change L' *ᵥ ((L * E₀ * R) *ᵥ x₁ + (L * A₀ * R + L * B₀ * G) *ᵥ x₂ + (L * B₀) *ᵥ u) ∈ _
    simp only [mulVec_add, add_mulVec, ← mulVec_mulVec, hL'L, ← add_assoc (E₀ *ᵥ _)]
    rw [add_assoc _ (B₀ *ᵥ _), ← mulVec_add B₀]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (LinearMap.mem_range_self _ (R *ᵥ x₁))
      (Submodule.mem_map_of_mem hx₂_ker)) (LinearMap.mem_range_self _ (G *ᵥ x₂ + u))
  obtain ⟨hE, hA, hB⟩ := equiv_inv_identities E A B hP'P hQQ' F
  refine le_antisymm (hle E A B hPP' hP'P Q F) ?_
  have h := hle (P * E * Q) (P * A * Q + P * B * F) (P * B) hP'P hPP' Q' (-F * Q')
  rwa [hE, hA, hB] at h

/-! ### 4. Block Pencil Rank Additivity, Factorizations, and Impulse Normal Form -/
lemma exists_mul_eq_of_range_le {M : M[ℓ, n, 𝕜]} {N : M[ℓ, m, 𝕜]}
    (h : LinearMap.range N.mulVecLin ≤ LinearMap.range M.mulVecLin) :
    ∃ X : M[n, m, 𝕜], M * X = N := by
  classical
  choose x hx using fun j : Fin m ↦
    LinearMap.mem_range.mp (h (LinearMap.mem_range_self N.mulVecLin (Pi.single j 1)))
  refine ⟨of fun i j ↦ x j i, ext_of_mulVec fun v ↦ ?_⟩
  rw [show v = ∑ j : Fin m, v j • Pi.single j 1 by ext k; simp [Pi.single_apply], mulVec_sum,
    mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, mulVec_smul, ← mulVec_mulVec _ M,
    show (of fun a b ↦ x b a) *ᵥ Pi.single j 1 = x j by ext; simp [mulVec, dotProduct,
      Pi.single_apply], show M *ᵥ x j = N *ᵥ Pi.single j 1 from hx j]
lemma exists_mul_eq_of_rank_blockCols2_eq {M : M[ℓ, n, 𝕜]} {N : M[ℓ, m, 𝕜]}
    (h : (blockCols2 M N).rank = M.rank) : ∃ X : M[n, m, 𝕜], M * X = N :=
  exists_mul_eq_of_range_le (le_sup_right.trans_eq (Submodule.eq_of_le_of_finrank_eq le_sup_left
    (by rw [← range_blockCols2]; exact h.symm)).symm)
lemma exists_add_eq_of_blockCols2_rank_eq {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    (h : (blockCols2 E B).rank = (blockCols3 E A B).rank) :
    ∃ (M : M[n, n, 𝕜]) (F : M[m, n, 𝕜]), A = E * M + B * F := by
  have heq : LinearMap.range (blockCols2 E B).mulVecLin =
      LinearMap.range (blockCols2 E B).mulVecLin ⊔ LinearMap.range A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left <| h.trans <| by
      change Module.finrank 𝕜 (LinearMap.range (blockCols3 E A B).mulVecLin) = _
      rw [blockCols3_def, range_blockCols2, range_blockCols2, range_blockCols2, sup_right_comm]
  obtain ⟨X, hX⟩ := exists_mul_eq_of_range_le (le_sup_right.trans_eq heq.symm)
  exact ⟨blockCols2 1 0 * X, blockCols2 0 1 * X,
    by rw [← blockCols2_mul_blockRows2, blockRows2_proj_id, hX]⟩
/-- Rank additivity for `[M₁₁, M₁₂; 0, M₂₂]` via a kernel basis `N` of `M₂₂`. -/
theorem block_pencil_rank_eq_add_rank {p₁ p₂ q : ℕ} (M₁₁ : M[ℓ, p₁, 𝕜]) (M₁₂ : M[ℓ, p₂, 𝕜])
    (M₂₂ : M[ℓ', p₂, 𝕜]) {N : M[p₂, q, 𝕜]}
    (hN : LinearMap.range N.mulVecLin = LinearMap.ker M₂₂.mulVecLin) :
    (blockMat2x2 M₁₁ M₁₂ 0 M₂₂).rank = (blockCols2 M₁₁ (M₁₂ * N)).rank + M₂₂.rank := by
  let M := blockMat2x2 M₁₁ M₁₂ 0 M₂₂
  let π₂ : LinearMap.range M.mulVecLin →ₗ[𝕜] V[ℓ', 𝕜] :=
    { toFun := fun y ↦ sndVec y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₁ : LinearMap.ker π₂ →ₗ[𝕜] V[ℓ, 𝕜] :=
    { toFun := fun y ↦ fstVec y.1.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrng : LinearMap.range π₂ = LinearMap.range M₂₂.mulVecLin := by
    ext z; simp only [LinearMap.mem_range, mulVecLin_apply, Subtype.exists]
    refine ⟨?_, fun ⟨u₂, hu₂⟩ ↦ ⟨M *ᵥ appendVec 0 u₂, ⟨appendVec 0 u₂, rfl⟩,
      by change sndVec (M *ᵥ appendVec 0 u₂) = z; simp [M, hu₂]⟩⟩
    rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨sndVec u, by change _ = sndVec (M *ᵥ u); simp [M, blockMat2x2_mulVec]⟩
  have hπ₁_inj : Function.Injective π₁ := fun ⟨⟨y₁, _⟩, hy₁⟩ ⟨⟨y₂, _⟩, hy₂⟩ h ↦
    Subtype.ext <| Subtype.ext <| by
      change fstVec y₁ = fstVec y₂ at h; change sndVec y₁ = 0 at hy₁; change sndVec y₂ = 0 at hy₂
      change y₁ = y₂; rw [← appendVec_fstVec_sndVec y₁, ← appendVec_fstVec_sndVec y₂, h, hy₁, hy₂]
  have hπ₁_rng : LinearMap.range π₁ = LinearMap.range (blockCols2 M₁₁ (M₁₂ * N)).mulVecLin := by
    ext w; simp only [LinearMap.mem_range, mulVecLin_apply, Subtype.exists]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, hu₂, rfl⟩
      have hker : sndVec u ∈ LinearMap.ker M₂₂.mulVecLin := by
        change sndVec (M *ᵥ u) = 0 at hu₂; simpa [M, blockMat2x2_mulVec] using hu₂
      obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (hN.symm ▸ hker); rw [mulVecLin_apply] at hv
      refine ⟨appendVec (fstVec u) v, ?_⟩
      change blockCols2 M₁₁ (M₁₂ * N) *ᵥ _ = fstVec (M *ᵥ u)
      rw [blockCols2_mulVec_appendVec, ← mulVec_mulVec v M₁₂ N, hv]; simp [M, blockMat2x2_mulVec]
    · rintro ⟨u, rfl⟩
      have hNv : M₂₂ *ᵥ (N *ᵥ sndVec u) = 0 := by
        change N *ᵥ sndVec u ∈ LinearMap.ker M₂₂.mulVecLin
        rw [← hN]; exact LinearMap.mem_range_self _ _
      exact ⟨M *ᵥ appendVec (fstVec u) (N *ᵥ sndVec u), ⟨_, rfl⟩,
        by change sndVec (M *ᵥ _) = 0; simp [M, hNv],
        by change fstVec (M *ᵥ _) = _; simp [M, mulVec_mulVec, blockCols2_mulVec]⟩
  have hdim := (LinearMap.finrank_range_add_finrank_ker π₂).symm
  rw [hrng, (LinearMap.finrank_range_of_inj hπ₁_inj).symm, hπ₁_rng] at hdim
  exact hdim.trans (Nat.add_comm _ _)
end NormalForm

/-- Pencil rank decomposition in reduced normal form over a field extension `φ : 𝕜 →+* S`. -/
theorem normal_form_pencil_map_rank {𝕜 S H : Type*} [Field 𝕜] [Field S] [FunLike H 𝕜 S]
    [RingHomClass H 𝕜 S] {r d q m k : ℕ} (φ : H) (s : S) (K₁₁ : M[r, r, 𝕜]) (A₁₂ : M[r, q, 𝕜])
    (A₂₂ : M[d, q, 𝕜]) (B₁ : M[r, m, 𝕜]) (B₂ : M[d, m, 𝕜]) {N₀ : M[q + m, k, 𝕜]}
    (hker₀ : LinearMap.range N₀.mulVecLin = LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin)
    (hinj₀ : Function.Injective N₀.mulVecLin) :
    (blockCols2 (s • (blockMat2x2 (1 : M[r, r, 𝕜]) 0 0 (0 : M[d, q, 𝕜])).map φ -
      (blockMat2x2 K₁₁ A₁₂ 0 A₂₂).map φ) ((blockRows2 B₁ B₂).map φ)).rank =
      (blockCols2 (s • (1 : M[r, r, S]) - K₁₁.map φ) ((blockCols2 A₁₂ B₁ * N₀).map φ)).rank +
        (blockCols2 A₂₂ B₂).rank := by
  let S_neg : M[q + m, q + m, 𝕜] := blockMat2x2 (-1) 0 0 1
  have hS_inv : S_neg * S_neg = 1 := by simp [S_neg]
  have hneg {a : ℕ} (X : M[a, q, 𝕜]) (Y : M[a, m, 𝕜]) :
      blockCols2 (-X.map φ) (Y.map φ) = (blockCols2 X Y * S_neg).map φ := by
    simp only [S_neg, blockCols2_mul_blockMat2x2]
    ext i j; obtain ⟨sj | sj, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockCols2_def]
  simp only [blockMat2x2_map, Matrix.map_one _ (map_zero φ) (map_one φ),
    Matrix.map_zero _ (map_zero φ), blockMat2x2_smul, smul_zero, blockMat2x2_sub, zero_sub,
    neg_zero, blockRows2_map, rank_blockCols2_blockMat2x2_blockRows2]
  let N' := S_neg * N₀; let M₂₂_S := blockCols2 (-A₂₂.map φ) (B₂.map φ)
  have hM₂₂_rk : M₂₂_S.rank = (blockCols2 A₂₂ B₂).rank := by
    change (blockCols2 (-A₂₂.map φ) (B₂.map φ)).rank = _; rw [hneg A₂₂ B₂]
    exact (rank_map _ (RingHomClass.toRingHom φ)).trans (rank_mul_right_of_inv hS_inv _)
  have hN₀_mul : blockCols2 A₂₂ B₂ * N₀ = 0 := ext_of_mulVec fun v ↦ by
    rw [← mulVec_mulVec, zero_mulVec]; change N₀ *ᵥ v ∈ LinearMap.ker (blockCols2 A₂₂ B₂).mulVecLin
    rw [← hker₀]; exact LinearMap.mem_range_self _ v
  have hker_S : LinearMap.range (N'.map φ).mulVecLin = LinearMap.ker M₂₂_S.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, rfl⟩; change M₂₂_S *ᵥ (N'.map φ *ᵥ v) = 0
      rw [mulVec_mulVec, show M₂₂_S = (blockCols2 A₂₂ B₂ * S_neg).map φ from hneg A₂₂ B₂,
        ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc S_neg, hS_inv, Matrix.one_mul,
        hN₀_mul, Matrix.map_zero _ (map_zero φ), zero_mulVec]
    · have hN₀_rk : N₀.rank = k := by
        simpa [Fintype.card_fin] using (rank_eq_card_iff_mulVec_injective N₀).mpr hinj₀
      have hN'_rk : (N'.map φ).rank = k := by
        change (N'.map (RingHomClass.toRingHom φ)).rank = k
        rw [rank_map, rank_mul_left_of_inv hS_inv N₀, hN₀_rk]
      have h0 := LinearMap.finrank_range_add_finrank_ker (blockCols2 A₂₂ B₂).mulVecLin
      have hS := LinearMap.finrank_range_add_finrank_ker M₂₂_S.mulVecLin
      rw [← hker₀, Module.finrank_fin_fun] at h0; rw [Module.finrank_fin_fun] at hS
      change (N'.map φ).rank = _; change (blockCols2 A₂₂ B₂).rank + N₀.rank = _ at h0
      change M₂₂_S.rank + _ = _ at hS; omega
  rw [block_pencil_rank_eq_add_rank _ _ M₂₂_S hker_S, hM₂₂_rk, hneg A₁₂ B₁, ← Matrix.map_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc S_neg, hS_inv, Matrix.one_mul]

section ImpulseNormalForm
variable {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
lemma normal_form_impulse_ranks {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    {P : M[E.rank + (ℓ - E.rank), ℓ, 𝕜]} {P' : M[ℓ, E.rank + (ℓ - E.rank), 𝕜]}
    {Q : M[n, E.rank + (n - E.rank), 𝕜]} {Q' : M[E.rank + (n - E.rank), n, 𝕜]} (hPP' : P * P' = 1)
    (hP'P : P' * P = 1) (hQQ' : Q * Q' = 1)
    (hPEQ : P * E * Q = blockMat2x2 (1 : M[E.rank, E.rank, 𝕜]) 0 0 0)
    {A₁₁ : M[E.rank, E.rank, 𝕜]} {A₁₂ : M[E.rank, n - E.rank, 𝕜]}
    {A₂₁ : M[ℓ - E.rank, E.rank, 𝕜]} {A₂₂ : M[ℓ - E.rank, n - E.rank, 𝕜]}
    {B₁ : M[E.rank, m, 𝕜]} {B₂ : M[ℓ - E.rank, m, 𝕜]}
    (hA₀ : P * A * Q = blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂) (hB₀ : P * B = blockRows2 B₁ B₂) :
    (∀ Z : M[n, n - E.rank, 𝕜], IsKernelBasisMatrix E Z →
      (blockCols3 E (A * Z) B).rank = E.rank + (blockCols2 A₂₂ B₂).rank) ∧
    (blockCols3 E A B).rank = E.rank + (blockCols2 (blockCols2 A₂₂ B₂) A₂₁).rank := by
  let E₀ : M[E.rank + (ℓ - E.rank), E.rank + (n - E.rank), 𝕜] := blockMat2x2 1 0 0 0
  have hker_E₀ : LinearMap.ker E₀.mulVecLin =
      LinearMap.range (blockRows2 (0 : M[E.rank, n - E.rank, 𝕜]) 1).mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.mem_range, mulVecLin_apply]
    refine ⟨fun hv ↦ ⟨sndVec v, ?_⟩, fun ⟨c, hc⟩ ↦ by rw [← hc]; simp [E₀]⟩
    have hf : fstVec v = 0 := by rw [blockMat2x2_mulVec] at hv; simpa using congrArg fstVec hv
    rw [blockRows2_mulVec, zero_mulVec, one_mulVec, ← hf, appendVec_fstVec_sndVec]
  refine ⟨fun Z hZ ↦ ?_, ?_⟩
  · have hinv := finrank_sup_map_ker_equiv E A B hPP' hP'P hQQ' (0 : M[m, _, 𝕜])
    rw [Matrix.mul_zero, add_zero, hPEQ] at hinv
    have hmap : Submodule.map (P * A * Q).mulVecLin (LinearMap.ker E₀.mulVecLin) ⊔
        LinearMap.range (P * B).mulVecLin =
        LinearMap.range (blockRows2 (blockCols2 A₁₂ B₁) (blockCols2 A₂₂ B₂)).mulVecLin := by
      rw [hker_E₀, ← LinearMap.range_comp, ← mulVecLin_mul, hA₀, blockMat2x2_mul_blockRows2]
      simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, hB₀, ← range_blockCols2,
        blockCols2_blockRows2_eq]
    rw [blockCols3_mul_isKernelBasisMatrix_rank_eq E A B hZ, ← hinv, sup_assoc, hmap,
      finrank_range_diag_one_sup]
  · have h3 := (rank_invariants_equiv E A B hP'P hQQ' (0 : M[m, _, 𝕜])).2.1
    rw [Matrix.mul_zero, add_zero, hPEQ, hA₀, hB₀] at h3; rw [← h3]
    change Module.finrank 𝕜 (LinearMap.range (blockCols3 E₀ _ _).mulVecLin) = _
    rw [blockCols3_def, range_blockCols2, range_blockCols2, sup_assoc,
      ← range_blockCols2 (blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂), blockMat2x2_eq_blockRows2,
      blockCols2_blockRows2_eq, finrank_range_diag_one_sup]; congr 1
    refine congrArg (fun W : Submodule 𝕜 V[ℓ - E.rank, 𝕜] ↦ Module.finrank 𝕜 W) ?_
    simp only [range_blockCols2, sup_comm (LinearMap.range A₂₁.mulVecLin), sup_right_comm]
/-- Block-triangular normal form when `rk [E, A Z, B] = rk [E, A, B]` eliminating `A₂₁`. -/
theorem exists_impulse_reduced_form {E A : M[ℓ, n, 𝕜]} {B : M[ℓ, m, 𝕜]}
    (hZ_all : ∀ Z : M[n, n - E.rank, 𝕜],
      IsKernelBasisMatrix E Z → (blockCols3 E (A * Z) B).rank = (blockCols3 E A B).rank) :
    ∃ (P : M[E.rank + (ℓ - E.rank), ℓ, 𝕜]) (P' : M[ℓ, E.rank + (ℓ - E.rank), 𝕜])
      (Q : M[n, E.rank + (n - E.rank), 𝕜]) (Q' : M[E.rank + (n - E.rank), n, 𝕜])
      (F : M[m, E.rank + (n - E.rank), 𝕜]) (K₁₁ : M[E.rank, E.rank, 𝕜])
      (A₁₂ : M[E.rank, n - E.rank, 𝕜]) (A₂₂ : M[ℓ - E.rank, n - E.rank, 𝕜])
      (B₁ : M[E.rank, m, 𝕜]) (B₂ : M[ℓ - E.rank, m, 𝕜]),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      P * E * Q = blockMat2x2 (1 : M[E.rank, E.rank, 𝕜]) 0 0 0 ∧
      P * A * Q + P * B * F = blockMat2x2 K₁₁ A₁₂ 0 A₂₂ ∧ P * B = blockRows2 B₁ B₂ ∧
      (blockCols3 E A B).rank = E.rank + (blockCols2 A₂₂ B₂).rank := by
  let r := E.rank; let d := ℓ - r; let q := n - r
  obtain ⟨P, P', Q₀, Q₀', hPP', hP'P, hQ₀Q₀', hQ₀'Q₀, hPEQ₀⟩ := exists_rank_normal_form E
  let A₀ := P * A * Q₀; let B₀ := P * B
  let A₁₁ : M[r, r, 𝕜] := blockCols2 1 0 * A₀ * blockRows2 1 0
  let A₁₂ : M[r, q, 𝕜] := blockCols2 1 0 * A₀ * blockRows2 0 1
  let A₂₁ : M[d, r, 𝕜] := blockCols2 0 1 * A₀ * blockRows2 1 0
  let A₂₂ : M[d, q, 𝕜] := blockCols2 0 1 * A₀ * blockRows2 0 1
  let B₁ : M[r, m, 𝕜] := blockCols2 1 0 * B₀; let B₂ : M[d, m, 𝕜] := blockCols2 0 1 * B₀
  have hA₀_eq : A₀ = blockMat2x2 A₁₁ A₁₂ A₂₁ A₂₂ := split_blockMat2x2 A₀
  have hB₀_eq : B₀ = blockRows2 B₁ B₂ := (blockRows2_proj_id B₀).symm
  obtain ⟨hrZ, hr3⟩ := normal_form_impulse_ranks hPP' hP'P hQ₀Q₀' hPEQ₀ hA₀_eq hB₀_eq
  obtain ⟨Z₁, hZ₁, _⟩ := exists_isKernelBasisMatrix E
  have hsub_rk : (blockCols2 (blockCols2 A₂₂ B₂) A₂₁).rank = (blockCols2 A₂₂ B₂).rank := by
    have h := hZ_all Z₁ hZ₁; rw [hrZ Z₁ hZ₁, hr3] at h; omega
  obtain ⟨LF, hLF⟩ := exists_mul_eq_of_rank_blockCols2_eq hsub_rk
  let L : M[q, r, 𝕜] := blockCols2 1 0 * LF; let F₂ : M[m, r, 𝕜] := blockCols2 0 1 * LF
  have hA₂₁_eq : A₂₁ = A₂₂ * L + B₂ * F₂ := by
    rw [← blockCols2_mul_blockRows2, blockRows2_proj_id, hLF]
  let Q₁ : M[r + q, r + q, 𝕜] := blockMat2x2 1 0 (-L) 1
  let Q₁' : M[r + q, r + q, 𝕜] := blockMat2x2 1 0 L 1
  let F : M[m, r + q, 𝕜] := blockCols2 (-F₂) 0; let K₁₁ := A₁₁ - A₁₂ * L - B₁ * F₂
  refine ⟨P, P', Q₀ * Q₁, Q₁' * Q₀', F, K₁₁, A₁₂, A₂₂, B₁, B₂, hPP', hP'P,
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁, show Q₁ * Q₁' = 1 by simp [Q₁, Q₁'],
      Matrix.one_mul, hQ₀Q₀'],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₀', hQ₀'Q₀, Matrix.one_mul]; simp [Q₁, Q₁'],
    by rw [← Matrix.mul_assoc _ Q₀ Q₁, hPEQ₀]; simp [Q₁], ?_, hB₀_eq, by rw [hr3, hsub_rk]⟩
  rw [← Matrix.mul_assoc _ Q₀ Q₁]; change A₀ * Q₁ + B₀ * F = blockMat2x2 K₁₁ A₁₂ 0 A₂₂
  rw [hA₀_eq, hB₀_eq]; dsimp only [Q₁, F, K₁₁]
  rw [blockMat2x2_mul, blockRows2_mul, mul_blockCols2, mul_blockCols2,
    ← blockMat2x2_eq_blockRows2 (B₁ * -F₂) (B₁ * 0) (B₂ * -F₂) (B₂ * 0), blockMat2x2_add]
  simp [hA₂₁_eq, sub_eq_add_neg, add_assoc]
end ImpulseNormalForm
end Papers.arxiv_2302_05156
