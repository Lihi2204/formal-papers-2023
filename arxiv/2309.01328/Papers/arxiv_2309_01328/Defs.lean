module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic

/-!
# Definitions for Patch-Based Low-Rank Image Inpainting

Core mathematical objects, operators, norms, tangent-space projections, structural assumptions,
and optimization formulations for patch-based image inpainting via low-rank matrix completion.

## Main declarations

- **Index types & norms**: `Pixel`, `Image`, `PatchCoord`, `LiftedRow`, `LiftedCol`,
  `LiftedMatrix`, `frobInner`, `frobNorm`, `specNorm`, `vecL2Norm`.
- **Patch & lifting operators**: `patchGroupMatrix` ($\bmH(\z)\big|_{\bOm_k}$),
  `liftBlockDiag` ($\bmG(\z)$), `pixelOccurrence` ($c_{\oom}$), `samplingBasis` ($\B_{\oom}$),
  `basisOpNorm` ($b_{\oom}$).
- **Sampling & projection operators**: `singleSampleOpB` ($\bmB_{\oom}$), `projB` ($\bmB$),
  `projBCompl` ($\bmB^{\perp}$), `sampleOpB` ($\bmB_{\La}$), `distinctSampleOpB` ($\bmB_{\La}'$),
  `bTwoNorm` ($\bnorm{\cdot}$), `bInfNorm` ($\binfnorm{\cdot}$).
- **SVD & tangent space**: `BlockCompactSVD`, `tangentProj` ($\calP_{\TT}$),
  `tangentProjCompl` ($\calP_{\TT}^{\perp}$).
- **Standing assumptions & problems**: `PatchInpaintingAssumptions` (Assumption 2.1),
  `patchNuclearNormSum`, `obsVec`, `IsUniqueNoisefreeSolution`, `IsNoisySolution`,
  `IsUniqueLiftedSolution`.

## Source correspondence

Corresponds to `template.tex`:
- Section 1.2 (`template.tex:244-262`): discrete image norms and inner products.
- Section 2 (`template.tex:265-368`): `\label{prob:imginp}`, `\label{prob:noisefree}`,
  `\label{prob:noise}`, `\label{DefineH*}`, `\label{USigmaV:U}`–`\label{USigmaV:V}`,
  `\label{assumptions}` (`\label{lowrankprior}`, `\label{assumptiononH}`,
  `\label{pixeloccurrence}`, `\label{incoherence}`).
- Section 3 (`template.tex:412-444`): $\bmG$, $\B_{\oom}$, $\bmB$, $\bmB_{\La}$, $\bmB_{\La}'$,
  $\bmB^{\perp}$, $\bnorm{\cdot}$, $\binfnorm{\cdot}$, $\TT$, $\calP_{\TT}$,
  `\label{prob:nuclear_norm_lifted}`.

## Formalization notes

- At `template.tex:352`, $\bmH(\e_{k_1}\e_{k_2})$ is written for $\bmH(\e_{k_1}\e_{k_2}^T)$; at
  `template.tex:414`, $\bmG : \mathbb{R}^{n\times n} \to \mathbb{R}^{N_1\times N_2}$ is written
  for $\bmG : \mathbb{R}^{N\times N} \to \mathbb{R}^{N_1\times N_2}$. Both typographical slips
  are corrected directly in the type signatures below.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix
open scoped BigOperators

public section

noncomputable section

/-! ### 1. Image Grids, Lifted Matrix Spaces, and Unambiguous Norms -/

/-- Two-dimensional pixel grid `[N]^2 = {0, ..., N - 1}^2`. -/
abbrev Pixel (N : ℕ) := Fin N × Fin N

/-- Real-valued discrete image `z : [N]^2 → ℝ`. -/
abbrev Image (N : ℕ) := Pixel N → ℝ

/-- Two-dimensional coordinate within an `n × n` image patch. -/
abbrev PatchCoord (n : ℕ) := Fin n × Fin n

/-- Row index type `[K] × [n]^2` of the block-diagonal lifted matrix (`N₁ = K n^2`). -/
abbrev LiftedRow (K n : ℕ) := Fin K × PatchCoord n

/-- Column index type `[K] × [N_p]` of the block-diagonal lifted matrix (`N₂ = K N_p`). -/
abbrev LiftedCol (K N_p : ℕ) := Fin K × Fin N_p

/-- Space `ℝ^{(K n^2) × (K N_p)}` of lifted block-diagonal patch matrices. -/
abbrev LiftedMatrix (K n N_p : ℕ) := Matrix (LiftedRow K n) (LiftedCol K N_p) ℝ

/-- Patch extraction and grouping map: for group `k : Fin K`, patch row `i : Fin n × Fin n`, and
patch column `j : Fin N_p`, `φ k i j : Pixel N` is the source image pixel at entry `(i, j)` of
$\bmH(\z)\big|_{\bOm_k}$. -/
abbrev PatchMap (N K n N_p : ℕ) := Fin K → PatchCoord n → Fin N_p → Pixel N

/-- Frobenius inner product `⟨A, B⟩ = ∑_{i, j} A i j * B i j = trace(Aᵀ * B)`. -/
def frobInner {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) : ℝ :=
  Matrix.frobeniusBilin ι κ A B

/-- Frobenius norm `‖A‖_F = √(⟨A, A⟩)`. -/
def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (frobInner A A)

/-- Spectral ($\ell_2$ operator) norm `‖A‖` on real matrices. -/
def specNorm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) : ℝ :=
  @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Euclidean $\ell_2$ norm `‖v‖_2 = √(∑ i, (v i)^2)` on finite coordinate functions. -/
def vecL2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (v i) ^ 2)

lemma frobInner_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = Matrix.frobeniusBilin ι κ A B := by
  unfold frobInner; rfl

lemma frobInner_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = ∑ i : ι, ∑ j : κ, A i j * B i j := by
  rw [frobInner_def, Matrix.frobeniusBilin_apply]

lemma frobInner_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  rw [frobInner_def, Matrix.frobeniusBilin_eq_trace_transpose_mul]

lemma frobInner_symm {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) :
    frobInner A B = frobInner B A := by
  rw [frobInner_def, frobInner_def, Matrix.frobeniusBilin_symm]

lemma frobInner_self_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma frobNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A = Real.sqrt (frobInner A A) := by
  unfold frobNorm; rfl

lemma frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobNorm A := by
  rw [frobNorm_def]; exact Real.sqrt_nonneg _

lemma frobNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A ^ 2 = frobInner A A := by
  rw [frobNorm_def]; exact Real.sq_sqrt (frobInner_self_nonneg A)

lemma frobNorm_sq_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A ^ 2 = ∑ i : ι, ∑ j : κ, A i j ^ 2 := by
  rw [frobNorm_sq, frobInner_eq_sum]
  simp [sq]

lemma frobNorm_eq_frobenius_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNorm A = @Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  have hnonneg :
      0 ≤ @Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
    let _ := Matrix.frobeniusNormedAddCommGroup (m := ι) (n := κ) (α := ℝ)
    exact norm_nonneg A
  have hsq :
      @Norm.norm (Matrix ι κ ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A ^ 2 =
        frobInner A A := by
    rw [frobInner_def]
    exact (Matrix.frobeniusBilin_self_eq_norm_sq A).symm
  rw [frobNorm_def, ← hsq, Real.sqrt_sq hnonneg]

lemma specNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    specNorm A = @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  unfold specNorm; rfl

lemma specNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) :
    0 ≤ specNorm A := by
  rw [specNorm_def]
  let _ := Matrix.instL2OpNormedAddCommGroup (m := ι) (n := κ) (𝕜 := ℝ)
  exact norm_nonneg A

lemma vecL2Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Norm v = Real.sqrt (∑ i : ι, (v i) ^ 2) := by
  unfold vecL2Norm; rfl

lemma vecL2Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ vecL2Norm v := by
  rw [vecL2Norm_def]; exact Real.sqrt_nonneg _

lemma vecL2Norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Norm v ^ 2 = ∑ i : ι, (v i) ^ 2 := by
  rw [vecL2Norm_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 2. Patch Extraction, Lifting Operator `G`, and Sampling Basis `B_ω` -/

/-- Group-`k` patch submatrix $\bmH(\z)\big|_{\bOm_k} \in \mathbb{R}^{n^2 \times N_p}$ with entry
`(i, j)` equal to `z (φ k i j)`. -/
def patchGroupMatrix {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N) (k : Fin K) :
    Matrix (PatchCoord n) (Fin N_p) ℝ :=
  fun i j ↦ z (φ k i j)

@[simp]
lemma patchGroupMatrix_apply {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N)
    (k : Fin K) (i : PatchCoord n) (j : Fin N_p) :
    patchGroupMatrix φ z k i j = z (φ k i j) := by
  unfold patchGroupMatrix; rfl

/-- Block-diagonal lifting operator $\bmG(\z) = \bdiag(\bmH(\z)\big|_{\bOm_1}, \dots,
\bmH(\z)\big|_{\bOm_K})$. -/
def liftBlockDiag {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N) :
    LiftedMatrix K n N_p :=
  fun p q ↦ if p.1 = q.1 then patchGroupMatrix φ z p.1 p.2 q.2 else 0

@[simp]
lemma liftBlockDiag_apply {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N)
    (k₁ : Fin K) (i : PatchCoord n) (k₂ : Fin K) (j : Fin N_p) :
    liftBlockDiag φ z (k₁, i) (k₂, j) = if k₁ = k₂ then z (φ k₁ i j) else 0 := by
  unfold liftBlockDiag; rfl

/-- Pixel occurrence count $c_{\oom} = \sum_{k=1}^K \|\bmH(\e_{\oom})\big|_{\bOm_k}\|_0$,
counting how many times pixel `ω` appears across all `K` patch groups. -/
def pixelOccurrence {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) : ℕ :=
  (Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦ φ t.1 t.2.1 t.2.2 = ω).card

lemma pixelOccurrence_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) :
    pixelOccurrence φ ω =
      (Finset.univ.filter fun t : Fin K × PatchCoord n × Fin N_p ↦ φ t.1 t.2.1 t.2.2 = ω).card := by
  unfold pixelOccurrence; rfl

/-- Normalized sampling basis matrix $\B_{\oom} = c_{\oom}^{-1/2} \bmG(\e_{\oom})$. -/
def samplingBasis {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) :
    LiftedMatrix K n N_p :=
  (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ • liftBlockDiag φ (Pi.single ω 1)

@[simp]
lemma samplingBasis_apply {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N)
    (k₁ : Fin K) (i : PatchCoord n) (k₂ : Fin K) (j : Fin N_p) :
    samplingBasis φ ω (k₁, i) (k₂, j) =
      if k₁ = k₂ ∧ φ k₁ i j = ω then (Real.sqrt (pixelOccurrence φ ω : ℝ))⁻¹ else 0 := by
  classical
  unfold samplingBasis
  by_cases hk : k₁ = k₂
  · simp [liftBlockDiag_apply, hk, Pi.single_apply]
  · simp [liftBlockDiag_apply, hk]

/-- Spectral norm $b_{\oom} = \|\B_{\oom}\|$ of the `ω`-th sampling basis matrix. -/
def basisOpNorm {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) : ℝ :=
  specNorm (samplingBasis φ ω)

lemma basisOpNorm_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N) :
    basisOpNorm φ ω = specNorm (samplingBasis φ ω) := by
  unfold basisOpNorm; rfl

/-! ### 3. Sampling Operators `B`, `B_Λ`, `B'_Λ`, `B^⊥` and Weighted Norms -/

/-- Rank-one basis projection $\bmB_{\oom}(\M) = \langle \M, \B_{\oom} \rangle \B_{\oom}$. -/
def singleSampleOpB {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N)
    (M : LiftedMatrix K n N_p) : LiftedMatrix K n N_p :=
  frobInner M (samplingBasis φ ω) • samplingBasis φ ω

/-- Orthogonal projector $\bmB(\M) = \sum_{\oom \in \bOm} \langle \M, \B_{\oom} \rangle \B_{\oom}$
onto $\range(\bmG)$. -/
def projB {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    LiftedMatrix K n N_p :=
  ∑ ω : Pixel N, singleSampleOpB φ ω M

/-- Orthogonal complement projector $\bmB^{\perp}(\M) = \M - \bmB(\M)$ onto
$\range(\bmG)^{\perp}$. -/
def projBCompl {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    LiftedMatrix K n N_p :=
  M - projB φ M

/-- Sampled operator $\bmB_{\La}(\M) = \sum_{i=1}^m \langle \M, \B_{\k_i} \rangle \B_{\k_i}$
summing over all `m` i.i.d. draws (with multiplicity). -/
def sampleOpB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (M : LiftedMatrix K n N_p) : LiftedMatrix K n N_p :=
  ∑ i : Fin m, singleSampleOpB φ (Λ i) M

/-- Distinct-support sampling projector $\bmB_{\La}'(\M) = \sum_{\oom \in \text{range}(\La)}
\langle \M, \B_{\oom} \rangle \B_{\oom}$. -/
def distinctSampleOpB {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (M : LiftedMatrix K n N_p) : LiftedMatrix K n N_p :=
  by classical exact ∑ ω ∈ Finset.univ.image Λ, singleSampleOpB φ ω M

/-- Weighted $\ell_2$ norm $\bnorm{\M} = \left(\sum_{\oom \in \bOm} b_{\oom}^2
|\langle \M, \B_{\oom} \rangle|^2\right)^{1/2}$. -/
def bTwoNorm {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) : ℝ :=
  Real.sqrt (∑ ω : Pixel N, (basisOpNorm φ ω) ^ 2 * (frobInner M (samplingBasis φ ω)) ^ 2)

/-- Weighted $\ell_{\infty}$ norm $\binfnorm{\M} = \max_{\oom \in \bOm} b_{\oom}
|\langle \M, \B_{\oom} \rangle|$. -/
def bInfNorm {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ω : Pixel N ↦
    basisOpNorm φ ω * |frobInner M (samplingBasis φ ω)|

lemma singleSampleOpB_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (ω : Pixel N)
    (M : LiftedMatrix K n N_p) :
    singleSampleOpB φ ω M = frobInner M (samplingBasis φ ω) • samplingBasis φ ω := by
  unfold singleSampleOpB; rfl

lemma projB_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    projB φ M = ∑ ω : Pixel N, singleSampleOpB φ ω M := by
  unfold projB; rfl

lemma projBCompl_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    projBCompl φ M = M - projB φ M := by
  unfold projBCompl; rfl

lemma sampleOpB_def {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (M : LiftedMatrix K n N_p) :
    sampleOpB φ Λ M = ∑ i : Fin m, singleSampleOpB φ (Λ i) M := by
  unfold sampleOpB; rfl

lemma distinctSampleOpB_def {N K n N_p m : ℕ} [DecidableEq (Pixel N)]
    (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N) (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ M = ∑ ω ∈ Finset.univ.image Λ, singleSampleOpB φ ω M := by
  unfold distinctSampleOpB
  exact Finset.sum_congr (by ext; simp) (fun _ _ ↦ rfl)

lemma bTwoNorm_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    bTwoNorm φ M =
      Real.sqrt (∑ ω : Pixel N, (basisOpNorm φ ω) ^ 2 * (frobInner M (samplingBasis φ ω)) ^ 2) := by
  unfold bTwoNorm; rfl

lemma bTwoNorm_nonneg {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    0 ≤ bTwoNorm φ M := by
  rw [bTwoNorm_def]; exact Real.sqrt_nonneg _

lemma bTwoNorm_sq {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p) :
    bTwoNorm φ M ^ 2 =
      ∑ ω : Pixel N, (basisOpNorm φ ω) ^ 2 * (frobInner M (samplingBasis φ ω)) ^ 2 := by
  rw [bTwoNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma bInfNorm_def {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    bInfNorm φ M = Finset.univ.sup' Finset.univ_nonempty fun ω : Pixel N ↦
      basisOpNorm φ ω * |frobInner M (samplingBasis φ ω)| := by
  unfold bInfNorm; rfl

lemma bInfNorm_nonneg {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) :
    0 ≤ bInfNorm φ M := by
  rw [bInfNorm_def]
  have h0 : (0 : Pixel N) ∈ (Finset.univ : Finset (Pixel N)) := Finset.mem_univ _
  exact le_trans (mul_nonneg (specNorm_nonneg _) (abs_nonneg _))
    (Finset.le_sup' (f := fun ω : Pixel N ↦
      basisOpNorm φ ω * |frobInner M (samplingBasis φ ω)|) h0)

lemma le_bInfNorm {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (M : LiftedMatrix K n N_p)
    (ω : Pixel N) :
    basisOpNorm φ ω * |frobInner M (samplingBasis φ ω)| ≤ bInfNorm φ M := by
  rw [bInfNorm_def]
  exact Finset.le_sup' (f := fun α : Pixel N ↦
    basisOpNorm φ α * |frobInner M (samplingBasis φ α)|) (Finset.mem_univ ω)

/-! ### 4. Block-Diagonal Compact SVD and Tangent Space Projection `P_T` -/

/-- Block-diagonal compact SVD data `H* = U Σ Vᵀ` with `H_k(z*) = U_k Σ_k V_kᵀ` for each group
`k : Fin K` of rank `r_k k`. -/
structure BlockCompactSVD {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z_star : Image N)
    (r_k : Fin K → ℕ) where
  /-- Left singular vector matrix `U_k ∈ ℝ^{n^2 × r_k}` for group `k`. -/
  U_k : (k : Fin K) → Matrix (PatchCoord n) (Fin (r_k k)) ℝ
  /-- Right singular vector matrix `V_k ∈ ℝ^{N_p × r_k}` for group `k`. -/
  V_k : (k : Fin K) → Matrix (Fin N_p) (Fin (r_k k)) ℝ
  /-- Positive singular values `σ_k : Fin (r_k k) → ℝ` for group `k`. -/
  σ_k : (k : Fin K) → Fin (r_k k) → ℝ
  /-- Left singular columns are orthonormal: `U_kᵀ * U_k = 1`. -/
  U_orthonormal : ∀ k : Fin K, (U_k k)ᵀ * U_k k = 1
  /-- Right singular columns are orthonormal: `V_kᵀ * V_k = 1`. -/
  V_orthonormal : ∀ k : Fin K, (V_k k)ᵀ * V_k k = 1
  /-- All singular values in the compact SVD are strictly positive. -/
  σ_pos : ∀ (k : Fin K) (s : Fin (r_k k)), 0 < σ_k k s
  /-- Compact SVD factorization `H_k(z*) = U_k * diagonal σ_k * V_kᵀ` for each group `k`. -/
  svd_eq : ∀ k : Fin K,
    patchGroupMatrix φ z_star k = U_k k * Matrix.diagonal (σ_k k) * (V_k k)ᵀ

/-- Total rank `r = ∑_{k=1}^K r_k` of the lifted block-diagonal matrix `H*`. -/
def totalRank {K : ℕ} (r_k : Fin K → ℕ) : ℕ :=
  ∑ k : Fin K, r_k k

lemma totalRank_def {K : ℕ} (r_k : Fin K → ℕ) :
    totalRank r_k = ∑ k : Fin K, r_k k := by
  unfold totalRank; rfl

/-- Block-diagonal left singular vector matrix `U = bdiag(U_1, ..., U_K)`. -/
def BlockCompactSVD.U {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    Matrix (LiftedRow K n) (Σ k : Fin K, Fin (r_k k)) ℝ :=
  fun p q ↦ if h : p.1 = q.1 then S.U_k p.1 p.2 (h ▸ q.2) else 0

@[simp]
lemma BlockCompactSVD.U_apply {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (p : LiftedRow K n) (q : Σ k : Fin K, Fin (r_k k)) :
    S.U p q = if h : p.1 = q.1 then S.U_k p.1 p.2 (h ▸ q.2) else 0 := by
  unfold BlockCompactSVD.U; rfl

/-- Block-diagonal right singular vector matrix `V = bdiag(V_1, ..., V_K)`. -/
def BlockCompactSVD.V {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) :
    Matrix (LiftedCol K N_p) (Σ k : Fin K, Fin (r_k k)) ℝ :=
  fun p q ↦ if h : p.1 = q.1 then S.V_k p.1 p.2 (h ▸ q.2) else 0

@[simp]
lemma BlockCompactSVD.V_apply {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (p : LiftedCol K N_p) (q : Σ k : Fin K, Fin (r_k k)) :
    S.V p q = if h : p.1 = q.1 then S.V_k p.1 p.2 (h ▸ q.2) else 0 := by
  unfold BlockCompactSVD.V; rfl

/-- Orthogonal projection $\calP_{\TT}(\M) = \U \U^T \M + \M \V \V^T - \U \U^T \M \V \V^T$ onto
the low-rank tangent space $\TT$ at $\H^*$. -/
def tangentProj {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (M : LiftedMatrix K n N_p) :
    LiftedMatrix K n N_p :=
  S.U * S.Uᵀ * M + M * S.V * S.Vᵀ - S.U * S.Uᵀ * M * S.V * S.Vᵀ

/-- Orthogonal projection $\calP_{\TT}^{\perp}(\M) = \M - \calP_{\TT}(\M)$ onto $\TT^{\perp}$. -/
def tangentProjCompl {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (M : LiftedMatrix K n N_p) :
    LiftedMatrix K n N_p :=
  M - tangentProj S M

lemma tangentProj_def {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (M : LiftedMatrix K n N_p) :
    tangentProj S M = S.U * S.Uᵀ * M + M * S.V * S.Vᵀ - S.U * S.Uᵀ * M * S.V * S.Vᵀ := by
  unfold tangentProj; rfl

lemma tangentProjCompl_def {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (M : LiftedMatrix K n N_p) :
    tangentProjCompl S M = M - tangentProj S M := by
  unfold tangentProjCompl; rfl

/-! ### 5. Standing Assumptions (Assumption 2.1) and Optimization Formulations -/

/-- Standing structural and incoherence assumptions on the ground-truth image `z_star`, patch map
`φ`, and block-diagonal compact SVD `S` (Assumption 2.1, `template.tex:341-368`). -/
structure PatchInpaintingAssumptions {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z_star : Image N)
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (M ν : ℝ) : Prop where
  /-- (a) Each group patch matrix has rank `r_k k < min(n^2, N_p)`. -/
  rank_eq : ∀ k : Fin K, (patchGroupMatrix φ z_star k).rank = r_k k
  rank_lt : ∀ k : Fin K, r_k k < min (n ^ 2) N_p
  /-- (b) Each pixel appears at most 4 times in any row or column of any group patch matrix. -/
  row_sparsity : ∀ (ω : Pixel N) (k : Fin K) (i : PatchCoord n),
    (Finset.univ.filter fun j : Fin N_p ↦ φ k i j = ω).card ≤ 4
  col_sparsity : ∀ (ω : Pixel N) (k : Fin K) (j : Fin N_p),
    (Finset.univ.filter fun i : PatchCoord n ↦ φ k i j = ω).card ≤ 4
  /-- (c) Pixel occurrences across `[N]^2` are positive and balanced within factor `M > 0`. -/
  M_pos : 0 < M
  occurrence_pos : ∀ ω : Pixel N, 0 < pixelOccurrence φ ω
  occurrence_ratio : ∀ ω₁ ω₂ : Pixel N,
    (pixelOccurrence φ ω₁ : ℝ) ≤ M * (pixelOccurrence φ ω₂ : ℝ)
  /-- (d) Incoherence constant `ν > 0` bounds the row energy of `U` and `V`. -/
  ν_pos : 0 < ν
  incoh_U : ∀ p : LiftedRow K n,
    ((K * n ^ 2 : ℝ) / (totalRank r_k : ℝ)) * (∑ q, (S.U p q) ^ 2) ≤ ν
  incoh_V : ∀ p : LiftedCol K N_p,
    ((K * N_p : ℝ) / (totalRank r_k : ℝ)) * (∑ q, (S.V p q) ^ 2) ≤ ν

/-- Sum of nuclear norms $\sum_{k=1}^K \|\bmH(\z)\big|_{\bOm_k}\|_*$ (objective of (2.8)/(2.9)). -/
def patchNuclearNormSum {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N) : ℝ :=
  ∑ k : Fin K, Matrix.nuclearNorm (patchGroupMatrix φ z k)

lemma patchNuclearNormSum_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (z : Image N) :
    patchNuclearNormSum φ z = ∑ k : Fin K, Matrix.nuclearNorm (patchGroupMatrix φ z k) := by
  unfold patchNuclearNormSum; rfl

/-- Vector of `m` observed pixel values `(z(k_1), ..., z(k_m))` along sample sequence `Λ`. -/
def obsVec {N m : ℕ} (Λ : Fin m → Pixel N) (z : Image N) : Fin m → ℝ :=
  fun i ↦ z (Λ i)

@[simp]
lemma obsVec_apply {N m : ℕ} (Λ : Fin m → Pixel N) (z : Image N) (i : Fin m) :
    obsVec Λ z i = z (Λ i) := by
  unfold obsVec; rfl

/-- `z_star` is the unique solution to the noise-free patch nuclear norm minimization problem
(2.8) (`prob:noisefree`). -/
def IsUniqueNoisefreeSolution {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (z_star : Image N) : Prop :=
  ∀ z : Image N, obsVec Λ z = obsVec Λ z_star → z ≠ z_star →
    patchNuclearNormSum φ z_star < patchNuclearNormSum φ z

lemma isUniqueNoisefreeSolution_iff {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (z_star : Image N) :
    IsUniqueNoisefreeSolution φ Λ z_star ↔
      ∀ z : Image N, obsVec Λ z = obsVec Λ z_star → z ≠ z_star →
        patchNuclearNormSum φ z_star < patchNuclearNormSum φ z := by
  unfold IsUniqueNoisefreeSolution; rfl

/-- `z` is a solution to the noisy patch nuclear norm minimization problem (2.9) (`prob:noise`)
with observed data `y : Fin m → ℝ` and noise bound `δ ≥ 0`. -/
def IsNoisySolution {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (y : Fin m → ℝ) (δ : ℝ) (z : Image N) : Prop :=
  vecL2Norm (fun i ↦ obsVec Λ z i - y i) ≤ Real.sqrt (m : ℝ) * δ ∧
    ∀ w : Image N, vecL2Norm (fun i ↦ obsVec Λ w i - y i) ≤ Real.sqrt (m : ℝ) * δ →
      patchNuclearNormSum φ z ≤ patchNuclearNormSum φ w

lemma isNoisySolution_iff {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (y : Fin m → ℝ) (δ : ℝ) (z : Image N) :
    IsNoisySolution φ Λ y δ z ↔
      vecL2Norm (fun i ↦ obsVec Λ z i - y i) ≤ Real.sqrt (m : ℝ) * δ ∧
        ∀ w : Image N, vecL2Norm (fun i ↦ obsVec Λ w i - y i) ≤ Real.sqrt (m : ℝ) * δ →
          patchNuclearNormSum φ z ≤ patchNuclearNormSum φ w := by
  unfold IsNoisySolution; rfl

/-- `H_star` is the unique solution to the lifted nuclear norm minimization problem (3.11)
(`prob:nuclear_norm_lifted`). -/
def IsUniqueLiftedSolution {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (H_star : LiftedMatrix K n N_p) : Prop :=
  ∀ H : LiftedMatrix K n N_p, projBCompl φ H = 0 →
    sampleOpB φ Λ H = sampleOpB φ Λ H_star → H ≠ H_star →
      Matrix.nuclearNorm H_star < Matrix.nuclearNorm H

lemma isUniqueLiftedSolution_iff {N K n N_p m : ℕ} (φ : PatchMap N K n N_p) (Λ : Fin m → Pixel N)
    (H_star : LiftedMatrix K n N_p) :
    IsUniqueLiftedSolution φ Λ H_star ↔
      ∀ H : LiftedMatrix K n N_p, projBCompl φ H = 0 →
        sampleOpB φ Λ H = sampleOpB φ Λ H_star → H ≠ H_star →
          Matrix.nuclearNorm H_star < Matrix.nuclearNorm H := by
  unfold IsUniqueLiftedSolution; rfl

end

end

end Papers.arxiv_2309_01328
