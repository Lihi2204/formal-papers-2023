module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Lie.RestrictScalars

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Preliminaries and Simply Connected Complex Almost Abelian Lie Groups

Formalization in Lean with standard axioms of the algebraic and Lie-theoretic preliminaries on
finitely supported $\mathbb{N}$-graded multiplicity functions, Jordan normal matrices, complex
almost Abelian Lie algebras, matrix exponentials $e^{t J(\aleph)}$, and the simply connected
complex Lie groups $\mathbb{C}^d \rtimes_{e^{\cdot J(\aleph)}} \mathbb{C}$.

## Main declarations

* `Papers.«arxiv-2308.09203».MultFunc`, `Papers.«arxiv-2308.09203».multSupport`,
  `Papers.«arxiv-2308.09203».multPolySupport`, `Papers.«arxiv-2308.09203».multDim`,
  `Papers.«arxiv-2308.09203».jordanMatrix`, `Papers.«arxiv-2308.09203».trace_jordanMatrix`,
  `Papers.«arxiv-2308.09203».trace_smul_jordanMatrix`,
  `Papers.«arxiv-2308.09203».trace_map_re_smul_jordanMatrix`,
  `Papers.«arxiv-2308.09203».re_trace_smul_jordanMatrix`,
  `Papers.«arxiv-2308.09203».IsAlmostAbelianMult`.
* `Papers.«arxiv-2308.09203».IsComplexAlmostAbelianLieAlgebra`,
  `Papers.«arxiv-2308.09203».AlmostAbelianLieAlg`,
  `Papers.«arxiv-2308.09203».isLieAbelian_almostAbelianLieAlg_iff`,
  `Papers.«arxiv-2308.09203».isComplexAlmostAbelianLieAlgebra_almostAbelianLieAlg_iff`,
  `Papers.«arxiv-2308.09203».mem_center_almostAbelianLieAlg_iff`.
* `Papers.«arxiv-2308.09203».expJ`, `Papers.«arxiv-2308.09203».det_expJ`,
  `Papers.«arxiv-2308.09203».isUnit_det_expJ`, `Papers.«arxiv-2308.09203».isUnit_expJ`,
  `Papers.«arxiv-2308.09203».expJ_inv`, `Papers.«arxiv-2308.09203».hasDerivAt_expJ`,
  `Papers.«arxiv-2308.09203».hasDerivAt_expJ_mulVec`,
  `Papers.«arxiv-2308.09203».contDiff_expJ_complex`,
  `Papers.«arxiv-2308.09203».expJ_mulVec_of_mem_ker`.
* `Papers.«arxiv-2308.09203».SimpConnAlmostAbelian`,
  `Papers.«arxiv-2308.09203».SimpConnAlmostAbelian.hasMFDerivAt_mul_left_complex`,
  `Papers.«arxiv-2308.09203».SimpConnAlmostAbelian.hasMFDerivAt_mul_left_real`,
  `Papers.«arxiv-2308.09203».SimpConnAlmostAbelian.hasMFDerivAt_mul_right_complex`,
  `Papers.«arxiv-2308.09203».SimpConnAlmostAbelian.hasMFDerivAt_mul_right_real`.

## Source correspondence

Corresponds to `arXiv:2308.09203v1`, Section 1 (lines 171–183) and Section 2 (`\label{B2}`,
lines 185–225):
* Multiplicity functions, Jordan matrix $J(\aleph)$, and complex almost Abelian Lie algebras
  $\mathfrak{g} = \mathbf{V} \rtimes_{\mathrm{ad}_{e_0}} \mathbb{C} e_0$ (lines 171–201).
* Proposition 2.1 (`\label{SimpConnRep}`, lines 203–225): simply connected complex Lie group
  $G = \mathbb{C}^d \rtimes_{e^{\cdot J(\aleph)}} \mathbb{C}$ together with its complex and real
  analytic Lie group structures and left/right translation differentials.

## Formalization notes

None.
-/

public section

open Bundle Function Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Polynomial Topology

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 1. Multiplicity functions and Jordan normal matrices -/

/-- Finitely supported $\mathbb{N}$-graded multiplicity function $\aleph : \mathbb{C} \times
\mathbb{N} \to_0 \mathbb{N}$ indexing Jordan blocks $(X - \mu, n)$ with finite multiplicity. -/
abbrev MultFunc : Type := (ℂ × ℕ) →₀ ℕ

/-- Eigenvalue support $\{\mu \in \mathbb{C} \mid \exists n \in \mathbb{N},\, \aleph(\mu, n) \neq
0\}$ of a finitely supported multiplicity function $\aleph$. -/
def multSupport (ℵ : MultFunc) : Finset ℂ :=
  ℵ.support.image Prod.fst

/-- Definitional unfolding of `multSupport`. -/
theorem multSupport_def (ℵ : MultFunc) : multSupport ℵ = ℵ.support.image Prod.fst := by
  rfl

/-- Membership characterization for `multSupport`. -/
@[simp, grind =]
theorem mem_multSupport_iff {ℵ : MultFunc} {μ : ℂ} :
    μ ∈ multSupport ℵ ↔ ∃ n : ℕ, ℵ (μ, n) ≠ 0 := by
  simp [multSupport, Prod.exists]

/-- Polynomial support $\{X - \mu \in \mathbb{C}[X] \mid \exists n \in \mathbb{N},\,
\aleph(\mu, n) \neq 0\}$ of $\aleph$ inside $\mathbb{C}[X]$. -/
def multPolySupport (ℵ : MultFunc) : Finset ℂ[X] :=
  (multSupport ℵ).image (fun μ : ℂ ↦ Polynomial.X - Polynomial.C μ)

/-- Definitional unfolding of `multPolySupport`. -/
theorem multPolySupport_def (ℵ : MultFunc) :
    multPolySupport ℵ = (multSupport ℵ).image (fun μ : ℂ ↦ Polynomial.X - Polynomial.C μ) := by
  rfl

/-- Membership characterization for `multPolySupport`. -/
@[simp, grind =]
theorem mem_multPolySupport_iff {ℵ : MultFunc} {p : ℂ[X]} :
    p ∈ multPolySupport ℵ ↔
      ∃ μ : ℂ, (∃ n : ℕ, ℵ (μ, n) ≠ 0) ∧ Polynomial.X - Polynomial.C μ = p := by
  simp [multPolySupport]

/-- Complex dimension $d = \sum_{(\mu, n)} \aleph(\mu, n) \cdot n$ of the horizontal vector space
$\mathbf{V} = \mathbb{C}^d$ associated to $\aleph$. -/
def multDim (ℵ : MultFunc) : ℕ :=
  ℵ.sum fun p m ↦ m * p.2

/-- Definitional unfolding of `multDim`. -/
theorem multDim_def (ℵ : MultFunc) : multDim ℵ = ℵ.sum fun p m ↦ m * p.2 := by
  rfl

/-- The zero multiplicity function has horizontal dimension `0`. -/
@[simp, grind =]
theorem multDim_zero : multDim 0 = 0 := by
  simp [multDim]

/-- A single-pair multiplicity function `Finsupp.single (μ, n) m` has horizontal dimension `m * n`.
-/
@[simp, grind =]
theorem multDim_single (μ : ℂ) (n m : ℕ) :
    multDim (Finsupp.single (μ, n) m) = m * n := by
  simp [multDim]

private def blockCount (ℵ : MultFunc) : ℕ :=
  ∑ x : ℵ.support, ℵ x.1

private def blockEquiv (ℵ : MultFunc) :
    (Σ x : ℵ.support, Fin (ℵ x.1)) ≃ Fin (blockCount ℵ) :=
  (Finite.equivFin (Σ x : ℵ.support, Fin (ℵ x.1))).trans <|
    finCongr <| by
      simp [blockCount, Fintype.card_sigma]

private theorem sum_blockSize (ℵ : MultFunc) :
    ∑ i : Fin (blockCount ℵ), ((blockEquiv ℵ).symm i).1.1.2 = multDim ℵ := by
  rw [(blockEquiv ℵ).symm.sum_comp (fun s : Σ x : ℵ.support, Fin (ℵ x.1) ↦ s.1.1.2)]
  rw [Fintype.sum_sigma]
  simp only [Finset.univ_eq_attach, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [Finset.sum_attach ℵ.support (fun p : ℂ × ℕ ↦ ℵ p * p.2)]
  rfl

/-- The Jordan normal matrix $J(\aleph) \in M_{d \times d}(\mathbb{C})$ built as the direct sum of
$\aleph(\mu, n)$ copies of the $n \times n$ upper Jordan block $J(X - \mu, n)$ over all $(\mu, n)$
in the support of $\aleph$. -/
def jordanMatrix (ℵ : MultFunc) : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ :=
  Matrix.jordanNormalMatrix
    (fun i : Fin (blockCount ℵ) ↦ ((blockEquiv ℵ).symm i).1.1.2)
    (fun i : Fin (blockCount ℵ) ↦ ((blockEquiv ℵ).symm i).1.1.1)
    (sum_blockSize ℵ)

/-- Every Jordan matrix `jordanMatrix ℵ` is upper triangular. -/
theorem isUpperTriangular_jordanMatrix (ℵ : MultFunc) : (jordanMatrix ℵ).IsUpperTriangular :=
  Matrix.isUpperTriangular_jordanNormalMatrix _ _ _

/-- The Jordan matrix of the zero multiplicity function is `0`. -/
@[simp]
theorem jordanMatrix_zero : jordanMatrix 0 = 0 := by
  ext i j
  exact Fin.elim0 (Fin.cast multDim_zero i)

/-- Single-block reduction: for `ℵ = Finsupp.single (μ, n) 1`, `jordanMatrix ℵ` coincides with
`Matrix.upperJordanBlock n μ` reindexed along the canonical `finCongr` equivalence
`Fin n ≃ Fin (multDim (Finsupp.single (μ, n) 1))`. -/
theorem jordanMatrix_single_one (μ : ℂ) (n : ℕ) :
    let hdim : n = multDim (Finsupp.single (μ, n) 1) := by simp
    jordanMatrix (Finsupp.single (μ, n) 1) =
      (Matrix.upperJordanBlock n μ).reindex (finCongr hdim) (finCongr hdim) := by
  intro hdim
  let ℵ : MultFunc := Finsupp.single (μ, n) 1
  have hbc : blockCount ℵ = 1 := by
    rw [blockCount, Finset.univ_eq_attach, Finset.sum_attach ℵ.support ℵ]
    change ℵ.sum (fun _ m ↦ m) = 1
    simp [ℵ]
  let e1 : Fin 1 ≃ Fin (blockCount ℵ) := finCongr hbc.symm
  let r' : Fin 1 → ℕ := fun i ↦ ((blockEquiv ℵ).symm (e1 i)).1.1.2
  let μ' : Fin 1 → ℂ := fun i ↦ ((blockEquiv ℵ).symm (e1 i)).1.1.1
  have hpair : ((blockEquiv ℵ).symm (e1 0)).1.1 = (μ, n) := by
    have hmem := ((blockEquiv ℵ).symm (e1 0)).1.2
    simpa [ℵ] using hmem
  have hμ0 : μ' 0 = μ := congrArg Prod.fst hpair
  have hsum1 : ∑ i : Fin 1, r' i = multDim ℵ := by
    rw [e1.sum_comp (fun j ↦ ((blockEquiv ℵ).symm j).1.1.2)]
    exact sum_blockSize ℵ
  have hj : jordanMatrix ℵ = Matrix.jordanNormalMatrix r' μ' hsum1 := by
    let r : Fin (blockCount ℵ) → ℕ := fun j ↦ ((blockEquiv ℵ).symm j).1.1.2
    let μf : Fin (blockCount ℵ) → ℂ := fun j ↦ ((blockEquiv ℵ).symm j).1.1.1
    let σ₂ : (Σ k : Fin 1, Fin (r' k)) ≃ Fin (multDim ℵ) :=
      finSigmaFinEquiv.trans (finCongr hsum1)
    have hcast : ∀ idx : Fin (r' 0),
        σ₂ ⟨0, idx⟩ = Fin.cast (sum_blockSize ℵ)
          (finSigmaFinEquiv (⟨e1 0, idx⟩ : Σ j : Fin (blockCount ℵ), Fin (r j))) := by
      intro idx
      apply Fin.ext
      simp [σ₂, e1, finSigmaFinEquiv_apply]
    ext a b
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := σ₂.surjective a
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := σ₂.surjective b
    have hk₁ : k₁ = 0 := Subsingleton.elim k₁ 0
    have hk₂ : k₂ = 0 := Subsingleton.elim k₂ 0
    subst hk₁ hk₂
    have hR : Matrix.jordanNormalMatrix r' μ' hsum1 (σ₂ ⟨0, i₁⟩) (σ₂ ⟨0, i₂⟩) =
        Matrix.upperJordanBlock (r' 0) (μ' 0) i₁ i₂ :=
      Matrix.jordanNormalMatrix_apply_same r' μ' hsum1 0 i₁ i₂
    have hL : jordanMatrix ℵ (σ₂ ⟨0, i₁⟩) (σ₂ ⟨0, i₂⟩) =
        Matrix.upperJordanBlock (r' 0) (μ' 0) i₁ i₂ := by
      rw [jordanMatrix, hcast i₁, hcast i₂]
      exact Matrix.jordanNormalMatrix_apply_same r μf (sum_blockSize ℵ) (e1 0) i₁ i₂
    exact hL.trans hR.symm
  rw [hj, Matrix.jordanNormalMatrix_fin_one, hμ0]
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Matrix.upperJordanBlock_apply, Fin.ext_iff]

/-- Trace formula for `jordanMatrix ℵ`:
$\mathrm{tr}(J(\aleph)) = \sum_{(\mu, n)} \aleph(\mu, n) \cdot n \cdot \mu$. -/
theorem trace_jordanMatrix (ℵ : MultFunc) :
    (jordanMatrix ℵ).trace = ℵ.sum fun p m ↦ (m : ℂ) * (p.2 : ℂ) * p.1 := by
  let r : Fin (blockCount ℵ) → ℕ := fun i ↦ ((blockEquiv ℵ).symm i).1.1.2
  let μf : Fin (blockCount ℵ) → ℂ := fun i ↦ ((blockEquiv ℵ).symm i).1.1.1
  let σ : (Σ k : Fin (blockCount ℵ), Fin (r k)) ≃ Fin (multDim ℵ) :=
    finSigmaFinEquiv.trans (finCongr (sum_blockSize ℵ))
  change ∑ a : Fin (multDim ℵ), Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ) a a = _
  rw [← σ.sum_comp (fun a ↦ Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ) a a)]
  have hdiag : ∀ s : Σ k : Fin (blockCount ℵ), Fin (r k),
      Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ) (σ s) (σ s) = μf s.1 := by
    rintro ⟨k, idx⟩
    change Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ)
        (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k, idx⟩))
        (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k, idx⟩)) = μf k
    rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]
  simp_rw [hdiag]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ∑ k : Fin (blockCount ℵ),
      (((blockEquiv ℵ).symm k).1.1.2 : ℂ) * ((blockEquiv ℵ).symm k).1.1.1 = _
  rw [(blockEquiv ℵ).symm.sum_comp
    (fun s : Σ x : ℵ.support, Fin (ℵ x.1) ↦ (s.1.1.2 : ℂ) * s.1.1.1)]
  rw [Fintype.sum_sigma]
  simp only [Finset.univ_eq_attach, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_attach ℵ.support (fun p : ℂ × ℕ ↦ (ℵ p : ℂ) * ((p.2 : ℂ) * p.1))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- Trace of a complex scalar multiple of `jordanMatrix ℵ`. -/
theorem trace_smul_jordanMatrix (ℵ : MultFunc) (t : ℂ) :
    (t • jordanMatrix ℵ).trace = t * (jordanMatrix ℵ).trace := by
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Trace of the entrywise real part of `t • jordanMatrix ℵ` equals the real part of
`t * (jordanMatrix ℵ).trace`. -/
@[simp]
theorem trace_map_re_smul_jordanMatrix (ℵ : MultFunc) (t : ℂ) :
    ((t • jordanMatrix ℵ).map Complex.re).trace = (t * (jordanMatrix ℵ).trace).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    ← Complex.re_sum, ← Finset.mul_sum]

/-- Real part of the trace of `t • jordanMatrix ℵ`. -/
theorem re_trace_smul_jordanMatrix (ℵ : MultFunc) (t : ℂ) :
    (t • jordanMatrix ℵ).trace.re = (t * (jordanMatrix ℵ).trace).re := by
  rw [trace_smul_jordanMatrix]

/-- A multiplicity function $\aleph$ defines a non-Abelian (hence almost Abelian) Lie algebra when
its Jordan matrix $J(\aleph)$ is nonzero. -/
def IsAlmostAbelianMult (ℵ : MultFunc) : Prop :=
  jordanMatrix ℵ ≠ 0

/-- Definitional unfolding of `IsAlmostAbelianMult`. -/
theorem isAlmostAbelianMult_def (ℵ : MultFunc) :
    IsAlmostAbelianMult ℵ ↔ jordanMatrix ℵ ≠ 0 := by
  rfl

/-- Characterization of `IsAlmostAbelianMult` as `jordanMatrix ℵ ≠ 0`. -/
@[simp, grind =]
theorem isAlmostAbelianMult_iff {ℵ : MultFunc} :
    IsAlmostAbelianMult ℵ ↔ jordanMatrix ℵ ≠ 0 := by
  rfl

private theorem upperJordanBlock_ne_zero_iff (n : ℕ) (μ : ℂ) :
    Matrix.upperJordanBlock n μ ≠ 0 ↔ 1 ≤ n ∧ (μ ≠ 0 ∨ 2 ≤ n) := by
  constructor
  · intro hne
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hne (Matrix.ext fun i ↦ Fin.elim0 i)
    refine ⟨hn, ?_⟩
    by_contra h
    push Not at h
    obtain ⟨rfl, hn1⟩ := h
    have hn_eq : n = 1 := by omega
    subst hn_eq
    apply hne
    ext i j
    fin_cases i
    fin_cases j
    simp
  · rintro ⟨hn, hμ | hn2⟩ hzero
    · exact hμ (by simpa using congrFun (congrFun hzero ⟨0, hn⟩) ⟨0, hn⟩)
    · have h01 := congrFun (congrFun hzero ⟨0, by omega⟩) ⟨1, hn2⟩
      simp at h01

/-- Explicit block-support characterization of `IsAlmostAbelianMult`: $J(\aleph) \neq 0$ if and
only if $\aleph(\mu, n) \neq 0$ for some block size $n \ge 1$ with either $\mu \neq 0$ or
$n \ge 2$. -/
theorem isAlmostAbelianMult_iff_exists {ℵ : MultFunc} :
    IsAlmostAbelianMult ℵ ↔ ∃ μ : ℂ, ∃ n : ℕ, 1 ≤ n ∧ ℵ (μ, n) ≠ 0 ∧ (μ ≠ 0 ∨ 2 ≤ n) := by
  rw [isAlmostAbelianMult_iff]
  let r : Fin (blockCount ℵ) → ℕ := fun i ↦ ((blockEquiv ℵ).symm i).1.1.2
  let μf : Fin (blockCount ℵ) → ℂ := fun i ↦ ((blockEquiv ℵ).symm i).1.1.1
  let σ : (Σ k : Fin (blockCount ℵ), Fin (r k)) ≃ Fin (multDim ℵ) :=
    finSigmaFinEquiv.trans (finCongr (sum_blockSize ℵ))
  constructor
  · intro hne
    have hex : ∃ a b : Fin (multDim ℵ), jordanMatrix ℵ a b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext hall)
    obtain ⟨a, b, hab⟩ := hex
    obtain ⟨⟨k₁, i₁⟩, rfl⟩ := σ.surjective a
    obtain ⟨⟨k₂, i₂⟩, rfl⟩ := σ.surjective b
    by_cases hk : k₁ = k₂
    · subst hk
      change Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ)
          (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k₁, i₁⟩))
          (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k₁, i₂⟩)) ≠ 0 at hab
      rw [Matrix.jordanNormalMatrix_apply_same] at hab
      have hblk : Matrix.upperJordanBlock (r k₁) (μf k₁) ≠ 0 := by
        intro h0
        rw [h0] at hab
        exact hab rfl
      obtain ⟨hn, hcond⟩ := (upperJordanBlock_ne_zero_iff (r k₁) (μf k₁)).mp hblk
      have hmem := ((blockEquiv ℵ).symm k₁).1.2
      exact ⟨μf k₁, r k₁, hn, Finsupp.mem_support_iff.mp hmem, hcond⟩
    · change Matrix.jordanNormalMatrix r μf (sum_blockSize ℵ)
          (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k₁, i₁⟩))
          (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k₂, i₂⟩)) ≠ 0 at hab
      rw [Matrix.jordanNormalMatrix_apply_ne _ _ _ hk] at hab
      exact (hab rfl).elim
  · rintro ⟨μ, n, hn, hsupp, hcond⟩ hzero
    have hmem : (μ, n) ∈ ℵ.support := Finsupp.mem_support_iff.mpr hsupp
    have hpos : 0 < ℵ (μ, n) := Nat.pos_of_ne_zero hsupp
    let k : Fin (blockCount ℵ) := blockEquiv ℵ ⟨⟨(μ, n), hmem⟩, ⟨0, hpos⟩⟩
    have hk : (blockEquiv ℵ).symm k = ⟨⟨(μ, n), hmem⟩, ⟨0, hpos⟩⟩ :=
      (blockEquiv ℵ).symm_apply_apply _
    have hrk : r k = n := by simp [r, hk]
    have hμk : μf k = μ := by simp [μf, hk]
    have hblk_ne : Matrix.upperJordanBlock (r k) (μf k) ≠ 0 := by
      rw [hrk, hμk]
      exact (upperJordanBlock_ne_zero_iff n μ).mpr ⟨hn, hcond⟩
    apply hblk_ne
    ext i j
    have hij := congrFun (congrFun hzero
      (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k, i⟩)))
      (Fin.cast (sum_blockSize ℵ) (finSigmaFinEquiv ⟨k, j⟩))
    simpa [jordanMatrix, Matrix.jordanNormalMatrix_apply_same] using hij

/-! ### 2. Complex almost Abelian Lie algebras -/

/-- Intrinsic predicate for a complex almost Abelian Lie algebra: a non-Abelian complex Lie algebra
containing an Abelian Lie ideal of complex codimension `1`. -/
def IsComplexAlmostAbelianLieAlgebra (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] : Prop :=
  ¬ IsLieAbelian 𝔤 ∧
    ∃ I : LieIdeal ℂ 𝔤, IsLieAbelian I ∧ Module.finrank ℂ (𝔤 ⧸ I.toSubmodule) = 1

/-- Definitional unfolding of `IsComplexAlmostAbelianLieAlgebra`. -/
theorem isComplexAlmostAbelianLieAlgebra_def (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    IsComplexAlmostAbelianLieAlgebra 𝔤 ↔
      ¬ IsLieAbelian 𝔤 ∧
        ∃ I : LieIdeal ℂ 𝔤, IsLieAbelian I ∧ Module.finrank ℂ (𝔤 ⧸ I.toSubmodule) = 1 := by
  rfl

/-- Characterization of `IsComplexAlmostAbelianLieAlgebra`. -/
@[simp, grind =]
theorem isComplexAlmostAbelianLieAlgebra_iff {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] :
    IsComplexAlmostAbelianLieAlgebra 𝔤 ↔
      ¬ IsLieAbelian 𝔤 ∧
        ∃ I : LieIdeal ℂ 𝔤, IsLieAbelian I ∧ Module.finrank ℂ (𝔤 ⧸ I.toSubmodule) = 1 := by
  rfl

/-- Concrete model $\mathbf{V} \rtimes_{\mathrm{ad}_{e_0}} \mathbb{C} e_0$ of the complex almost
Abelian Lie algebra associated to a finitely supported multiplicity function $\aleph$, carried on
`(Fin (multDim ℵ) → ℂ) × ℂ`. -/
@[expose] def AlmostAbelianLieAlg (ℵ : MultFunc) : Type :=
  (Fin (multDim ℵ) → ℂ) × ℂ

namespace AlmostAbelianLieAlg

/-- Coordinate equivalence `AlmostAbelianLieAlg ℵ ≃ (Fin (multDim ℵ) → ℂ) × ℂ`. -/
@[expose] def toProd (ℵ : MultFunc) : AlmostAbelianLieAlg ℵ ≃ (Fin (multDim ℵ) → ℂ) × ℂ :=
  Equiv.refl _

/-- Construct an element of `AlmostAbelianLieAlg ℵ` from its horizontal and vertical parts. -/
@[expose] def ofProd {ℵ : MultFunc} (p : (Fin (multDim ℵ) → ℂ) × ℂ) : AlmostAbelianLieAlg ℵ :=
  (toProd ℵ).symm p

/-- Horizontal component $v \in \mathbb{C}^d$ of an element $(v, t)$ of `AlmostAbelianLieAlg ℵ`. -/
@[expose] def horiz {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) : Fin (multDim ℵ) → ℂ :=
  (toProd ℵ x).1

/-- Vertical component $t \in \mathbb{C}$ of an element $(v, t)$ of `AlmostAbelianLieAlg ℵ`. -/
@[expose] def vert {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) : ℂ :=
  (toProd ℵ x).2

/-- Distinguished vertical generator $e_0 = (0, 1)$ acting on $\mathbb{C}^d$ via $J(\aleph)$. -/
@[expose] def e0 (ℵ : MultFunc) : AlmostAbelianLieAlg ℵ :=
  ofProd (0, 1)

@[simp, grind =]
theorem horiz_ofProd {ℵ : MultFunc} (p : (Fin (multDim ℵ) → ℂ) × ℂ) :
    (ofProd p).horiz = p.1 := by
  rfl

@[simp, grind =]
theorem vert_ofProd {ℵ : MultFunc} (p : (Fin (multDim ℵ) → ℂ) × ℂ) :
    (ofProd p).vert = p.2 := by
  rfl

@[simp, grind =]
theorem toProd_ofProd {ℵ : MultFunc} (p : (Fin (multDim ℵ) → ℂ) × ℂ) :
    toProd ℵ (ofProd p) = p := by
  rfl

@[simp, grind =]
theorem ofProd_toProd {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) :
    ofProd (toProd ℵ x) = x := by
  rfl

/-- Extensionality for `AlmostAbelianLieAlg ℵ`. -/
@[ext]
theorem ext {ℵ : MultFunc} {x y : AlmostAbelianLieAlg ℵ}
    (hh : x.horiz = y.horiz) (hv : x.vert = y.vert) : x = y :=
  (toProd ℵ).injective (Prod.ext hh hv)

@[simp, grind =]
theorem ofProd_horiz_vert {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) :
    ofProd (x.horiz, x.vert) = x :=
  ext rfl rfl

@[simp]
theorem ofProd_inj {ℵ : MultFunc} {p q : (Fin (multDim ℵ) → ℂ) × ℂ} :
    ofProd (ℵ := ℵ) p = ofProd q ↔ p = q :=
  (toProd ℵ).symm.injective.eq_iff

@[simp]
theorem horiz_e0 (ℵ : MultFunc) : (e0 ℵ).horiz = 0 := by
  rfl

@[simp]
theorem vert_e0 (ℵ : MultFunc) : (e0 ℵ).vert = 1 := by
  rfl

/-- Additive group structure on `AlmostAbelianLieAlg ℵ`. -/
instance instAddCommGroup (ℵ : MultFunc) : AddCommGroup (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (AddCommGroup ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Complex vector space structure on `AlmostAbelianLieAlg ℵ`. -/
instance instModuleComplex (ℵ : MultFunc) : Module ℂ (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (Module ℂ ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Real vector space structure on `AlmostAbelianLieAlg ℵ`. -/
instance instModuleReal (ℵ : MultFunc) : Module ℝ (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (Module ℝ ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Scalar tower `ℝ → ℂ → AlmostAbelianLieAlg ℵ`. -/
instance instIsScalarTower (ℵ : MultFunc) :
    IsScalarTower ℝ ℂ (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (IsScalarTower ℝ ℂ ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `AlmostAbelianLieAlg ℵ` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalComplex (ℵ : MultFunc) :
    FiniteDimensional ℂ (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (FiniteDimensional ℂ ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `AlmostAbelianLieAlg ℵ` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalReal (ℵ : MultFunc) :
    FiniteDimensional ℝ (AlmostAbelianLieAlg ℵ) :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin (multDim ℵ) → ℂ) × ℂ))

@[simp] theorem horiz_zero (ℵ : MultFunc) : (0 : AlmostAbelianLieAlg ℵ).horiz = 0 := by rfl
@[simp] theorem vert_zero (ℵ : MultFunc) : (0 : AlmostAbelianLieAlg ℵ).vert = 0 := by rfl
@[simp] theorem ofProd_zero (ℵ : MultFunc) : ofProd (ℵ := ℵ) 0 = 0 := by rfl

@[simp]
theorem horiz_add {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    (x + y).horiz = x.horiz + y.horiz := by
  rfl

@[simp]
theorem vert_add {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    (x + y).vert = x.vert + y.vert := by
  rfl

@[simp]
theorem horiz_sub {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    (x - y).horiz = x.horiz - y.horiz := by
  rfl

@[simp]
theorem vert_sub {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    (x - y).vert = x.vert - y.vert := by
  rfl

@[simp]
theorem horiz_neg {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) :
    (-x).horiz = -x.horiz := by
  rfl

@[simp]
theorem vert_neg {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) :
    (-x).vert = -x.vert := by
  rfl

@[simp]
theorem horiz_smul {ℵ : MultFunc} (c : ℂ) (x : AlmostAbelianLieAlg ℵ) :
    (c • x).horiz = c • x.horiz := by
  rfl

@[simp]
theorem vert_smul {ℵ : MultFunc} (c : ℂ) (x : AlmostAbelianLieAlg ℵ) :
    (c • x).vert = c * x.vert := by
  rfl

@[simp]
theorem horiz_real_smul {ℵ : MultFunc} (r : ℝ) (x : AlmostAbelianLieAlg ℵ) :
    (r • x).horiz = r • x.horiz := by
  rfl

@[simp]
theorem vert_real_smul {ℵ : MultFunc} (r : ℝ) (x : AlmostAbelianLieAlg ℵ) :
    (r • x).vert = r • x.vert := by
  rfl

/-- Semidirect Lie bracket `⁅(v, t), (w, s)⁆ = (t • J(ℵ) *ᵥ w - s • J(ℵ) *ᵥ v, 0)` on
`AlmostAbelianLieAlg ℵ`. -/
instance instBracket (ℵ : MultFunc) :
    Bracket (AlmostAbelianLieAlg ℵ) (AlmostAbelianLieAlg ℵ) where
  bracket x y :=
    ofProd (x.vert • (jordanMatrix ℵ *ᵥ y.horiz) - y.vert • (jordanMatrix ℵ *ᵥ x.horiz), 0)

/-- Explicit formula for the Lie bracket on `AlmostAbelianLieAlg ℵ`. -/
theorem bracket_def {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    ⁅x, y⁆ =
      ofProd (x.vert • (jordanMatrix ℵ *ᵥ y.horiz) - y.vert • (jordanMatrix ℵ *ᵥ x.horiz), 0) := by
  rfl

@[simp, grind =]
theorem horiz_bracket {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    ⁅x, y⁆.horiz =
      x.vert • (jordanMatrix ℵ *ᵥ y.horiz) - y.vert • (jordanMatrix ℵ *ᵥ x.horiz) := by
  rfl

@[simp, grind =]
theorem vert_bracket {ℵ : MultFunc} (x y : AlmostAbelianLieAlg ℵ) :
    ⁅x, y⁆.vert = 0 := by
  rfl

/-- Action of the vertical generator $e_0 = (0, 1)$ on horizontal vectors:
`⁅e0 ℵ, ofProd (v, 0)⁆ = ofProd (jordanMatrix ℵ *ᵥ v, 0)`. -/
@[simp]
theorem bracket_e0_horiz (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) :
    ⁅e0 ℵ, ofProd (v, 0)⁆ = ofProd (jordanMatrix ℵ *ᵥ v, 0) := by
  ext <;> simp

/-- `AlmostAbelianLieAlg ℵ` is a Lie ring under the semidirect bracket. -/
instance instLieRing (ℵ : MultFunc) : LieRing (AlmostAbelianLieAlg ℵ) where
  add_lie x y z := by
    ext i
    · simp only [horiz_bracket, vert_add, horiz_add, Matrix.mulVec_add, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  lie_add x y z := by
    ext i
    · simp only [horiz_bracket, vert_add, horiz_add, Matrix.mulVec_add, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp
  lie_self x := by
    ext <;> simp
  leibniz_lie x y z := by
    ext i
    · simp only [horiz_bracket, vert_bracket, horiz_add, zero_smul, zero_sub, sub_zero,
        Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    · simp

/-- `AlmostAbelianLieAlg ℵ` is a complex Lie algebra. -/
instance instLieAlgebraComplex (ℵ : MultFunc) : LieAlgebra ℂ (AlmostAbelianLieAlg ℵ) where
  lie_smul c x y := by
    ext i
    · simp only [horiz_bracket, vert_smul, horiz_smul, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · simp

/-- `AlmostAbelianLieAlg ℵ` is also a real Lie algebra by restriction of scalars. -/
instance instLieAlgebraReal (ℵ : MultFunc) : LieAlgebra ℝ (AlmostAbelianLieAlg ℵ) where
  lie_smul r x y := by
    rw [← algebraMap_smul ℂ r y, ← algebraMap_smul ℂ r ⁅x, y⁆, lie_smul]

/-- The codimension-`1` Abelian horizontal ideal $\mathbf{V} \times \{0\}$ inside
`AlmostAbelianLieAlg ℵ`. -/
def horizIdeal (ℵ : MultFunc) : LieIdeal ℂ (AlmostAbelianLieAlg ℵ) where
  carrier := {x | x.vert = 0}
  add_mem' {x y} hx hy := by
    change x.vert + y.vert = 0
    rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change c * x.vert = 0
    rw [hx, mul_zero]
  lie_mem {x y} _ := by simp

@[simp]
theorem mem_horizIdeal_iff {ℵ : MultFunc} {x : AlmostAbelianLieAlg ℵ} :
    x ∈ horizIdeal ℵ ↔ x.vert = 0 := by
  rfl

/-- The horizontal ideal `horizIdeal ℵ` is Abelian. -/
instance instIsLieAbelianHorizIdeal (ℵ : MultFunc) : IsLieAbelian (horizIdeal ℵ) where
  trivial x y := by
    apply Subtype.ext
    have hx : (x : AlmostAbelianLieAlg ℵ).vert = 0 := x.2
    have hy : (y : AlmostAbelianLieAlg ℵ).vert = 0 := y.2
    change ⁅(x : AlmostAbelianLieAlg ℵ), (y : AlmostAbelianLieAlg ℵ)⁆ = 0
    ext <;> simp [hx, hy]

/-- Complex linear projection `vertLinearMap ℵ : AlmostAbelianLieAlg ℵ →ₗ[ℂ] ℂ`. -/
def vertLinearMap (ℵ : MultFunc) : AlmostAbelianLieAlg ℵ →ₗ[ℂ] ℂ where
  toFun := vert
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp]
theorem vertLinearMap_apply {ℵ : MultFunc} (x : AlmostAbelianLieAlg ℵ) :
    vertLinearMap ℵ x = x.vert := by
  rfl

/-- The quotient `AlmostAbelianLieAlg ℵ ⧸ (horizIdeal ℵ).toSubmodule` is linearly isomorphic to `ℂ`
and therefore has complex dimension `1`. -/
theorem finrank_quotient_horizIdeal (ℵ : MultFunc) :
    Module.finrank ℂ (AlmostAbelianLieAlg ℵ ⧸ (horizIdeal ℵ).toSubmodule) = 1 := by
  have hker : LinearMap.ker (vertLinearMap ℵ) = (horizIdeal ℵ).toSubmodule := by
    ext x
    rfl
  have hsurj : Function.Surjective (vertLinearMap ℵ) := fun t ↦ ⟨ofProd (0, t), rfl⟩
  let e := (horizIdeal ℵ).toSubmodule.quotEquivOfEq (LinearMap.ker (vertLinearMap ℵ)) hker.symm
  let e2 := e.trans ((vertLinearMap ℵ).quotKerEquivOfSurjective hsurj)
  rw [e2.finrank_eq, Module.finrank_self]

end AlmostAbelianLieAlg

/-- `AlmostAbelianLieAlg ℵ` is Abelian if and only if `jordanMatrix ℵ = 0`. -/
theorem isLieAbelian_almostAbelianLieAlg_iff (ℵ : MultFunc) :
    IsLieAbelian (AlmostAbelianLieAlg ℵ) ↔ jordanMatrix ℵ = 0 := by
  constructor
  · intro hab
    ext i j
    have h := hab.trivial (AlmostAbelianLieAlg.e0 ℵ)
      (AlmostAbelianLieAlg.ofProd (Pi.single j 1, 0))
    rw [AlmostAbelianLieAlg.bracket_e0_horiz] at h
    have hi := congrFun (congrArg AlmostAbelianLieAlg.horiz h) i
    simpa using hi
  · intro h0
    refine ⟨fun x y ↦ ?_⟩
    ext <;> simp [h0]

/-- `AlmostAbelianLieAlg ℵ` satisfies `IsComplexAlmostAbelianLieAlgebra` if and only if
`IsAlmostAbelianMult ℵ` holds. -/
theorem isComplexAlmostAbelianLieAlgebra_almostAbelianLieAlg_iff (ℵ : MultFunc) :
    IsComplexAlmostAbelianLieAlgebra (AlmostAbelianLieAlg ℵ) ↔ IsAlmostAbelianMult ℵ := by
  rw [isComplexAlmostAbelianLieAlgebra_def, isLieAbelian_almostAbelianLieAlg_iff,
    isAlmostAbelianMult_iff]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, AlmostAbelianLieAlg.horizIdeal ℵ, inferInstance,
    AlmostAbelianLieAlg.finrank_quotient_horizIdeal ℵ⟩⟩

/-- Explicit center of `AlmostAbelianLieAlg ℵ` when `IsAlmostAbelianMult ℵ`:
$Z(\mathfrak{g}) = \ker(J(\aleph)) \times \{0\}$. -/
theorem mem_center_almostAbelianLieAlg_iff {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ)
    (x : AlmostAbelianLieAlg ℵ) :
    x ∈ LieAlgebra.center ℂ (AlmostAbelianLieAlg ℵ) ↔
      jordanMatrix ℵ *ᵥ x.horiz = 0 ∧ x.vert = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have h1 := congrArg AlmostAbelianLieAlg.horiz (hx (AlmostAbelianLieAlg.e0 ℵ))
    simp only [AlmostAbelianLieAlg.horiz_bracket, AlmostAbelianLieAlg.vert_e0,
      AlmostAbelianLieAlg.horiz_e0, Matrix.mulVec_zero, smul_zero, sub_zero, one_smul,
      AlmostAbelianLieAlg.horiz_zero] at h1
    refine ⟨h1, ?_⟩
    by_contra ht
    apply hℵ
    ext i j
    have hj := congrFun (congrArg AlmostAbelianLieAlg.horiz
      (hx (AlmostAbelianLieAlg.ofProd (Pi.single j 1, 0)))) i
    simp only [AlmostAbelianLieAlg.horiz_bracket, AlmostAbelianLieAlg.vert_ofProd,
      AlmostAbelianLieAlg.horiz_ofProd, zero_smul, zero_sub, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_eq_zero,
      AlmostAbelianLieAlg.horiz_zero, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left ht
  · rintro ⟨hu, ht⟩ y
    ext
    · simp [hu, ht]
    · simp

/-! ### 3. Simply connected complex almost Abelian Lie groups -/

/-- Matrix exponential $e^{t J(\aleph)} \in M_{d \times d}(\mathbb{C})$ for $t \in \mathbb{C}$. -/
def expJ (ℵ : MultFunc) (t : ℂ) : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ :=
  NormedSpace.exp (t • jordanMatrix ℵ)

/-- Definitional unfolding of `expJ`. -/
theorem expJ_def (ℵ : MultFunc) (t : ℂ) :
    expJ ℵ t = NormedSpace.exp (t • jordanMatrix ℵ) := by
  rfl

/-- At `t = 0`, `expJ ℵ 0 = 1`. -/
@[simp]
theorem expJ_zero (ℵ : MultFunc) : expJ ℵ 0 = 1 := by
  simp [expJ]

/-- When `jordanMatrix ℵ = 0`, `expJ ℵ t = 1` for all `t`. -/
theorem expJ_eq_one_of_jordanMatrix_eq_zero {ℵ : MultFunc} (h0 : jordanMatrix ℵ = 0) (t : ℂ) :
    expJ ℵ t = 1 := by
  simp [expJ, h0]

/-- One-parameter homomorphism law `expJ ℵ (s + t) = expJ ℵ s * expJ ℵ t`. -/
theorem expJ_add (ℵ : MultFunc) (s t : ℂ) : expJ ℵ (s + t) = expJ ℵ s * expJ ℵ t := by
  rw [expJ_def, expJ_def, expJ_def, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl (jordanMatrix ℵ)).smul_left s).smul_right t)

/-- Left inverse identity `expJ ℵ (-t) * expJ ℵ t = 1`. -/
@[simp]
theorem expJ_neg_mul (ℵ : MultFunc) (t : ℂ) : expJ ℵ (-t) * expJ ℵ t = 1 := by
  rw [← expJ_add, neg_add_cancel, expJ_zero]

/-- Right inverse identity `expJ ℵ t * expJ ℵ (-t) = 1`. -/
@[simp]
theorem expJ_mul_neg (ℵ : MultFunc) (t : ℂ) : expJ ℵ t * expJ ℵ (-t) = 1 := by
  rw [← expJ_add, add_neg_cancel, expJ_zero]

/-- `expJ ℵ t` commutes with `jordanMatrix ℵ`. -/
theorem commute_expJ_jordanMatrix (ℵ : MultFunc) (t : ℂ) :
    Commute (expJ ℵ t) (jordanMatrix ℵ) := by
  rw [expJ_def]
  exact (((Commute.refl (jordanMatrix ℵ)).smul_right t).exp_right).symm

/-- Determinant of `expJ ℵ t` equals `Complex.exp (t * (jordanMatrix ℵ).trace)`. -/
theorem det_expJ (ℵ : MultFunc) (t : ℂ) :
    (expJ ℵ t).det = Complex.exp (t * (jordanMatrix ℵ).trace) := by
  rw [expJ_def, Matrix.det_exp, trace_smul_jordanMatrix, Complex.exp_eq_exp_ℂ]

/-- The determinant of `expJ ℵ t` is a unit in `ℂ`. -/
theorem isUnit_det_expJ (ℵ : MultFunc) (t : ℂ) : IsUnit (expJ ℵ t).det := by
  rw [det_expJ]
  exact (Complex.exp_ne_zero _).isUnit

/-- Every matrix exponential `expJ ℵ t` is invertible. -/
theorem isUnit_expJ (ℵ : MultFunc) (t : ℂ) : IsUnit (expJ ℵ t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_expJ ℵ t)

/-- Matrix inverse of `expJ ℵ t` equals `expJ ℵ (-t)`. -/
@[simp]
theorem expJ_inv (ℵ : MultFunc) (t : ℂ) : (expJ ℵ t)⁻¹ = expJ ℵ (-t) :=
  Matrix.inv_eq_right_inv (expJ_mul_neg ℵ t)

/-- Complex derivative of `t ↦ expJ ℵ t` at `t` is `expJ ℵ t * jordanMatrix ℵ`. -/
theorem hasDerivAt_expJ (ℵ : MultFunc) (t : ℂ) :
    HasDerivAt (expJ ℵ) (expJ ℵ t * jordanMatrix ℵ) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℂ) (jordanMatrix ℵ) t

/-- Entrywise complex derivative of `s ↦ expJ ℵ s i j` at `t`. -/
theorem hasDerivAt_expJ_apply (ℵ : MultFunc) (i j : Fin (multDim ℵ)) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ expJ ℵ s i j) ((expJ ℵ t * jordanMatrix ℵ) i j) t := by
  let proj : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.matrix_elem i j }
  have hd : @HasDerivAt ℂ _ (Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ)
      NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (expJ ℵ) (expJ ℵ t * jordanMatrix ℵ) t :=
    (hasStrictDerivAt_exp_smul_const (𝕂 := ℂ) (jordanMatrix ℵ) t).hasDerivAt
  exact proj.hasFDerivAt.comp_hasDerivAt t hd

/-- Complex derivative of the matrix-vector orbit `s ↦ expJ ℵ s *ᵥ v` at `t`. -/
theorem hasDerivAt_expJ_mulVec (ℵ : MultFunc) (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    HasDerivAt (fun s : ℂ ↦ expJ ℵ s *ᵥ v) ((expJ ℵ t * jordanMatrix ℵ) *ᵥ v) t := by
  let mulVecCLM : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ →L[ℂ] (Fin (multDim ℵ) → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ v
        map_add' := fun A B ↦ Matrix.add_mulVec A B v
        map_smul' := fun c A ↦ Matrix.smul_mulVec c A v }
  have hd : @HasDerivAt ℂ _ (Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ)
      NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (expJ ℵ) (expJ ℵ t * jordanMatrix ℵ) t :=
    (hasStrictDerivAt_exp_smul_const (𝕂 := ℂ) (jordanMatrix ℵ) t).hasDerivAt
  exact mulVecCLM.hasFDerivAt.comp_hasDerivAt t hd

/-- Complex analyticity (`ContDiff ℂ ω`) of `t ↦ expJ ℵ t` with respect to the operator norm
on matrices. -/
theorem contDiff_expJ_complex (ℵ : MultFunc) : ContDiff ℂ ω (expJ ℵ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hlin : AnalyticAt ℂ (fun s : ℂ ↦ s • jordanMatrix ℵ) t := by fun_prop
  change ContDiffAt ℂ ω (NormedSpace.exp ∘ fun s : ℂ ↦ s • jordanMatrix ℵ) t
  exact (AnalyticAt.comp (f := fun s : ℂ ↦ s • jordanMatrix ℵ)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (t • jordanMatrix ℵ)) hlin).contDiffAt

/-- Entrywise complex analyticity (`ContDiff ℂ ω`) of `t ↦ expJ ℵ t i j`. -/
theorem contDiff_expJ_apply_complex (ℵ : MultFunc) (i j : Fin (multDim ℵ)) :
    ContDiff ℂ ω (fun t : ℂ ↦ expJ ℵ t i j) := by
  let proj : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ →L[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id.matrix_elem i j }
  exact proj.contDiff.comp (contDiff_expJ_complex ℵ)

/-- Real analyticity (`ContDiff ℝ ω`) of `t ↦ expJ ℵ t`. -/
theorem contDiff_expJ_real (ℵ : MultFunc) : ContDiff ℝ ω (expJ ℵ) :=
  (contDiff_expJ_complex ℵ).restrict_scalars ℝ

/-- If `jordanMatrix ℵ *ᵥ v = 0`, then `expJ ℵ t *ᵥ v = v` for all `t : ℂ`. -/
theorem expJ_mulVec_of_mem_ker (ℵ : MultFunc) {v : Fin (multDim ℵ) → ℂ}
    (hv : jordanMatrix ℵ *ᵥ v = 0) (t : ℂ) :
    expJ ℵ t *ᵥ v = v := by
  have hpow : ∀ k : ℕ, ((t • jordanMatrix ℵ) ^ k) *ᵥ v =
      ((0 : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ) ^ k) *ᵥ v := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ, pow_succ, Matrix.mul_zero, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, hv, smul_zero, Matrix.mulVec_zero]
  have hmatVecSum : ∀ M : Matrix (Fin (multDim ℵ)) (Fin (multDim ℵ)) ℂ, ∀ i : Fin (multDim ℵ),
      HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((M ^ k) *ᵥ v) i)
        ((NormedSpace.exp M *ᵥ v) i) := by
    intro M i
    have hsum := hasSum_sum (s := Finset.univ) fun j : Fin (multDim ℵ) ↦ fun _ ↦
      (Matrix.exp_series_hasSum_exp_apply M i j).mul_right (v j)
    refine hsum.congr_fun fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, Algebra.smul_mul_assoc]
  ext i
  have hL := hmatVecSum (t • jordanMatrix ℵ) i
  simp_rw [hpow] at hL
  have hR := hmatVecSum 0 i
  simp only [NormedSpace.exp_zero, Matrix.one_mulVec] at hR
  exact hL.unique hR

/-- Simply connected complex Lie group $G = \mathbb{C}^d \rtimes_{e^{\cdot J(\aleph)}} \mathbb{C}$
with Lie algebra isomorphic to `AlmostAbelianLieAlg ℵ`, carried on `(Fin (multDim ℵ) → ℂ) × ℂ`. -/
@[expose] def SimpConnAlmostAbelian (ℵ : MultFunc) : Type :=
  (Fin (multDim ℵ) → ℂ) × ℂ

namespace SimpConnAlmostAbelian

/-- Global coordinate equivalence `SimpConnAlmostAbelian ℵ ≃ (Fin (multDim ℵ) → ℂ) × ℂ`. -/
@[expose] def toProd (ℵ : MultFunc) : SimpConnAlmostAbelian ℵ ≃ (Fin (multDim ℵ) → ℂ) × ℂ :=
  Equiv.refl _

/-- Construct a group element `[v, t]` from horizontal `v : Fin (multDim ℵ) → ℂ` and vertical
`t : ℂ`. -/
@[expose] def mk {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) : SimpConnAlmostAbelian ℵ :=
  (toProd ℵ).symm (v, t)

/-- Horizontal coordinate $v \in \mathbb{C}^d$ of `[v, t]`. -/
@[expose] def horiz {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) : Fin (multDim ℵ) → ℂ :=
  (toProd ℵ p).1

/-- Vertical coordinate $t \in \mathbb{C}$ of `[v, t]`. -/
@[expose] def vert {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) : ℂ :=
  (toProd ℵ p).2

theorem mk_def {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    mk (ℵ := ℵ) v t = (toProd ℵ).symm (v, t) := by
  rfl

@[simp, grind =]
theorem horiz_mk {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    (mk (ℵ := ℵ) v t).horiz = v := by
  rfl

@[simp, grind =]
theorem vert_mk {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    (mk (ℵ := ℵ) v t).vert = t := by
  rfl

@[simp, grind =]
theorem toProd_mk {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    toProd ℵ (mk (ℵ := ℵ) v t) = (v, t) := by
  rfl

@[simp, grind =]
theorem horiz_toProd_symm {ℵ : MultFunc} (x : (Fin (multDim ℵ) → ℂ) × ℂ) :
    ((toProd ℵ).symm x).horiz = x.1 := by
  rfl

@[simp, grind =]
theorem vert_toProd_symm {ℵ : MultFunc} (x : (Fin (multDim ℵ) → ℂ) × ℂ) :
    ((toProd ℵ).symm x).vert = x.2 := by
  rfl

/-- Extensionality for `SimpConnAlmostAbelian ℵ`. -/
@[ext]
theorem ext {ℵ : MultFunc} {p q : SimpConnAlmostAbelian ℵ}
    (hh : p.horiz = q.horiz) (hv : p.vert = q.vert) : p = q :=
  (toProd ℵ).injective (Prod.ext hh hv)

@[simp, grind =]
theorem mk_horiz_vert {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) :
    mk p.horiz p.vert = p :=
  ext rfl rfl

@[simp]
theorem mk_inj {ℵ : MultFunc} {v₁ v₂ : Fin (multDim ℵ) → ℂ} {t₁ t₂ : ℂ} :
    mk (ℵ := ℵ) v₁ t₁ = mk v₂ t₂ ↔ v₁ = v₂ ∧ t₁ = t₂ :=
  ⟨fun h ↦ ⟨congrArg horiz h, congrArg vert h⟩, fun ⟨hv, ht⟩ ↦ by rw [hv, ht]⟩

/-- Topology on `SimpConnAlmostAbelian ℵ` inherited from `(Fin (multDim ℵ) → ℂ) × ℂ`. -/
instance instTopologicalSpace (ℵ : MultFunc) :
    TopologicalSpace (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (TopologicalSpace ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `SimpConnAlmostAbelian ℵ` is Hausdorff. -/
instance instT2Space (ℵ : MultFunc) : T2Space (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (T2Space ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `SimpConnAlmostAbelian ℵ` is contractible. -/
instance instContractibleSpace (ℵ : MultFunc) : ContractibleSpace (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (ContractibleSpace ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `SimpConnAlmostAbelian ℵ` is simply connected. -/
instance instSimplyConnectedSpace (ℵ : MultFunc) :
    SimplyConnectedSpace (SimpConnAlmostAbelian ℵ) :=
  SimplyConnectedSpace.ofContractible (SimpConnAlmostAbelian ℵ)

/-- `SimpConnAlmostAbelian ℵ` is locally compact. -/
instance instLocallyCompactSpace (ℵ : MultFunc) :
    LocallyCompactSpace (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (LocallyCompactSpace ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `SimpConnAlmostAbelian ℵ` is second countable. -/
instance instSecondCountableTopology (ℵ : MultFunc) :
    SecondCountableTopology (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (SecondCountableTopology ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Borel measurable space on `SimpConnAlmostAbelian ℵ`. -/
instance instMeasurableSpace (ℵ : MultFunc) :
    MeasurableSpace (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (MeasurableSpace ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- `SimpConnAlmostAbelian ℵ` is a Borel space. -/
instance instBorelSpace (ℵ : MultFunc) : BorelSpace (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs (BorelSpace ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Global chart of `SimpConnAlmostAbelian ℵ` modelled on `(Fin (multDim ℵ) → ℂ) × ℂ`. -/
instance instChartedSpace (ℵ : MultFunc) :
    ChartedSpace ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs
    (ChartedSpace ((Fin (multDim ℵ) → ℂ) × ℂ) ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Complex-analytic manifold structure on `SimpConnAlmostAbelian ℵ`. -/
instance instIsManifoldComplex (ℵ : MultFunc) :
    IsManifold 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs
    (IsManifold 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Real-analytic manifold structure on `SimpConnAlmostAbelian ℵ`. -/
instance instIsManifoldReal (ℵ : MultFunc) :
    IsManifold 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) ω (SimpConnAlmostAbelian ℵ) :=
  inferInstanceAs
    (IsManifold 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) ω ((Fin (multDim ℵ) → ℂ) × ℂ))

/-- Semidirect-product group multiplication `[v, t] * [w, s] = [v + e^{t J(ℵ)} w, t + s]`. -/
instance instMul (ℵ : MultFunc) : Mul (SimpConnAlmostAbelian ℵ) where
  mul p q := mk (p.horiz + expJ ℵ p.vert *ᵥ q.horiz) (p.vert + q.vert)

/-- Identity element `[0, 0]` of `SimpConnAlmostAbelian ℵ`. -/
instance instOne (ℵ : MultFunc) : One (SimpConnAlmostAbelian ℵ) where
  one := mk 0 0

/-- Group inversion `[v, t]⁻¹ = [-e^{-t J(ℵ)} v, -t]` on `SimpConnAlmostAbelian ℵ`. -/
instance instInv (ℵ : MultFunc) : Inv (SimpConnAlmostAbelian ℵ) where
  inv p := mk (-(expJ ℵ (-p.vert) *ᵥ p.horiz)) (-p.vert)

@[simp, grind =]
theorem horiz_mul {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ) :
    (p * q).horiz = p.horiz + expJ ℵ p.vert *ᵥ q.horiz := by
  rfl

@[simp, grind =]
theorem vert_mul {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ) :
    (p * q).vert = p.vert + q.vert := by
  rfl

@[simp, grind =]
theorem horiz_one (ℵ : MultFunc) : (1 : SimpConnAlmostAbelian ℵ).horiz = 0 := by
  rfl

@[simp, grind =]
theorem vert_one (ℵ : MultFunc) : (1 : SimpConnAlmostAbelian ℵ).vert = 0 := by
  rfl

@[simp, grind =]
theorem toProd_one (ℵ : MultFunc) : toProd ℵ (1 : SimpConnAlmostAbelian ℵ) = 0 := by
  rfl

@[simp, grind =]
theorem horiz_inv {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) :
    p⁻¹.horiz = -(expJ ℵ (-p.vert) *ᵥ p.horiz) := by
  rfl

@[simp, grind =]
theorem vert_inv {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ) :
    p⁻¹.vert = -p.vert := by
  rfl

theorem mk_mul_mk {ℵ : MultFunc} (v w : Fin (multDim ℵ) → ℂ) (t s : ℂ) :
    mk (ℵ := ℵ) v t * mk w s = mk (v + expJ ℵ t *ᵥ w) (t + s) := by
  rfl

theorem inv_mk {ℵ : MultFunc} (v : Fin (multDim ℵ) → ℂ) (t : ℂ) :
    (mk (ℵ := ℵ) v t)⁻¹ = mk (-(expJ ℵ (-t) *ᵥ v)) (-t) := by
  rfl

/-- Group structure on `SimpConnAlmostAbelian ℵ`. -/
instance instGroup (ℵ : MultFunc) : Group (SimpConnAlmostAbelian ℵ) where
  mul_assoc p q r := by
    apply ext
    · simp only [horiz_mul, vert_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, expJ_add]
      abel
    · simp only [vert_mul]
      ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

private theorem contDiff_mulVec_expJ (ℵ : MultFunc) :
    ContDiff ℂ ω (fun p : ℂ × (Fin (multDim ℵ) → ℂ) ↦ expJ ℵ p.1 *ᵥ p.2) := by
  rw [contDiff_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine ContDiff.sum fun j _ ↦ ?_
  have hM : ContDiff ℂ ω (fun p : ℂ × (Fin (multDim ℵ) → ℂ) ↦ expJ ℵ p.1 i j) :=
    (contDiff_expJ_apply_complex ℵ i j).comp contDiff_fst
  have hv : ContDiff ℂ ω (fun p : ℂ × (Fin (multDim ℵ) → ℂ) ↦ p.2 j) := by fun_prop
  exact hM.mul hv

/-- `SimpConnAlmostAbelian ℵ` is a complex-analytic Lie group modelled on
`𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)`. -/
instance instLieGroupComplex (ℵ : MultFunc) :
    LieGroup 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω (SimpConnAlmostAbelian ℵ) where
  contMDiff_mul := by
    let E := (Fin (multDim ℵ) → ℂ) × ℂ
    change ContMDiff (ModelWithCorners.prod 𝓘(ℂ, E) 𝓘(ℂ, E)) 𝓘(ℂ, E) ω
      (fun pq : E × E ↦ toProd ℵ ((toProd ℵ).symm pq.1 * (toProd ℵ).symm pq.2))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hmul : (fun pq : E × E ↦ toProd ℵ ((toProd ℵ).symm pq.1 * (toProd ℵ).symm pq.2)) =
        fun pq : E × E ↦ (pq.1.1 + expJ ℵ pq.1.2 *ᵥ pq.2.1, pq.1.2 + pq.2.2) :=
      funext fun _ ↦ rfl
    rw [hmul]
    have hact : ContDiff ℂ ω (fun pq : E × E ↦ expJ ℵ pq.1.2 *ᵥ pq.2.1) :=
      (contDiff_mulVec_expJ ℵ).comp
        ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
    exact (((contDiff_fst.comp contDiff_fst).add hact).prodMk
      ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.comp contDiff_snd))).contMDiff
  contMDiff_inv := by
    let E := (Fin (multDim ℵ) → ℂ) × ℂ
    change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ω
      (fun p : E ↦ toProd ℵ ((toProd ℵ).symm p)⁻¹)
    have hinv : (fun p : E ↦ toProd ℵ ((toProd ℵ).symm p)⁻¹) =
        fun p : E ↦ (-(expJ ℵ (-p.2) *ᵥ p.1), -p.2) :=
      funext fun _ ↦ rfl
    rw [hinv]
    have hact : ContDiff ℂ ω (fun p : E ↦ expJ ℵ (-p.2) *ᵥ p.1) :=
      (contDiff_mulVec_expJ ℵ).comp (contDiff_snd.neg.prodMk contDiff_fst)
    exact (hact.neg.prodMk contDiff_snd.neg).contMDiff

/-- `SimpConnAlmostAbelian ℵ` is a real-analytic (and hence smooth) Lie group modelled on
`𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)`. -/
instance instLieGroupReal (ℵ : MultFunc) :
    LieGroup 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) ω (SimpConnAlmostAbelian ℵ) :=
  LieGroup.restrictScalars_self ℝ (𝕜 := ℂ) (E := (Fin (multDim ℵ) → ℂ) × ℂ)
    (M := SimpConnAlmostAbelian ℵ) (n := ω)

/-- `SimpConnAlmostAbelian ℵ` is a topological group. -/
instance instIsTopologicalGroup (ℵ : MultFunc) :
    IsTopologicalGroup (SimpConnAlmostAbelian ℵ) :=
  topologicalGroup_of_lieGroup 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) ω

/-- Complex continuous linear map `(u, τ) ↦ (expJ ℵ t *ᵥ u, τ)` giving the differential of left
multiplication by `[v, t]`. -/
def mulLeftLinearPartC (ℵ : MultFunc) (t : ℂ) :
    ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℂ] ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  (Matrix.mulVecLin (expJ ℵ t)).toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ ℂ)

@[simp]
theorem mulLeftLinearPartC_apply (ℵ : MultFunc) (t : ℂ) (x : (Fin (multDim ℵ) → ℂ) × ℂ) :
    mulLeftLinearPartC ℵ t x = (expJ ℵ t *ᵥ x.1, x.2) := by
  rfl

/-- Complex continuous linear map `(u, τ) ↦ (u + τ • (expJ ℵ t *ᵥ J(ℵ) *ᵥ w), τ)` giving the
differential of right multiplication by `[w, s]` at `[v, t]`. -/
def mulRightLinearPartC (ℵ : MultFunc) (t : ℂ) (w : Fin (multDim ℵ) → ℂ) :
    ((Fin (multDim ℵ) → ℂ) × ℂ) →L[ℂ] ((Fin (multDim ℵ) → ℂ) × ℂ) :=
  (ContinuousLinearMap.fst ℂ (Fin (multDim ℵ) → ℂ) ℂ +
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((expJ ℵ t * jordanMatrix ℵ) *ᵥ w)).comp
      (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ)).prod
    (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ)

@[simp]
theorem mulRightLinearPartC_apply (ℵ : MultFunc) (t : ℂ) (w : Fin (multDim ℵ) → ℂ)
    (x : (Fin (multDim ℵ) → ℂ) × ℂ) :
    mulRightLinearPartC ℵ t w x =
      (x.1 + x.2 • ((expJ ℵ t * jordanMatrix ℵ) *ᵥ w), x.2) := by
  rfl

/-- Complex `HasMFDerivAt` for left multiplication `(p * ·)` at `q`. -/
theorem hasMFDerivAt_mul_left_complex {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ) :
    HasMFDerivAt 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (p * ·) q (mulLeftLinearPartC ℵ p.vert) := by
  have heq : (p * ·) =
      (toProd ℵ).symm ∘ (fun r ↦ mulLeftLinearPartC ℵ p.vert r + toProd ℵ p) ∘ toProd ℵ := by
    funext r
    ext
    · exact add_comm _ _
    · exact add_comm _ _
  rw [heq]
  exact ((mulLeftLinearPartC ℵ p.vert).hasFDerivAt.add_const (toProd ℵ p)).hasMFDerivAt

/-- Real `HasMFDerivAt` for left multiplication `(p * ·)` at `q`. -/
theorem hasMFDerivAt_mul_left_real {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ) :
    HasMFDerivAt 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (p * ·) q ((mulLeftLinearPartC ℵ p.vert).restrictScalars ℝ) := by
  have heq : (p * ·) =
      (toProd ℵ).symm ∘
        (fun r ↦ (mulLeftLinearPartC ℵ p.vert).restrictScalars ℝ r + toProd ℵ p) ∘ toProd ℵ := by
    funext r
    ext
    · exact add_comm _ _
    · exact add_comm _ _
  rw [heq]
  exact (((mulLeftLinearPartC ℵ p.vert).restrictScalars ℝ).hasFDerivAt.add_const
    (toProd ℵ p)).hasMFDerivAt

/-- Explicit complex manifold differential of left multiplication `(p * ·)` at `q`. -/
theorem mfderiv_mul_left_complex_apply {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) q) :
    (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (p * ·) q v : (Fin (multDim ℵ) → ℂ) × ℂ) =
      (expJ ℵ p.vert *ᵥ (v : (Fin (multDim ℵ) → ℂ) × ℂ).1,
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2) := by
  rw [(hasMFDerivAt_mul_left_complex p q).mfderiv]
  rfl

/-- Explicit real manifold differential of left multiplication `(p * ·)` at `q`. -/
theorem mfderiv_mul_left_real_apply {ℵ : MultFunc} (p q : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) q) :
    (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (p * ·) q v : (Fin (multDim ℵ) → ℂ) × ℂ) =
      (expJ ℵ p.vert *ᵥ (v : (Fin (multDim ℵ) → ℂ) × ℂ).1,
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2) := by
  rw [(hasMFDerivAt_mul_left_real p q).mfderiv]
  rfl

private theorem hasFDerivAt_mul_right_model {ℵ : MultFunc} (g q : SimpConnAlmostAbelian ℵ) :
    HasFDerivAt (fun x : (Fin (multDim ℵ) → ℂ) × ℂ ↦
        (x.1 + expJ ℵ x.2 *ᵥ g.horiz, x.2 + g.vert))
      (mulRightLinearPartC ℵ q.vert g.horiz) (toProd ℵ q) := by
  have horb : HasDerivAt (fun t : ℂ ↦ expJ ℵ t *ᵥ g.horiz)
      ((expJ ℵ q.vert * jordanMatrix ℵ) *ᵥ g.horiz) q.vert :=
    hasDerivAt_expJ_mulVec ℵ g.horiz q.vert
  have hcomp : HasFDerivAt (fun x : (Fin (multDim ℵ) → ℂ) × ℂ ↦ expJ ℵ x.2 *ᵥ g.horiz)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((expJ ℵ q.vert * jordanMatrix ℵ) *ᵥ g.horiz)).comp
        (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ)) (toProd ℵ q) :=
    horb.hasFDerivAt.comp (toProd ℵ q)
      (ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt
  have hfst := (ContinuousLinearMap.fst ℂ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt (x := toProd ℵ q)
  have hsnd := ((ContinuousLinearMap.snd ℂ (Fin (multDim ℵ) → ℂ) ℂ).hasFDerivAt
    (x := toProd ℵ q)).add_const g.vert
  exact (hfst.add hcomp).prodMk hsnd

/-- Complex `HasMFDerivAt` for right multiplication `(· * g)` at `q`. -/
theorem hasMFDerivAt_mul_right_complex {ℵ : MultFunc} (g q : SimpConnAlmostAbelian ℵ) :
    HasMFDerivAt 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (· * g) q (mulRightLinearPartC ℵ q.vert g.horiz) :=
  (hasFDerivAt_mul_right_model g q).hasMFDerivAt

/-- Real `HasMFDerivAt` for right multiplication `(· * g)` at `q`. -/
theorem hasMFDerivAt_mul_right_real {ℵ : MultFunc} (g q : SimpConnAlmostAbelian ℵ) :
    HasMFDerivAt 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (· * g) q ((mulRightLinearPartC ℵ q.vert g.horiz).restrictScalars ℝ) :=
  ((hasFDerivAt_mul_right_model g q).restrictScalars ℝ).hasMFDerivAt

/-- Explicit complex manifold differential of right multiplication `(· * g)` at `q`. -/
theorem mfderiv_mul_right_complex_apply {ℵ : MultFunc} (g q : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) q) :
    (mfderiv 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℂ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (· * g) q v : (Fin (multDim ℵ) → ℂ) × ℂ) =
      ((v : (Fin (multDim ℵ) → ℂ) × ℂ).1 +
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2 • ((expJ ℵ q.vert * jordanMatrix ℵ) *ᵥ g.horiz),
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2) := by
  rw [(hasMFDerivAt_mul_right_complex g q).mfderiv]
  rfl

/-- Explicit real manifold differential of right multiplication `(· * g)` at `q`. -/
theorem mfderiv_mul_right_real_apply {ℵ : MultFunc} (g q : SimpConnAlmostAbelian ℵ)
    (v : TangentSpace 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) q) :
    (mfderiv 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ) 𝓘(ℝ, (Fin (multDim ℵ) → ℂ) × ℂ)
      (· * g) q v : (Fin (multDim ℵ) → ℂ) × ℂ) =
      ((v : (Fin (multDim ℵ) → ℂ) × ℂ).1 +
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2 • ((expJ ℵ q.vert * jordanMatrix ℵ) *ᵥ g.horiz),
        (v : (Fin (multDim ℵ) → ℂ) × ℂ).2) := by
  rw [(hasMFDerivAt_mul_right_real g q).mfderiv]
  rfl

end SimpConnAlmostAbelian

end Papers.arxiv_2308_09203

end
