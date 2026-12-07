module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v2), https://arxiv.org/abs/2309.14958v2. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Papers.arxiv_2309_14958.Preliminaries
public import TauCeti.Analysis.Matrix.L2OpNorm

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Real Diagonal Subspaces, Orthogonal Complements, and Norm Unit Balls

This module sets up the real diagonal subspaces, orthogonal complements, trace-spectral Hölder
pairing, and norm unit balls inside the canonical real Frobenius Hilbert spaces
`Matrix.SymmFrobenius (Fin n)` ($\mathcal{S}_n$) and `Matrix.HermFrobenius (Fin n)`
($\mathcal{H}_n$), used in Section 2 and Section 5 of Mostafa Einollahzadeh, *Minimum trace norm
of real symmetric and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v2`):

- **Diagonal subspaces and orthogonal complements**: $\mathcal{D}_n \subseteq \mathcal{S}_n$ and
  $\mathcal{D}_n \subseteq \mathcal{H}_n$, with $\mathcal{D}_n^\perp = \{B \mid \mathrm{diag}(B)
  = 0\}$.
- **Trace-spectral Hölder inequality**: $\mathrm{Re}\,\mathrm{tr}(X^* Y) \le
  \|X\|_1 \|Y\|_\infty$ for Hermitian $X$.
- **Unit balls and topological properties**: $\mathcal{B}_1, \mathcal{B}_\infty,
  \mathcal{B}_{(1)}, \mathcal{B}_{(\infty)}$ in $\mathcal{S}_n$ and $\mathcal{H}_n$, together
  with origin membership, convexity, closedness, and compactness of $\mathcal{B}_1$.

## Main declarations

- `realDiagSubspace`, `mem_realDiagSubspace_iff`, `mem_orthogonal_realDiagSubspace_iff`: real
  diagonal subspace of `Matrix.SymmFrobenius (Fin n)` and its zero-diagonal orthogonal complement.
- `hermitianDiagSubspace`, `mem_hermitianDiagSubspace_iff`,
  `mem_orthogonal_hermitianDiagSubspace_iff`: real diagonal subspace of
  `Matrix.HermFrobenius (Fin n)` and its zero-diagonal orthogonal complement.
- `re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm`: trace-norm / spectral-norm Hölder
  bound for Hermitian `X`.
- `ballOneReal`, `ballOpNormReal`, `ballEntryL1Real`, `ballEntryMaxReal`,
  `ballOneHermitian`, `ballOpNormHermitian`, `ballEntryL1Hermitian`, `ballEntryMaxHermitian`,
  `zero_mem_ballOneReal`, `convex_ballOneReal`, `isClosed_ballOneReal`, `isCompact_ballOneReal`,
  `zero_mem_ballOneHermitian`, `convex_ballOneHermitian`, `isClosed_ballOneHermitian`,
  `isCompact_ballOneHermitian`: closed unit balls and compactness properties.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v2`. All declarations below
reside in `namespace Papers.arxiv_2309_14958`.

- Section 2 and Section 5 diagonal subspaces, orthogonal complements, and unit balls:
  `realDiagSubspace` through `isCompact_ballOneHermitian` (on canonical carriers
  `Matrix.SymmFrobenius (Fin n)` and `Matrix.HermFrobenius (Fin n)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14958

open Filter Set InnerProductSpace Matrix
open scoped Topology MatrixOrder ComplexOrder

/-! ### Real Diagonal Subspaces in `Matrix.SymmFrobenius` and `Matrix.HermFrobenius` -/

section Subspaces

/-- The real diagonal subspace $\mathcal{D}_n \subseteq \mathcal{S}_n$ inside
`Matrix.SymmFrobenius (Fin n)`. -/
def realDiagSubspace (n : ℕ) : Submodule ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {A | ∃ d : Fin n → ℝ, A.toMatrix = diagonal d}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
    exact ⟨d₁ + d₂, by ext i j; by_cases hij : i = j <;> simp [h₁, h₂, hij]⟩
  smul_mem' := by
    rintro c _ ⟨d, h⟩
    exact ⟨c • d, by ext i j; by_cases hij : i = j <;> simp [h, hij]⟩

/-- Membership criterion for `realDiagSubspace`. -/
@[simp, grind =]
theorem mem_realDiagSubspace_iff {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)} :
    A ∈ realDiagSubspace n ↔ ∃ d : Fin n → ℝ, A.toMatrix = diagonal d := Iff.rfl

private def realDiagToSymm (n : ℕ) (d : Fin n → ℝ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (diagonal d) (isSymm_diagonal d)

/-- Under the Frobenius inner product on `Matrix.SymmFrobenius (Fin n)`, the orthogonal complement
$\mathcal{D}_n^\perp$ consists precisely of the real symmetric matrices with zero diagonal. -/
theorem mem_orthogonal_realDiagSubspace_iff {n : ℕ} {B : Matrix.SymmFrobenius (Fin n)} :
    B ∈ (realDiagSubspace n)ᗮ ↔ B.toMatrix.diag = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    ext k
    have hk := h (realDiagToSymm n (Pi.single k 1)) ⟨Pi.single k 1, rfl⟩
    rw [Matrix.SymmFrobenius.inner_eq_sum, Finset.sum_eq_single k] at hk
    · rw [Finset.sum_eq_single k] at hk
      · simpa [realDiagToSymm] using hk
      · intro j _ hjk; simp [realDiagToSymm, Ne.symm hjk]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [realDiagToSymm, Pi.single_eq_of_ne hik]
      · simp [realDiagToSymm, hij]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · rintro hdiag A ⟨d, hd⟩
    rw [Matrix.SymmFrobenius.inner_eq_sum, hd]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hBii : B.toMatrix i i = 0 := congr_fun hdiag i
      simp [hBii]
    · simp [hij]

/-- The real diagonal subspace $\mathcal{D}_n \subseteq \mathcal{H}_n$ of real-entry diagonal
matrices inside `Matrix.HermFrobenius (Fin n)`. -/
noncomputable def hermitianDiagSubspace (n : ℕ) : Submodule ℝ (Matrix.HermFrobenius (Fin n)) where
  carrier := {A | ∃ d : Fin n → ℝ, A.toMatrix = diagonal fun i ↦ (d i : ℂ)}
  zero_mem' := ⟨0, by ext i j; by_cases hij : i = j <;> simp [hij]⟩
  add_mem' := by
    rintro _ _ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩
    exact ⟨d₁ + d₂, by ext i j; by_cases hij : i = j <;> simp [h₁, h₂, hij]⟩
  smul_mem' := by
    rintro c _ ⟨d, h⟩
    exact ⟨c • d, by ext i j; by_cases hij : i = j <;> simp [h, hij, Complex.real_smul]⟩

/-- Membership criterion for `hermitianDiagSubspace`. -/
@[simp, grind =]
theorem mem_hermitianDiagSubspace_iff {n : ℕ} {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ hermitianDiagSubspace n ↔ ∃ d : Fin n → ℝ, A.toMatrix = diagonal fun i ↦ (d i : ℂ) :=
  Iff.rfl

private def hermitianDiagToHermitian (n : ℕ) (d : Fin n → ℝ) : Matrix.HermFrobenius (Fin n) :=
  Matrix.HermFrobenius.ofIsHermitian (diagonal fun i ↦ (d i : ℂ)) <| by
    ext i j; by_cases hij : i = j <;> simp [conjTranspose_apply, hij, Ne.symm]

private lemma toMatrix_hermitianDiagToHermitian (n : ℕ) (d : Fin n → ℝ) :
    (hermitianDiagToHermitian n d).toMatrix = diagonal fun i ↦ (d i : ℂ) := rfl

/-- Under the real Frobenius inner product on `Matrix.HermFrobenius (Fin n)`, the orthogonal
complement $\mathcal{D}_n^\perp$ consists precisely of the Hermitian matrices with zero diagonal.
-/
theorem mem_orthogonal_hermitianDiagSubspace_iff {n : ℕ} {B : Matrix.HermFrobenius (Fin n)} :
    B ∈ (hermitianDiagSubspace n)ᗮ ↔ B.toMatrix.diag = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    ext k
    have hk := h (hermitianDiagToHermitian n (Pi.single k (1 : ℝ))) ⟨Pi.single k (1 : ℝ), rfl⟩
    rw [Matrix.HermFrobenius.inner_eq_re_sum, toMatrix_hermitianDiagToHermitian,
      Finset.sum_eq_single k] at hk
    · rw [Finset.sum_eq_single k] at hk
      · simp only [diagonal_apply_eq, Pi.single_eq_same, Complex.ofReal_one, map_one,
          one_mul] at hk
        have hconj : starRingEnd ℂ (B.toMatrix k k) = B.toMatrix k k := by
          simpa [conjTranspose_apply] using congrFun (congrFun B.isHermitian_toMatrix.eq k) k
        exact Complex.ext hk (Complex.conj_eq_iff_im.mp hconj)
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_of_ne hik]
      · simp [hij]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  · rintro hdiag A ⟨d, hd⟩
    rw [Matrix.HermFrobenius.inner_eq_re_sum, hd]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hBii : B.toMatrix i i = 0 := congr_fun hdiag i
      simp [hBii]
    · simp [hij]

end Subspaces

/-! ### Shared Trace-Spectral Pairing Helper -/

section TraceSpectralHelper

open scoped Matrix.Norms.L2Operator

/-- Trace-norm/spectral-norm Hölder inequality for a Hermitian matrix `X` and an arbitrary square
matrix `Y`: `re (Xᴴ * Y).trace ≤ schattenNorm 1 X * ‖Y‖`. -/
theorem re_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Matrix (Fin n) (Fin n) 𝕜} (hX : X.IsHermitian) :
    RCLike.re (Xᴴ * Y).trace ≤ schattenNorm 1 X * ‖Y‖ := by
  let b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) := hX.eigenvectorBasis
  let ev : Fin n → ℝ := hX.eigenvalues
  have htr : (Xᴴ * Y).trace = ∑ i : Fin n, (ev i : 𝕜) * ⟪b i, Y.toEuclideanLin (b i)⟫_𝕜 := by
    rw [hX.eq]
    have hlin : (X * Y).trace =
        LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin n)) (X.toEuclideanLin ∘ₗ Y.toEuclideanLin) := by
      rw [show X.toEuclideanLin ∘ₗ Y.toEuclideanLin = (X * Y).toEuclideanLin from
        (toLpLin_mul_same (p := 2) X Y).symm, toEuclideanLin_eq_toLin_orthonormal]
      exact (Matrix.trace_toLin_eq (X * Y) (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis).symm
    rw [hlin, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hXb : X.toEuclideanLin (b i) = (ev i : 𝕜) • b i :=
      WithLp.ofLp_injective 2 (by
        simpa only [toLpLin_apply, WithLp.ofLp_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)] using
          hX.mulVec_eigenvectorBasis i)
    rw [LinearMap.comp_apply, ← (isSymmetric_toEuclideanLin_iff.mpr hX) (b i) _, hXb,
      inner_smul_left, RCLike.conj_ofReal]
  have hterm (i : Fin n) :
      ‖(ev i : 𝕜) * ⟪b i, Y.toEuclideanLin (b i)⟫_𝕜‖ ≤ |ev i| * ‖Y‖ := by
    rw [norm_mul, RCLike.norm_ofReal]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hcs : ‖⟪b i, Y.toEuclideanLin (b i)⟫_𝕜‖ ≤ ‖Y.toEuclideanLin (b i)‖ := by
      simpa [b.norm_eq_one i] using norm_inner_le_norm (b i) (Y.toEuclideanLin (b i))
    have hYb : ‖Y.toEuclideanLin (b i)‖ ≤ ‖Y‖ := by
      simpa [l2_opNorm_toEuclideanCLM, b.norm_eq_one i] using
        (toEuclideanCLM (𝕜 := 𝕜) Y).le_opNorm (b i)
    exact hcs.trans hYb
  calc RCLike.re (Xᴴ * Y).trace
      ≤ ‖(Xᴴ * Y).trace‖ := RCLike.re_le_norm _
    _ = ‖∑ i : Fin n, (ev i : 𝕜) * ⟪b i, Y.toEuclideanLin (b i)⟫_𝕜‖ := by rw [htr]
    _ ≤ ∑ i : Fin n, ‖(ev i : 𝕜) * ⟪b i, Y.toEuclideanLin (b i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, |ev i| * ‖Y‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin n, |ev i|) * ‖Y‖ := (Finset.sum_mul _ _ _).symm
    _ = schattenNorm 1 X * ‖Y‖ := by
        rw [IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues hX]

end TraceSpectralHelper

/-! ### Norm Unit Balls and Topological Properties -/

section UnitBalls

open scoped Matrix.Norms.L2Operator

/-- Closed trace-norm unit ball $\mathcal{B}_1 \subseteq \mathcal{S}_n$. -/
def ballOneReal (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {A | schattenNorm 1 A.toMatrix ≤ 1}

@[simp, grind =] theorem mem_ballOneReal_iff {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)} :
    A ∈ ballOneReal n ↔ schattenNorm 1 A.toMatrix ≤ 1 := Iff.rfl

/-- Closed spectral-norm unit ball $\mathcal{B}_\infty \subseteq \mathcal{S}_n$. -/
def ballOpNormReal (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {A | ‖A.toMatrix‖ ≤ 1}

@[simp, grind =] theorem mem_ballOpNormReal_iff {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)} :
    A ∈ ballOpNormReal n ↔ ‖A.toMatrix‖ ≤ 1 := Iff.rfl

/-- Closed entrywise-$L^1$ unit ball $\mathcal{B}_{(1)} \subseteq \mathcal{S}_n$. -/
def ballEntryL1Real (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {A | (∑ i : Fin n, ∑ j : Fin n, |A.toMatrix i j|) ≤ 1}

@[simp, grind =] theorem mem_ballEntryL1Real_iff {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)} :
    A ∈ ballEntryL1Real n ↔ (∑ i : Fin n, ∑ j : Fin n, |A.toMatrix i j|) ≤ 1 := Iff.rfl

/-- Closed entrywise-max unit ball $\mathcal{B}_{(\infty)} \subseteq \mathcal{S}_n$. -/
def ballEntryMaxReal (n : ℕ) : Set (Matrix.SymmFrobenius (Fin n)) :=
  {A | ∀ i j : Fin n, |A.toMatrix i j| ≤ 1}

@[simp, grind =] theorem mem_ballEntryMaxReal_iff {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)} :
    A ∈ ballEntryMaxReal n ↔ ∀ i j : Fin n, |A.toMatrix i j| ≤ 1 := Iff.rfl

/-- Closed trace-norm unit ball $\mathcal{B}_1 \subseteq \mathcal{H}_n$. -/
def ballOneHermitian (n : ℕ) : Set (Matrix.HermFrobenius (Fin n)) :=
  {A | schattenNorm 1 A.toMatrix ≤ 1}

@[simp, grind =] theorem mem_ballOneHermitian_iff {n : ℕ} {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ ballOneHermitian n ↔ schattenNorm 1 A.toMatrix ≤ 1 := Iff.rfl

/-- Closed spectral-norm unit ball $\mathcal{B}_\infty \subseteq \mathcal{H}_n$. -/
def ballOpNormHermitian (n : ℕ) : Set (Matrix.HermFrobenius (Fin n)) :=
  {A | ‖A.toMatrix‖ ≤ 1}

@[simp, grind =] theorem mem_ballOpNormHermitian_iff {n : ℕ} {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ ballOpNormHermitian n ↔ ‖A.toMatrix‖ ≤ 1 := Iff.rfl

/-- Closed entrywise-$L^1$ unit ball $\mathcal{B}_{(1)} \subseteq \mathcal{H}_n$. -/
def ballEntryL1Hermitian (n : ℕ) : Set (Matrix.HermFrobenius (Fin n)) :=
  {A | (∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖) ≤ 1}

@[simp, grind =] theorem mem_ballEntryL1Hermitian_iff {n : ℕ}
    {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ ballEntryL1Hermitian n ↔ (∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖) ≤ 1 := Iff.rfl

/-- Closed entrywise-max unit ball $\mathcal{B}_{(\infty)} \subseteq \mathcal{H}_n$. -/
def ballEntryMaxHermitian (n : ℕ) : Set (Matrix.HermFrobenius (Fin n)) :=
  {A | ∀ i j : Fin n, ‖A.toMatrix i j‖ ≤ 1}

@[simp, grind =] theorem mem_ballEntryMaxHermitian_iff {n : ℕ}
    {A : Matrix.HermFrobenius (Fin n)} :
    A ∈ ballEntryMaxHermitian n ↔ ∀ i j : Fin n, ‖A.toMatrix i j‖ ≤ 1 := Iff.rfl

private lemma convex_schattenNorm_one_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    Convex ℝ {A : Matrix (Fin n) (Fin n) 𝕜 | schattenNorm 1 A ≤ 1} := by
  intro X hX Y hY a b ha hb hab
  have hsmul (r : ℝ) (M : Matrix (Fin n) (Fin n) 𝕜) :
      schattenNorm 1 (r • M) = |r| * schattenNorm 1 M := by
    have heq : r • M = (r : 𝕜) • M := by
      ext i j; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [heq, schattenNorm_smul zero_lt_one, RCLike.norm_ofReal]
  calc schattenNorm 1 (a • X + b • Y)
      ≤ schattenNorm 1 (a • X) + schattenNorm 1 (b • Y) := schattenNorm_add_le le_rfl _ _
    _ = a * schattenNorm 1 X + b * schattenNorm 1 Y := by
        rw [hsmul, hsmul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hX ha) (mul_le_mul_of_nonneg_left hY hb)
    _ = 1 := by linarith

private lemma isClosed_schattenNorm_one_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    IsClosed {A : Matrix (Fin n) (Fin n) 𝕜 | schattenNorm 1 A ≤ 1} := by
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦ schattenNorm 1 A) := by
    rw [continuous_iff_continuousAt]
    intro A
    let toCLM : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ]
        (EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :=
      { toFun := fun M ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) M
        map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)) M N
        map_smul' := fun r M ↦ by
          have heq : r • M = (r : 𝕜) • M := by
            ext i j; simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
          rw [heq, map_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)) (r : 𝕜) M,
            RCLike.real_smul_eq_coe_smul (K := 𝕜), RingHom.id_apply] }
    have hsp : Continuous (fun B : Matrix (Fin n) (Fin n) 𝕜 ↦ ‖B - A‖) := by
      have hfn : (fun B : Matrix (Fin n) (Fin n) 𝕜 ↦ ‖B - A‖) =
          fun B ↦ ‖toCLM (B - A)‖ := by
        ext B; exact (Matrix.l2_opNorm_toEuclideanCLM (B - A)).symm
      rw [hfn]
      exact continuous_norm.comp
        (toCLM.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    have hlim : Tendsto (fun B : Matrix (Fin n) (Fin n) 𝕜 ↦ (n : ℝ) * ‖B - A‖) (𝓝 A) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hsp.tendsto A)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun B ↦ ?_) hlim)
    have h1 := schattenNorm_add_le (le_rfl : (1 : ℝ) ≤ 1) (B - A) A
    have h2 := schattenNorm_add_le (le_rfl : (1 : ℝ) ≤ 1) (A - B) B
    rw [sub_add_cancel] at h1 h2
    have hneg : schattenNorm 1 (A - B) = schattenNorm 1 (B - A) := by
      rw [← neg_sub, ← neg_one_smul 𝕜 (B - A), schattenNorm_smul zero_lt_one, norm_neg,
        norm_one, one_mul]
    have hle : |schattenNorm 1 B - schattenNorm 1 A| ≤ schattenNorm 1 (B - A) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [Real.norm_eq_abs, Fintype.card_fin, div_one, Real.rpow_one] using
      hle.trans (schattenNorm_le_card_rpow_mul_l2_opNorm zero_lt_one (B - A))
  exact isClosed_le hcont continuous_const

/-- For any square matrix whose spectral norm is at most `1`, the Frobenius norm is at most `n`. -/
theorem frobenius_norm_le_card_of_opNorm_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : ‖A‖ ≤ 1) :
    open scoped Matrix.Norms.Frobenius in ‖A‖ ≤ (n : ℝ) := by
  have hentry (i j : Fin n) : ‖A i j‖ ≤ 1 := (Matrix.norm_apply_le_l2_opNorm A i j).trans hA
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  open scoped Matrix.Norms.Frobenius in
  simp only [Real.rpow_two]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) ≤ (n : ℝ) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2)
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (n : ℝ) ^ 2 := by simp [sq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))

private lemma l2_opNorm_le_schattenNorm_one_of_isHermitian {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ‖A‖ ≤ schattenNorm 1 A := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues, IsHermitian.schattenNorm_one_eq_sum_abs_eigenvalues hA]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (hA.eigenvalues j)) (Finset.mem_univ i)

/-- Frobenius norm bound `‖A‖ ≤ n` on `Matrix.SymmFrobenius (Fin n)` when `‖A.toMatrix‖ ≤ 1`. -/
theorem symmFrobenius_norm_le_card_of_opNorm_le_one {n : ℕ} {A : Matrix.SymmFrobenius (Fin n)}
    (hA : ‖A.toMatrix‖ ≤ 1) : ‖A‖ ≤ (n : ℝ) := by
  have hentry (i j : Fin n) : |A.toMatrix i j| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm A.toMatrix i j).trans hA
  rw [Matrix.SymmFrobenius.norm_eq_sqrt_sum_sq]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, A.toMatrix i j ^ 2) ≤ (n : ℝ) ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, A.toMatrix i j ^ 2)
        = ∑ i : Fin n, ∑ j : Fin n, |A.toMatrix i j| ^ 2 := by simp [sq_abs]
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = (n : ℝ) ^ 2 := by simp [sq]
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))

/-- Frobenius norm bound `‖A‖ ≤ n` on `Matrix.HermFrobenius (Fin n)` when `‖A.toMatrix‖ ≤ 1`. -/
theorem hermFrobenius_norm_le_card_of_opNorm_le_one {n : ℕ} {A : Matrix.HermFrobenius (Fin n)}
    (hA : ‖A.toMatrix‖ ≤ 1) : ‖A‖ ≤ (n : ℝ) := by
  have hentry (i j : Fin n) : ‖A.toMatrix i j‖ ≤ 1 :=
    (Matrix.norm_apply_le_l2_opNorm A.toMatrix i j).trans hA
  have hsq : ‖A‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
    calc (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A.toMatrix i j))
        = ∑ i : Fin n, ∑ j : Fin n, ‖A.toMatrix i j‖ ^ 2 := by simp [Complex.sq_norm]
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (n : ℝ) ^ 2 := by simp [sq]
  exact (Real.sqrt_sq (norm_nonneg A)) ▸
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg n))

/-- The zero matrix lies in `ballOneReal n`. -/
theorem zero_mem_ballOneReal (n : ℕ) : (0 : Matrix.SymmFrobenius (Fin n)) ∈ ballOneReal n := by
  rw [mem_ballOneReal_iff, map_zero, schattenNorm_zero zero_lt_one]
  exact zero_le_one

/-- `ballOneReal n` is convex. -/
theorem convex_ballOneReal (n : ℕ) : Convex ℝ (ballOneReal n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_ballOneReal_iff, map_add, map_smul, map_smul]
  exact convex_schattenNorm_one_le_one hX hY ha hb hab

/-- `ballOneReal n` is closed in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isClosed_ballOneReal (n : ℕ) : IsClosed (ballOneReal n) :=
  isClosed_schattenNorm_one_le_one.preimage Matrix.SymmFrobenius.continuous_toMatrix

/-- `ballOneReal n` is compact in `Matrix.SymmFrobenius (Fin n)`. -/
theorem isCompact_ballOneReal (n : ℕ) : IsCompact (ballOneReal n) := by
  refine (isCompact_closedBall (0 : Matrix.SymmFrobenius (Fin n)) (n : ℝ)).of_isClosed_subset
    (isClosed_ballOneReal n) fun A hA ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact symmFrobenius_norm_le_card_of_opNorm_le_one
    ((l2_opNorm_le_schattenNorm_one_of_isHermitian A.isHermitian_toMatrix).trans hA)

/-- The zero matrix lies in `ballOneHermitian n`. -/
theorem zero_mem_ballOneHermitian (n : ℕ) :
    (0 : Matrix.HermFrobenius (Fin n)) ∈ ballOneHermitian n := by
  rw [mem_ballOneHermitian_iff, map_zero, schattenNorm_zero zero_lt_one]
  exact zero_le_one

/-- `ballOneHermitian n` is convex. -/
theorem convex_ballOneHermitian (n : ℕ) : Convex ℝ (ballOneHermitian n) := by
  intro X hX Y hY a b ha hb hab
  rw [mem_ballOneHermitian_iff, map_add, map_smul, map_smul]
  exact convex_schattenNorm_one_le_one hX hY ha hb hab

/-- `ballOneHermitian n` is closed in `Matrix.HermFrobenius (Fin n)`. -/
theorem isClosed_ballOneHermitian (n : ℕ) : IsClosed (ballOneHermitian n) :=
  isClosed_schattenNorm_one_le_one.preimage Matrix.HermFrobenius.continuous_toMatrix

/-- `ballOneHermitian n` is compact in `Matrix.HermFrobenius (Fin n)`. -/
theorem isCompact_ballOneHermitian (n : ℕ) : IsCompact (ballOneHermitian n) := by
  refine (isCompact_closedBall (0 : Matrix.HermFrobenius (Fin n)) (n : ℝ)).of_isClosed_subset
    (isClosed_ballOneHermitian n) fun A hA ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact hermFrobenius_norm_le_card_of_opNorm_le_one
    ((l2_opNorm_le_schattenNorm_one_of_isHermitian A.isHermitian_toMatrix).trans hA)

end UnitBalls

end Papers.arxiv_2309_14958
