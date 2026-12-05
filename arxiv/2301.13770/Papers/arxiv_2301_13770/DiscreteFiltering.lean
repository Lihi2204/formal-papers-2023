module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toby van Gastelen, Wouter Edeling, Benjamin
   Sanderse, "Energy-Conserving Neural Network for Turbulence Closure Modeling",
   arXiv:2301.13770, https://arxiv.org/abs/2301.13770. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13770.Discretization
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Volume-Weighted Discrete Filtering, Reconstruction, and Orthogonal Energy Decomposition

Formalizes Sections 2.3–2.6 and Appendix A of van Gastelen, Edeling, and
Sanderse (`arXiv:2301.13770`), proving projection, adjointness, inner-product isometry,
resolved/SGS orthogonality, energy decomposition, and momentum invariance for arbitrary
non-uniform coarse-fine cell partitions, plus specialization to uniform `I × J` grids.

## Main declarations

- Partition operators: `coarseVolumes`, `overlapMatrix`, `filterMatrix`, `reconMatrix`,
  `sgsContent`, `closureTerm`.
- Filter & projection laws: `filterMatrix_mul_reconMatrix`, `proj_pow_filterMatrix_mul`,
  `filterMatrix_mulVec_sgsContent`, `diagonal_coarseVolumes_mul_filterMatrix_mul_inv`.
- Energy decomposition & momentum invariance: `weightedInner_recon`,
  `weightedInner_recon_sgsContent`, `discreteEnergy_decomp`, `hasDerivAt_discreteEnergy_decomp`,
  `one_eq_recon_mulVec_one`, `discreteMomentum_filter`, `filtered_ode_hasDerivAt`,
  `discreteMomentum_closureTerm`.
- Uniform subdivision specialization: `uniformOwner`, `coarseVolumes_uniformOwner`,
  `filterMatrix_uniformOwner_mulVec`.

## Source correspondence

- `sections/methodology.tex` & `appendices/filter_properties.tex`:
  - , : `overlapMatrix`, `filterMatrix`, `reconMatrix`.
  - : `filterMatrix_mul_reconMatrix`, `proj_pow_filterMatrix_mul`.
  - , : `sgsContent`,
    `filterMatrix_mulVec_sgsContent`.
  - : `closureTerm`, `filtered_ode_hasDerivAt`.
  - : `weightedInner_recon`.
  - , :
    `weightedInner_recon_sgsContent`, `discreteEnergy_decomp`, `hasDerivAt_discreteEnergy_decomp`.
  - , : `discreteMomentum_filter`,
    `discreteMomentum_closureTerm`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2301_13770

section PartitionFiltering

variable {ιc ιf : Type*}

/-- Coarse cell volume `Ω_i = ∑_{owner k = i} ω_k` induced by fine cell volumes `ω` and cell
ownership map `owner : ιf → ιc`. -/
def coarseVolumes [Fintype ιf] [DecidableEq ιc] (owner : ιf → ιc) (ω : ιf → ℝ) (i : ιc) : ℝ :=
  ∑ k : ιf, if owner k = i then ω k else 0

lemma coarseVolumes_def [Fintype ιf] [DecidableEq ιc] (owner : ιf → ιc) (ω : ιf → ℝ)
    (i : ιc) :
    coarseVolumes owner ω i = ∑ k : ιf, if owner k = i then ω k else 0 := by rfl

theorem coarseVolumes_pos [Fintype ιf] [DecidableEq ιc] {owner : ιf → ιc} {ω : ιf → ℝ}
    (hω : ∀ k, 0 < ω k) (hsurj : Function.Surjective owner) (i : ιc) :
    0 < coarseVolumes owner ω i := by
  obtain ⟨k₀, hk₀⟩ := hsurj i
  rw [coarseVolumes_def]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, by simp [hk₀, hω k₀]⟩
  split_ifs
  · exact (hω k).le
  · exact le_rfl

/-- Overlap matrix `O ∈ ℝ^{ιc × ιf}` with `O_{ik} = 1` iff fine cell `k` belongs to coarse cell
`i`. -/
def overlapMatrix [DecidableEq ιc] (owner : ιf → ιc) : Matrix ιc ιf ℝ :=
  Matrix.of fun i k ↦ if owner k = i then 1 else 0

lemma overlapMatrix_def [DecidableEq ιc] (owner : ιf → ιc) :
    overlapMatrix owner = Matrix.of fun i k ↦ if owner k = i then 1 else 0 := by rfl

@[simp, grind =]
theorem overlapMatrix_apply [DecidableEq ιc] (owner : ιf → ιc) (i : ιc) (k : ιf) :
    overlapMatrix owner i k = if owner k = i then 1 else 0 := by rfl

/-- Piecewise-constant reconstruction operator `R = Oᵀ ∈ ℝ^{ιf × ιc}`. -/
def reconMatrix [DecidableEq ιc] (owner : ιf → ιc) : Matrix ιf ιc ℝ :=
  (overlapMatrix owner)ᵀ

lemma reconMatrix_def [DecidableEq ιc] (owner : ιf → ιc) :
    reconMatrix owner = (overlapMatrix owner)ᵀ := by rfl

@[simp, grind =]
theorem reconMatrix_apply [DecidableEq ιc] (owner : ιf → ιc) (k : ιf) (i : ιc) :
    reconMatrix owner k i = if owner k = i then 1 else 0 := by rfl

@[simp, grind =]
theorem reconMatrix_mulVec_apply [Fintype ιc] [DecidableEq ιc] (owner : ιf → ιc)
    (a : ιc → ℝ) (k : ιf) :
    (reconMatrix owner *ᵥ a) k = a (owner k) := by
  simp only [Matrix.mulVec, dotProduct, reconMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Reconstructing the coarse all-ones vector recovers the fine all-ones vector:
`1_ω = R 1_Ω`. -/
theorem one_eq_recon_mulVec_one [Fintype ιc] [DecidableEq ιc] (owner : ιf → ιc) :
    (fun _ : ιf ↦ (1 : ℝ)) = reconMatrix owner *ᵥ (fun _ : ιc ↦ (1 : ℝ)) := by
  ext k
  simp [reconMatrix_mulVec_apply]

/-- Volume-weighted discrete spatial averaging filter `W = Ω⁻¹ O ω ∈ ℝ^{ιc × ιf}`. -/
noncomputable def filterMatrix [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) : Matrix ιc ιf ℝ :=
  Matrix.diagonal (fun i ↦ (coarseVolumes owner ω i)⁻¹) *
    overlapMatrix owner * Matrix.diagonal ω

lemma filterMatrix_def [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) :
    filterMatrix owner ω =
      Matrix.diagonal (fun i ↦ (coarseVolumes owner ω i)⁻¹) *
        overlapMatrix owner * Matrix.diagonal ω := by rfl

@[simp, grind =]
theorem filterMatrix_apply [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (i : ιc) (k : ιf) :
    filterMatrix owner ω i k = if owner k = i then ω k / coarseVolumes owner ω i else 0 := by
  rw [filterMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul]
  simp only [Matrix.mul_diagonal, overlapMatrix_apply]
  by_cases h : owner k = i <;> simp [h, div_eq_inv_mul, mul_comm]

@[simp, grind =]
theorem filterMatrix_mulVec_apply [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (u : ιf → ℝ) (i : ιc) :
    (filterMatrix owner ω *ᵥ u) i =
      (∑ k : ιf, if owner k = i then ω k * u k else 0) / coarseVolumes owner ω i := by
  simp only [Matrix.mulVec, dotProduct, filterMatrix_apply]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

/-- Right-inverse property of the filter/reconstruction pair: `W R = I` when every coarse cell
has nonzero total volume. -/
theorem filterMatrix_mul_reconMatrix [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) :
    filterMatrix owner ω * reconMatrix owner = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [filterMatrix_apply, reconMatrix_apply, ite_true]
    have hsum : ∑ k : ιf, (if owner k = i then ω k / coarseVolumes owner ω i else 0) *
        (if owner k = i then 1 else 0) =
        (∑ k : ιf, if owner k = i then ω k else 0) / coarseVolumes owner ω i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hsum, ← coarseVolumes_def, div_self (hΩ i)]
  · simp only [filterMatrix_apply, reconMatrix_apply, ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : owner k = i
    · simp [hki, hij]
    · simp [hki]

/-- Projection invariance: `(W R)^p W = W` for every `p : ℕ`. -/
theorem proj_pow_filterMatrix_mul [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (p : ℕ) :
    (filterMatrix owner ω * reconMatrix owner) ^ p * filterMatrix owner ω =
      filterMatrix owner ω := by
  rw [filterMatrix_mul_reconMatrix hΩ, one_pow, Matrix.one_mul]

/-- Adjoint relation between filter and reconstruction: `Ω W ω⁻¹ = Rᵀ` when
`∀ i, Ω_i ≠ 0` and `∀ k, ω_k ≠ 0`. -/
theorem diagonal_coarseVolumes_mul_filterMatrix_mul_inv [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] {owner : ιf → ιc} {ω : ιf → ℝ}
    (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (hω : ∀ k, ω k ≠ 0) :
    Matrix.diagonal (coarseVolumes owner ω) * filterMatrix owner ω *
        (Matrix.diagonal ω)⁻¹ = (reconMatrix owner)ᵀ := by
  ext i k
  rw [reconMatrix_def, Matrix.transpose_transpose]
  have hinv : (Matrix.diagonal ω)⁻¹ = Matrix.diagonal (fun k ↦ (ω k)⁻¹) := by
    let u : (ιf → ℝ)ˣ :=
      ⟨ω, fun k ↦ (ω k)⁻¹, funext fun k ↦ mul_inv_cancel₀ (hω k),
        funext fun k ↦ inv_mul_cancel₀ (hω k)⟩
    rw [Matrix.inv_diagonal]
    exact congrArg Matrix.diagonal (Ring.inverse_unit u)
  rw [hinv, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [filterMatrix_apply, overlapMatrix_apply]
  by_cases hki : owner k = i
  · simp only [hki, ite_true]
    have hΩi := hΩ i
    have hωk := hω k
    field_simp
  · simp [hki]

/-- Mass-matrix intertwiner without inverting `ω`: `Ω W = Rᵀ ω` whenever `∀ i, Ω_i ≠ 0`. -/
theorem diagonal_coarseVolumes_mul_filterMatrix [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] {owner : ιf → ιc} {ω : ιf → ℝ}
    (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) :
    Matrix.diagonal (coarseVolumes owner ω) * filterMatrix owner ω =
      (reconMatrix owner)ᵀ * Matrix.diagonal ω := by
  ext i k
  rw [reconMatrix_def, Matrix.transpose_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [filterMatrix_apply, overlapMatrix_apply]
  by_cases hki : owner k = i
  · simp only [hki, ite_true, one_mul, mul_div_cancel₀ _ (hΩ i)]
  · simp [hki]

/-- Subgrid-scale (SGS) content `u' = u - R (W u)`. -/
noncomputable def sgsContent [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (u : ιf → ℝ) : ιf → ℝ :=
  u - reconMatrix owner *ᵥ (filterMatrix owner ω *ᵥ u)

lemma sgsContent_def [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (u : ιf → ℝ) :
    sgsContent owner ω u = u - reconMatrix owner *ᵥ (filterMatrix owner ω *ᵥ u) := by rfl

@[simp, grind =]
theorem sgsContent_apply [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (u : ιf → ℝ) (k : ιf) :
    sgsContent owner ω u k = u k - (filterMatrix owner ω *ᵥ u) (owner k) := by
  simp only [sgsContent_def, Pi.sub_apply, reconMatrix_mulVec_apply]

/-- Linear-map version of `sgsContent` showing `u' = (I - R W) u`. -/
theorem sgsContent_eq_sub_mulVec [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    (owner : ιf → ιc) (ω : ιf → ℝ) (u : ιf → ℝ) :
    sgsContent owner ω u = (1 - reconMatrix owner * filterMatrix owner ω) *ᵥ u := by
  rw [sgsContent_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Reynolds filter annihilation of SGS content: `W u' = 0`. -/
theorem filterMatrix_mulVec_sgsContent [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (u : ιf → ℝ) :
    filterMatrix owner ω *ᵥ sgsContent owner ω u = 0 := by
  rw [sgsContent_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, filterMatrix_mul_reconMatrix hΩ,
    Matrix.one_mulVec, sub_self]

/-- Conservation of the weighted inner product under piecewise-constant reconstruction:
`(R ā, R b̄)_ω = (ā, b̄)_Ω`. -/
theorem weightedInner_recon [Fintype ιc] [Fintype ιf] [DecidableEq ιc]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (a b : ιc → ℝ) :
    weightedInner ω (reconMatrix owner *ᵥ a) (reconMatrix owner *ᵥ b) =
      weightedInner (coarseVolumes owner ω) a b := by
  classical
  rw [weightedInner_eq_dotProduct_diagonal, weightedInner_eq_dotProduct_diagonal]
  calc
    (reconMatrix owner *ᵥ a) ⬝ᵥ (Matrix.diagonal ω *ᵥ (reconMatrix owner *ᵥ b))
        = (a ᵥ* (reconMatrix owner)ᵀ) ⬝ᵥ (Matrix.diagonal ω *ᵥ (reconMatrix owner *ᵥ b)) := by
          rw [Matrix.vecMul_transpose]
    _ = a ⬝ᵥ ((reconMatrix owner)ᵀ *ᵥ (Matrix.diagonal ω *ᵥ (reconMatrix owner *ᵥ b))) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = a ⬝ᵥ (((reconMatrix owner)ᵀ * Matrix.diagonal ω) *ᵥ (reconMatrix owner *ᵥ b)) := by
          rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ ((Matrix.diagonal (coarseVolumes owner ω) * filterMatrix owner ω) *ᵥ
          (reconMatrix owner *ᵥ b)) := by
          rw [diagonal_coarseVolumes_mul_filterMatrix hΩ]
    _ = a ⬝ᵥ (Matrix.diagonal (coarseVolumes owner ω) *ᵥ
          ((filterMatrix owner ω * reconMatrix owner) *ᵥ b)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ (Matrix.diagonal (coarseVolumes owner ω) *ᵥ b) := by
          rw [filterMatrix_mul_reconMatrix hΩ, Matrix.one_mulVec]

/-- Orthogonality of resolved reconstruction `R ū` and SGS content `u'` in the fine weighted
inner product: `(R ū, u')_ω = 0`. -/
theorem weightedInner_recon_sgsContent [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (u : ιf → ℝ) :
    weightedInner ω (reconMatrix owner *ᵥ (filterMatrix owner ω *ᵥ u))
      (sgsContent owner ω u) = 0 := by
  rw [weightedInner_eq_dotProduct_diagonal]
  calc
    (reconMatrix owner *ᵥ (filterMatrix owner ω *ᵥ u)) ⬝ᵥ
        (Matrix.diagonal ω *ᵥ sgsContent owner ω u)
        = ((filterMatrix owner ω *ᵥ u) ᵥ* (reconMatrix owner)ᵀ) ⬝ᵥ
            (Matrix.diagonal ω *ᵥ sgsContent owner ω u) := by
          rw [Matrix.vecMul_transpose]
    _ = (filterMatrix owner ω *ᵥ u) ⬝ᵥ ((reconMatrix owner)ᵀ *ᵥ
            (Matrix.diagonal ω *ᵥ sgsContent owner ω u)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = (filterMatrix owner ω *ᵥ u) ⬝ᵥ
          (((reconMatrix owner)ᵀ * Matrix.diagonal ω) *ᵥ sgsContent owner ω u) := by
          rw [Matrix.mulVec_mulVec]
    _ = (filterMatrix owner ω *ᵥ u) ⬝ᵥ
          ((Matrix.diagonal (coarseVolumes owner ω) * filterMatrix owner ω) *ᵥ
            sgsContent owner ω u) := by
          rw [diagonal_coarseVolumes_mul_filterMatrix hΩ]
    _ = (filterMatrix owner ω *ᵥ u) ⬝ᵥ
          (Matrix.diagonal (coarseVolumes owner ω) *ᵥ
            (filterMatrix owner ω *ᵥ sgsContent owner ω u)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = 0 := by
          rw [filterMatrix_mulVec_sgsContent hΩ, Matrix.mulVec_zero, dotProduct_zero]

/-- Orthogonal kinetic-energy decomposition into resolved and subgrid-scale energies:
`E_h(u) = Ē_h(W u) + E'_h(u')`. -/
theorem discreteEnergy_decomp [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (u : ιf → ℝ) :
    discreteEnergy ω u =
      discreteEnergy (coarseVolumes owner ω) (filterMatrix owner ω *ᵥ u) +
        discreteEnergy ω (sgsContent owner ω u) := by
  let ures := reconMatrix owner *ᵥ (filterMatrix owner ω *ᵥ u)
  let up := sgsContent owner ω u
  have hu : u = ures + up := by
    simp [ures, up, sgsContent_def]
  have hnorm : weightedNormSq ω u =
      weightedNormSq ω ures + 2 * weightedInner ω ures up + weightedNormSq ω up := by
    rw [hu, weightedNormSq_def, weightedInner_add_left, weightedInner_add_right,
      weightedInner_add_right, weightedInner_comm ω up ures]
    simp only [weightedNormSq_def]
    ring
  have horth : weightedInner ω ures up = 0 := weightedInner_recon_sgsContent hΩ u
  have hisom : weightedNormSq ω ures =
      weightedNormSq (coarseVolumes owner ω) (filterMatrix owner ω *ᵥ u) := by
    rw [weightedNormSq_def, weightedNormSq_def]
    exact weightedInner_recon hΩ _ _
  rw [discreteEnergy_def, discreteEnergy_def, discreteEnergy_def, hnorm, horth, hisom]
  ring

/-- Time-derivative decomposition of total discrete energy into resolved and SGS energy rates:
`dE_h/dt = (ū, d ū/dt)_Ω + (u', d u'/dt)_ω`. -/
theorem hasDerivAt_discreteEnergy_decomp [Fintype ιc] [Fintype ιf]
    [DecidableEq ιc] [DecidableEq ιf] {owner : ιf → ιc} {ω : ιf → ℝ}
    (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) {u : ℝ → ιf → ℝ} {u' : ιf → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ ↦ discreteEnergy ω (u τ))
      (weightedInner (coarseVolumes owner ω) (filterMatrix owner ω *ᵥ u t)
          (filterMatrix owner ω *ᵥ u') +
        weightedInner ω (sgsContent owner ω (u t)) (sgsContent owner ω u')) t := by
  have hres : HasDerivAt (fun τ ↦ filterMatrix owner ω *ᵥ u τ)
      (filterMatrix owner ω *ᵥ u') t := by
    let L : (ιf → ℝ) →L[ℝ] (ιc → ℝ) :=
      (Matrix.mulVecLin (filterMatrix owner ω)).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt t hu
  have hsgs : HasDerivAt (fun τ ↦ sgsContent owner ω (u τ))
      (sgsContent owner ω u') t := by
    let L : (ιf → ℝ) →L[ℝ] (ιf → ℝ) :=
      (Matrix.mulVecLin (1 - reconMatrix owner * filterMatrix owner ω)).toContinuousLinearMap
    have heq : (fun τ ↦ sgsContent owner ω (u τ)) = fun τ ↦ L (u τ) := by
      ext τ k
      exact congrFun (sgsContent_eq_sub_mulVec owner ω (u τ)) k
    have heq' : sgsContent owner ω u' = L u' := sgsContent_eq_sub_mulVec owner ω u'
    rw [heq, heq']
    exact L.hasFDerivAt.comp_hasDerivAt t hu
  have hsum := (hasDerivAt_discreteEnergy (ξ := coarseVolumes owner ω) hres).add
    (hasDerivAt_discreteEnergy (ξ := ω) hsgs)
  have hfun : (fun τ ↦ discreteEnergy ω (u τ)) =
      fun τ ↦ discreteEnergy (coarseVolumes owner ω) (filterMatrix owner ω *ᵥ u τ) +
        discreteEnergy ω (sgsContent owner ω (u τ)) := by
    ext τ
    exact discreteEnergy_decomp hΩ (u τ)
  rw [hfun]
  exact hsum

/-- Discrete momentum invariance upon filtering: `(1_ω, u)_ω = (1_Ω, W u)_Ω`. -/
theorem discreteMomentum_filter [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0) (u : ιf → ℝ) :
    discreteMomentum ω u =
      discreteMomentum (coarseVolumes owner ω) (filterMatrix owner ω *ᵥ u) := by
  rw [discreteMomentum_def, discreteMomentum_def, weightedInner_eq_dotProduct_diagonal,
    weightedInner_eq_dotProduct_diagonal]
  calc
    (fun _ : ιf ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal ω *ᵥ u)
        = (reconMatrix owner *ᵥ (fun _ : ιc ↦ (1 : ℝ))) ⬝ᵥ (Matrix.diagonal ω *ᵥ u) := by
          rw [← one_eq_recon_mulVec_one]
    _ = ((fun _ : ιc ↦ (1 : ℝ)) ᵥ* (reconMatrix owner)ᵀ) ⬝ᵥ (Matrix.diagonal ω *ᵥ u) := by
          rw [Matrix.vecMul_transpose]
    _ = (fun _ : ιc ↦ (1 : ℝ)) ⬝ᵥ
          ((reconMatrix owner)ᵀ *ᵥ (Matrix.diagonal ω *ᵥ u)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = (fun _ : ιc ↦ (1 : ℝ)) ⬝ᵥ
          (((reconMatrix owner)ᵀ * Matrix.diagonal ω) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec]
    _ = (fun _ : ιc ↦ (1 : ℝ)) ⬝ᵥ
          ((Matrix.diagonal (coarseVolumes owner ω) * filterMatrix owner ω) *ᵥ u) := by
          rw [diagonal_coarseVolumes_mul_filterMatrix hΩ]
    _ = (fun _ : ιc ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.diagonal (coarseVolumes owner ω) *ᵥ (filterMatrix owner ω *ᵥ u)) := by
          rw [← Matrix.mulVec_mulVec]

/-- Exact discrete closure term `c(u) = W f_h(u) - f_H(W u)`. -/
def closureTerm [Fintype ιf] (W : Matrix ιc ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (f_H : (ιc → ℝ) → (ιc → ℝ)) (u : ιf → ℝ) : ιc → ℝ :=
  W *ᵥ f_h u - f_H (W *ᵥ u)

lemma closureTerm_def [Fintype ιf] (W : Matrix ιc ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (f_H : (ιc → ℝ) → (ιc → ℝ)) (u : ιf → ℝ) :
    closureTerm W f_h f_H u = W *ᵥ f_h u - f_H (W *ᵥ u) := by rfl

/-- Exact filtered ODE evolution: if `u` solves `du/dt = f_h(u)`, then `ū = W u` satisfies
`d ū/dt = f_H(ū) + c(u)`. -/
theorem filtered_ode_hasDerivAt [Fintype ιf] (W : Matrix ιc ιf ℝ) (f_h : (ιf → ℝ) → (ιf → ℝ))
    (f_H : (ιc → ℝ) → (ιc → ℝ)) {u : ℝ → ιf → ℝ} {t : ℝ}
    (hu : HasDerivAt u (f_h (u t)) t) :
    HasDerivAt (fun τ ↦ W *ᵥ u τ)
      (f_H (W *ᵥ u t) + closureTerm W f_h f_H (u t)) t := by
  let L : (ιf → ℝ) →L[ℝ] (ιc → ℝ) := (Matrix.mulVecLin W).toContinuousLinearMap
  have hd := (L.hasFDerivAt.comp t hu.hasFDerivAt).hasDerivAt
  have heq : f_H (W *ᵥ u t) + closureTerm W f_h f_H (u t) = W *ᵥ f_h (u t) := by
    rw [closureTerm_def, add_sub_cancel]
  simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, heq] using hd

/-- Conservation of momentum by the exact closure term: if both fine and coarse operators
conserve momentum, then `(1_Ω, c(u))_Ω = 0`. -/
theorem discreteMomentum_closureTerm [Fintype ιc] [Fintype ιf] [DecidableEq ιc] [DecidableEq ιf]
    {owner : ιf → ιc} {ω : ιf → ℝ} (hΩ : ∀ i, coarseVolumes owner ω i ≠ 0)
    {f_h : (ιf → ℝ) → (ιf → ℝ)} {f_H : (ιc → ℝ) → (ιc → ℝ)} {u : ιf → ℝ}
    (hh : discreteMomentum ω (f_h u) = 0)
    (hH : discreteMomentum (coarseVolumes owner ω) (f_H (filterMatrix owner ω *ᵥ u)) = 0) :
    discreteMomentum (coarseVolumes owner ω)
      (closureTerm (filterMatrix owner ω) f_h f_H u) = 0 := by
  rw [closureTerm_def, discreteMomentum_def, weightedInner_sub_right]
  have h1 : weightedInner (coarseVolumes owner ω) (fun _ ↦ 1)
      (filterMatrix owner ω *ᵥ f_h u) = 0 := by
    rw [← discreteMomentum_def, ← discreteMomentum_filter hΩ, hh]
  rw [h1, ← discreteMomentum_def, hH, sub_zero]

end PartitionFiltering

/-! ### Uniform Subdivided 1D Grid (`N = I * J`) Specialization -/

section UniformGrid

/-- Canonical ownership map `Fin (I * J) → Fin I` partitioning a 1D fine grid into `I` contiguous
coarse cells of `J` fine subcells each. -/
def uniformOwner (I J : ℕ) : Fin (I * J) → Fin I :=
  fun k ↦ (finProdFinEquiv.symm k).1

lemma uniformOwner_def (I J : ℕ) :
    uniformOwner I J = fun k ↦ (finProdFinEquiv.symm k).1 := by rfl

theorem uniformOwner_surjective (I : ℕ) {J : ℕ} (hJ : 0 < J) :
    Function.Surjective (uniformOwner I J) := fun i ↦ by
  refine ⟨finProdFinEquiv (i, ⟨0, hJ⟩), ?_⟩
  simp [uniformOwner_def]

/-- On a uniform fine grid with spacing `h`, every coarse cell of `J` subcells has volume
`J * h`. -/
theorem coarseVolumes_uniformOwner (I J : ℕ) (h : ℝ) :
    coarseVolumes (uniformOwner I J) (fun _ ↦ h) = fun _ ↦ (J : ℝ) * h := by
  ext i
  rw [coarseVolumes_def]
  have hsum : (∑ k : Fin (I * J), if uniformOwner I J k = i then h else 0) =
      ∑ p : Fin I × Fin J, if p.1 = i then h else 0 := by
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
    simp [uniformOwner_def]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin I, (∑ _ : Fin J, if a = i then h else 0) =
      if a = i then (J : ℝ) * h else 0 := fun a ↦ by
    by_cases ha : a = i
    · simp [ha, Finset.sum_const, nsmul_eq_mul]
    · simp [ha]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- On a uniform subdivided grid (`J > 0`, `h > 0`), the filter matrix computes the arithmetic
mean over the `J` fine subcells inside each coarse cell `i`. -/
theorem filterMatrix_uniformOwner_mulVec (I : ℕ) {J : ℕ} (hJ : 0 < J) {h : ℝ} (hh : h ≠ 0)
    (u : Fin (I * J) → ℝ) (i : Fin I) :
    (filterMatrix (uniformOwner I J) (fun _ ↦ h) *ᵥ u) i =
      (∑ j : Fin J, u (finProdFinEquiv (i, j))) / (J : ℝ) := by
  rw [filterMatrix_mulVec_apply, coarseVolumes_uniformOwner]
  have hsum : (∑ k : Fin (I * J), if uniformOwner I J k = i then h * u k else 0) =
      h * ∑ j : Fin J, u (finProdFinEquiv (i, j)) := by
    have heq : (∑ k : Fin (I * J), if uniformOwner I J k = i then h * u k else 0) =
        ∑ p : Fin I × Fin J, if p.1 = i then h * u (finProdFinEquiv p) else 0 := by
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k ↦ ?_
      simp only [uniformOwner_def, finProdFinEquiv.apply_symm_apply]
    rw [heq, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin I,
        (∑ j : Fin J, if a = i then h * u (finProdFinEquiv (a, j)) else 0) =
          if a = i then h * ∑ j : Fin J, u (finProdFinEquiv (i, j)) else 0 := fun a ↦ by
      by_cases ha : a = i
      · subst ha
        simp [Finset.mul_sum]
      · simp [ha]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  have hJr : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  field_simp

end UniformGrid

end Papers.arxiv_2301_13770
