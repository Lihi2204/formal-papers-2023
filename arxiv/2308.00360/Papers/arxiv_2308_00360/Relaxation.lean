module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Papers.arxiv_2308_00360.Formulation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Blockwise Gradient and Affine Decomposition of the QSAP Objective

Lean 4 formalization of the Euclidean gradient and blockwise affine decomposition in Section 3 of
Yukai Zheng, Weikun Chen, and Qingna Li,
*An Efficient Algorithm for Computational Protein Design Problem*
(`arXiv:2308.00360v1`, 2023-08-01, CC0 1.0, `https://arxiv.org/abs/2308.00360`).

When `B` is symmetric and block-hollow, `qsapObj a B` is affine in each block slice
`x^{(i)} = blockVec x i`, decomposing as `blockGrad a B x i ⬝ᵥ blockVec x i + blockRest a B x i`,
where both `blockGrad a B x i` and `blockRest a B x i` depend only on blocks `j ≠ i`.

## Main declarations

- `Papers.arxiv_2308_00360.blockGrad`, `Papers.arxiv_2308_00360.blockGrad_def`,
  `Papers.arxiv_2308_00360.blockGrad_apply`.
- `Papers.arxiv_2308_00360.blockRest`, `Papers.arxiv_2308_00360.blockRest_def`.
- `Papers.arxiv_2308_00360.blockGrad_blockUpdate_same`,
  `Papers.arxiv_2308_00360.blockRest_blockUpdate_same`,
  `Papers.arxiv_2308_00360.blockGrad_eq_add_mulVec`,
  `Papers.arxiv_2308_00360.hasGradientAt_qsapObj`.
- `Papers.arxiv_2308_00360.qsapObj_eq_blockGrad_dot_add_blockRest`,
  `Papers.arxiv_2308_00360.qsapObj_blockUpdate`,
  `Papers.arxiv_2308_00360.qsapObj_blockUpdate_add_smul`,
  `Papers.arxiv_2308_00360.blockUpdateAffineMap`.

## Source correspondence

Source file: `interactnlmsample.tex` (`arXiv:2308.00360v1`):

- Section 3, Proposition 1, eqs. `\label{derivative}`, `\label{function}`:
  - Block gradient $\nabla_{x^{(i)}} f(x) = a^{(i)} + \sum_{j \ne i} B_{ij} x^{(j)}$:
    `blockGrad`, `blockGrad_blockUpdate_same`, `blockGrad_eq_add_mulVec`, `hasGradientAt_qsapObj`.
  - Remainder $f_{-i}(x^{(-i)})$ and blockwise affine decomposition
    $f(x) = \nabla_{x^{(i)}} f(x)^\top x^{(i)} + f_{-i}(x^{(-i)})$:
    `blockRest`, `blockRest_blockUpdate_same`, `qsapObj_eq_blockGrad_dot_add_blockRest`,
    `qsapObj_blockUpdate`, `qsapObj_blockUpdate_add_smul`, `blockUpdateAffineMap`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2308_00360

/-! ### Blockwise Gradient and Affine Decomposition -/

section BlockDecomposition

variable {ι : Type*} {κ : ι → Type*}

/-- The `i`-th block gradient $\nabla_{x^{(i)}} f(x) = a^{(i)} + \sum_{j \ne i} B_{ij} x^{(j)}$. -/
noncomputable def blockGrad [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) : κ i → ℝ :=
  fun r ↦ a ⟨i, r⟩ + ∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockGrad`. -/
theorem blockGrad_def [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) :
    blockGrad a B x i =
      fun r ↦ a ⟨i, r⟩ + ∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩ := rfl

/-- Coordinate evaluation of `Papers.arxiv_2308_00360.blockGrad`. -/
@[simp, grind =]
lemma blockGrad_apply [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) (r : κ i) :
    blockGrad a B x i r =
      a ⟨i, r⟩ + ∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩ := rfl

/-- The portion $f_{-i}(x^{(-i)})$ of `qsapObj a B x` depending only on blocks `j ≠ i`. -/
noncomputable def blockRest [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) : ℝ :=
  (1 / 2 : ℝ) *
    (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      ∑ r, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩) +
    ∑ j ∈ Finset.univ.erase i, ∑ r, a ⟨j, r⟩ * x ⟨j, r⟩

/-- Definitional unfolding of `Papers.arxiv_2308_00360.blockRest`. -/
theorem blockRest_def [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) :
    blockRest a B x i =
      (1 / 2 : ℝ) *
        (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          ∑ r, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩) +
        ∑ j ∈ Finset.univ.erase i, ∑ r, a ⟨j, r⟩ * x ⟨j, r⟩ := rfl

/-- Updating block `i` does not alter `blockGrad a B x i`. -/
@[simp, grind =]
theorem blockGrad_blockUpdate_same [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) (u : κ i → ℝ) :
    blockGrad a B (blockUpdate x i u) i = blockGrad a B x i := by
  ext r
  simp only [blockGrad_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [blockUpdate_ne x (Finset.ne_of_mem_erase hj)]

/-- Updating block `i` does not alter `blockRest a B x i`. -/
@[simp, grind =]
theorem blockRest_blockUpdate_same [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) (B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ)
    (x : (Σ i, κ i) → ℝ) (i : ι) (u : κ i → ℝ) :
    blockRest a B (blockUpdate x i u) i = blockRest a B x i := by
  rw [blockRest_def, blockRest_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [blockUpdate_ne x (Finset.ne_of_mem_erase hj),
      blockUpdate_ne x (Finset.ne_of_mem_erase hk)]
  · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [blockUpdate_ne x (Finset.ne_of_mem_erase hj)]

/-- Under `IsBlockHollow B`, the `(i, r)` entry of `a + B *ᵥ x` equals `blockGrad a B x i r`. -/
theorem blockGrad_eq_add_mulVec [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) (r : κ i) :
    blockGrad a B x i r = (a + B *ᵥ x) ⟨i, r⟩ := by
  rw [blockGrad_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩)
      (Finset.mem_univ i)]
  have hdiag : ∑ s, B ⟨i, r⟩ ⟨i, s⟩ * x ⟨i, s⟩ = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by rw [hhol i r s, zero_mul]
  rw [hdiag, zero_add]

/-- When `B` is symmetric, the Euclidean gradient of `qsapObj a B` at `x` is `a + B *ᵥ x`. -/
theorem hasGradientAt_qsapObj [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ} (hsym : B.IsSymm)
    (x : EuclideanSpace ℝ (Σ i, κ i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Σ i, κ i) ↦ qsapObj a B (y : (Σ i, κ i) → ℝ))
      (WithLp.toLp 2 (a + B *ᵥ (x : (Σ i, κ i) → ℝ))) x := by
  classical
  rw [hasGradientAt_iff_hasFDerivAt]
  let e := EuclideanSpace.equiv (Σ i, κ i) ℝ
  let L_a : EuclideanSpace ℝ (Σ i, κ i) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Σ i, κ i))) (WithLp.toLp 2 a)
  let M_B : EuclideanSpace ℝ (Σ i, κ i) →L[ℝ] EuclideanSpace ℝ (Σ i, κ i) :=
    (e.symm.toContinuousLinearMap).comp
      ((Matrix.toLin' B).toContinuousLinearMap.comp e.toContinuousLinearMap)
  let bil : EuclideanSpace ℝ (Σ i, κ i) × EuclideanSpace ℝ (Σ i, κ i) → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * @inner ℝ _ _ p.1 (M_B p.2)
  have hbil_map : IsBoundedBilinearMap ℝ bil :=
    { add_left := fun u v w ↦ by
        simp only [bil, inner_add_left]
        ring
      smul_left := fun c u v ↦ by
        simp only [bil, inner_smul_left, RCLike.conj_to_real]
        ring
      add_right := fun u v w ↦ by
        simp only [bil, map_add, inner_add_right]
        ring
      smul_right := fun c u v ↦ by
        simp only [bil, map_smul, inner_smul_right]
        ring
      bound := by
        refine ⟨(1 / 2 : ℝ) * ‖M_B‖ + 1, by positivity, fun u v ↦ ?_⟩
        dsimp only [bil]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hcs : |@inner ℝ _ _ u (M_B v)| ≤ ‖u‖ * ‖M_B v‖ := abs_real_inner_le_norm u (M_B v)
        have hmv : ‖M_B v‖ ≤ ‖M_B‖ * ‖v‖ := M_B.le_opNorm v
        have hnonneg : 0 ≤ ‖u‖ := norm_nonneg u
        nlinarith [mul_nonneg hnonneg (norm_nonneg v)] }
  have hquad_fderiv :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Σ i, κ i) ↦ (1 / 2 : ℝ) * @inner ℝ _ _ y (M_B y))
        ((hbil_map.deriv (x, x)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))))) x := by
    let p : EuclideanSpace ℝ (Σ i, κ i) →
        EuclideanSpace ℝ (Σ i, κ i) × EuclideanSpace ℝ (Σ i, κ i) := fun y ↦ (y, y)
    have hp : HasFDerivAt p
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i)))) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
    exact HasFDerivAt.comp (g := bil) (f := p) x (hbil_map.hasFDerivAt (x, x)) hp
  have hlin_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Σ i, κ i) ↦ ⇑L_a y) L_a x :=
    L_a.hasFDerivAt
  have hfun_eq :
      (fun y : EuclideanSpace ℝ (Σ i, κ i) ↦ qsapObj a B (y : (Σ i, κ i) → ℝ)) =
        (fun y ↦ (1 / 2 : ℝ) * @inner ℝ _ _ y (M_B y) + L_a y) := by
    ext y
    rw [qsapObj_def]
    have hinner1 : @inner ℝ _ _ y (M_B y) =
        (y : (Σ i, κ i) → ℝ) ⬝ᵥ (B *ᵥ (y : (Σ i, κ i) → ℝ)) := by
      rw [PiLp.inner_apply]
      simp only [M_B, e, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearEquiv.coe_coe, Matrix.toLin'_apply, EuclideanSpace.equiv,
        PiLp.continuousLinearEquiv_symm_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (B *ᵥ y.ofLp) p * y.ofLp p = y.ofLp p * (B *ᵥ y.ofLp) p
      ring
    have hinner2 : L_a y = a ⬝ᵥ (y : (Σ i, κ i) → ℝ) := by
      simp only [L_a, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hinner1, hinner2]
  have hderiv_sum := hquad_fderiv.add hlin_fderiv
  have hderiv_eq :
      ((hbil_map.deriv (x, x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))))) + L_a =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Σ i, κ i)))
          (WithLp.toLp 2 (a + B *ᵥ (x : (Σ i, κ i) → ℝ))) := by
    ext v
    have hquad_v :
        ((hbil_map.deriv (x, x)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Σ i, κ i))))) v =
          (1 / 2 : ℝ) * (@inner ℝ _ _ x (M_B v) + @inner ℝ _ _ v (M_B x)) := by
      change (1 / 2 : ℝ) * @inner ℝ _ _ x (M_B v) + (1 / 2 : ℝ) * @inner ℝ _ _ v (M_B x) = _
      ring
    have hBx_sym : ∀ w₁ w₂ : EuclideanSpace ℝ (Σ i, κ i),
        @inner ℝ _ _ w₁ (M_B w₂) = (B *ᵥ (w₂ : (Σ i, κ i) → ℝ)) ⬝ᵥ
          (w₁ : (Σ i, κ i) → ℝ) := by
      intro w₁ w₂
      rw [PiLp.inner_apply]
      simp only [M_B, e, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearEquiv.coe_coe, Matrix.toLin'_apply, EuclideanSpace.equiv,
        PiLp.continuousLinearEquiv_symm_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      rfl
    have hinner_vx : @inner ℝ _ _ x (M_B v) =
        (B *ᵥ (x : (Σ i, κ i) → ℝ)) ⬝ᵥ (v : (Σ i, κ i) → ℝ) := by
      rw [hBx_sym x v]
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.IsSymm.apply hsym q p]
      ring
    have hdual_v : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Σ i, κ i)))
        (WithLp.toLp 2 (a + B *ᵥ (x : (Σ i, κ i) → ℝ))) v =
        (a + B *ᵥ (x : (Σ i, κ i) → ℝ)) ⬝ᵥ (v : (Σ i, κ i) → ℝ) := by
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hLa_v : L_a v = a ⬝ᵥ (v : (Σ i, κ i) → ℝ) := by
      simp only [L_a, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [add_apply, hquad_v, hLa_v, hdual_v, hBx_sym v x, hinner_vx]
    simp only [dotProduct, Pi.add_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  rw [hfun_eq]
  rw [← hderiv_eq]
  exact hderiv_sum

/-- For symmetric block-hollow `B`, `qsapObj a B x` decomposes linearly in each block `x^{(i)}` as
`blockGrad a B x i ⬝ᵥ blockVec x i + blockRest a B x i`. -/
theorem qsapObj_eq_blockGrad_dot_add_blockRest [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) :
    qsapObj a B x = blockGrad a B x i ⬝ᵥ blockVec x i + blockRest a B x i := by
  rw [qsapObj_def, blockRest_def]
  have hlin_split :
      a ⬝ᵥ x =
        (∑ r, a ⟨i, r⟩ * x ⟨i, r⟩) + ∑ j ∈ Finset.univ.erase i, ∑ r, a ⟨j, r⟩ * x ⟨j, r⟩ := by
    simp only [dotProduct, Fintype.sum_sigma]
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ ∑ r, a ⟨j, r⟩ * x ⟨j, r⟩)
      (Finset.mem_univ i)).symm
  have hquad_sigma :
      x ⬝ᵥ (B *ᵥ x) =
        ∑ j, ∑ k, ∑ r, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩ := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ r, x ⟨j, r⟩ * ∑ k, ∑ s, B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩ =
          ∑ r, ∑ k, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ k, ∑ r, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩ := Finset.sum_comm
  let qterm : ι → ι → ℝ := fun j k ↦ ∑ r, ∑ s, x ⟨j, r⟩ * B ⟨j, r⟩ ⟨k, s⟩ * x ⟨k, s⟩
  have hqii : qterm i i = 0 := by
    dsimp [qterm]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hhol i r s]; ring
  have hsym_col : ∀ j, qterm j i = qterm i j := fun j ↦ by
    dsimp [qterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hBs := Matrix.IsSymm.apply hsym ⟨j, s⟩ ⟨i, r⟩
    rw [hBs]
    ring
  have hquad_split :
      x ⬝ᵥ (B *ᵥ x) =
        2 * (∑ r, (∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩) * x ⟨i, r⟩) +
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, qterm j k := by
    rw [hquad_sigma]
    change (∑ j, ∑ k, qterm j k) = _
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ k, qterm j k) (Finset.mem_univ i)]
    have hrow_i : ∑ k, qterm i k = ∑ k ∈ Finset.univ.erase i, qterm i k := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ qterm i k) (Finset.mem_univ i),
        hqii, zero_add]
    have hrows_other :
        (∑ j ∈ Finset.univ.erase i, ∑ k, qterm j k) =
          (∑ j ∈ Finset.univ.erase i, qterm i j) +
            ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, qterm j k := by
      have hinner : ∀ j ∈ Finset.univ.erase i,
          ∑ k, qterm j k = qterm j i + ∑ k ∈ Finset.univ.erase i, qterm j k := fun j _ ↦
        (Finset.add_sum_erase Finset.univ (fun k ↦ qterm j k) (Finset.mem_univ i)).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ hsym_col j
    have hcross :
        (∑ j ∈ Finset.univ.erase i, qterm i j) =
          ∑ r, (∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩) * x ⟨i, r⟩ := by
      dsimp [qterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hrow_i, hrows_other, hcross]
    ring
  have hgrad_dot :
      blockGrad a B x i ⬝ᵥ blockVec x i =
        (∑ r, a ⟨i, r⟩ * x ⟨i, r⟩) +
          ∑ r, (∑ j ∈ Finset.univ.erase i, ∑ s, B ⟨i, r⟩ ⟨j, s⟩ * x ⟨j, s⟩) * x ⟨i, r⟩ := by
    simp only [dotProduct, blockGrad_apply, blockVec_apply, add_mul, Finset.sum_add_distrib]
  rw [hquad_split, hlin_split, hgrad_dot]
  dsimp [qterm]
  ring

/-- Block-update affine formula: replacing block `i` of `x` by `u` evaluates `qsapObj a B` as the
affine function `u ↦ blockGrad a B x i ⬝ᵥ u + blockRest a B x i`. -/
theorem qsapObj_blockUpdate [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) (u : κ i → ℝ) :
    qsapObj a B (blockUpdate x i u) = blockGrad a B x i ⬝ᵥ u + blockRest a B x i := by
  rw [qsapObj_eq_blockGrad_dot_add_blockRest a hsym hhol,
    blockGrad_blockUpdate_same, blockVec_blockUpdate_same, blockRest_blockUpdate_same]

/-- Blockwise linearity along affine combinations in block `i`: for `c + d = 1`, `qsapObj a B`
preserves affine combinations in block `i`. -/
theorem qsapObj_blockUpdate_add_smul [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) (u v : κ i → ℝ) {c d : ℝ} (hcd : c + d = 1) :
    qsapObj a B (blockUpdate x i (c • u + d • v)) =
      c * qsapObj a B (blockUpdate x i u) + d * qsapObj a B (blockUpdate x i v) := by
  rw [qsapObj_blockUpdate a hsym hhol, qsapObj_blockUpdate a hsym hhol,
    qsapObj_blockUpdate a hsym hhol]
  have hdot : blockGrad a B x i ⬝ᵥ (c • u + d • v) =
      c * (blockGrad a B x i ⬝ᵥ u) + d * (blockGrad a B x i ⬝ᵥ v) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ by ring)
      (Finset.sum_congr rfl fun r _ ↦ by ring)
  rw [hdot]
  calc
    c * (blockGrad a B x i ⬝ᵥ u) + d * (blockGrad a B x i ⬝ᵥ v) + blockRest a B x i =
        c * (blockGrad a B x i ⬝ᵥ u) + d * (blockGrad a B x i ⬝ᵥ v) +
          (c + d) * blockRest a B x i := by rw [hcd, one_mul]
    _ = c * (blockGrad a B x i ⬝ᵥ u + blockRest a B x i) +
          d * (blockGrad a B x i ⬝ᵥ v + blockRest a B x i) := by ring

/-- As a function of block `i` with `x^{(-i)}` fixed, `u ↦ qsapObj a B (blockUpdate x i u)` is
an exact `AffineMap ℝ (κ i → ℝ) ℝ`. -/
noncomputable def blockUpdateAffineMap [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) : (κ i → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.mk'
    (fun u ↦ qsapObj a B (blockUpdate x i u))
    { toFun := fun v ↦ blockGrad a B x i ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add _ u v
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, dotProduct_smul] }
    (0 : κ i → ℝ)
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, sub_zero, vadd_eq_add]
      rw [qsapObj_blockUpdate a hsym hhol, qsapObj_blockUpdate a hsym hhol, dotProduct_zero,
        zero_add]

/-- Evaluation of `Papers.arxiv_2308_00360.blockUpdateAffineMap`. -/
@[simp, grind =]
lemma blockUpdateAffineMap_apply [DecidableEq ι] [Fintype ι] [∀ i, Fintype (κ i)]
    (a : (Σ i, κ i) → ℝ) {B : Matrix (Σ i, κ i) (Σ i, κ i) ℝ}
    (hsym : B.IsSymm) (hhol : IsBlockHollow B)
    (x : (Σ i, κ i) → ℝ) (i : ι) (u : κ i → ℝ) :
    blockUpdateAffineMap a hsym hhol x i u = qsapObj a B (blockUpdate x i u) := rfl

end BlockDecomposition

end Papers.arxiv_2308_00360
