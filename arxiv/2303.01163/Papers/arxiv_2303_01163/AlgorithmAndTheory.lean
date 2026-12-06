module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Trotti, "A domain splitting strategy
   for solving PDEs", arXiv:2303.01163v1, https://arxiv.org/abs/2303.01163. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01163.Projectors
public import Papers.arxiv_2303_01163.Discretization
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ASDSM Algorithms, Initial Guess Properties, and Residual Monotonicity

This module formalizes Section 3 of Trotti (2023): the hole-projected block-diagonal operator
identity, the piecewise-linear nodal spline interpolators and Skeleton Builder (Algorithm 2),
the parallel hole Filler (Algorithm 3), the Initial Guess Builder (Algorithm 1) with a concrete
instantiation on the Section 3 model problem, the three structural properties of the initial
guess residual (Proposition 3.2 and Remark 3.3), and the iterative ASDSM method with optimal
non-negative step-size selection and residual monotonicity/invariance (Algorithm 4 and Remark 3.4).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `indicatorProj_mul_matrix_mul_transpose`,
  `MeshParams2D.projFFToHoles_mul_matFF_mul_projHolesToFF`,
  `MeshParams2D.isUnit_projFFToHoles_mul_matFF_mul_projHolesToFF`: identification of
  `P_{ff}^{holes} A_{ff} P_{holes}^{ff}` with `holesBlockDiagMat α β = I ⊗ A_{(ij)}` and its
  invertibility in the pure-diffusion regime `α > 0, β = 0`.
* `MeshParams2D.linearSplineX`, `MeshParams2D.linearSplineY`: zero-Dirichlet piecewise-linear
  nodal interpolators satisfying `P_{fc}^{cc} (linearSplineX e) = e` and
  `P_{cf}^{cc} (linearSplineY e) = e`.
* `MeshParams2D.skeletonBuilder`: Algorithm 2 (`Skeleton`), proved to satisfy cross-point
  agreement, zero values in the holes, and exact restriction to `Ω^{h_x, H_y}`, `Ω^{H_x, h_y}`,
  and `Ω^{H_x, H_y}` without double-counting.
* `MeshParams2D.holeFiller`: Algorithm 3 (`Filler`), preserving skeleton values while solving
  the decoupled hole equations.
* `MeshParams2D.initialGuess`, `section3ModelParams`: Algorithm 1 (`InitialGuess`) and its
  intended-domain instantiation on `N_f = 24, N_c = 4, α = 1, β = 0`.
* `MeshParams2D.holeFiller_eq_fineSol_iff_skeleton_eq`,
  `MeshParams2D.holeFiller_residual_zero_in_holes`,
  `MeshParams2D.residual_skeleton_nonzero_of_ne`,
  `MeshParams2D.coarse_point_matFF_mulVec_skeleton_only`,
  `MeshParams2D.adjacent_skeleton_matFF_mulVec_couples_two_holes`: Proposition 3.2 (items 1–3)
  and Remark 3.3.
* `MeshParams2D.optimalStepSize`, `MeshParams2D.asdsmStep`, `MeshParams2D.asdsmIter`,
  `MeshParams2D.asdsmIter_residual_norm_sq_antitone`,
  `MeshParams2D.asdsmIter_residual_zero_in_holes`,
  `MeshParams2D.asdsmIter_eq_fineSol_iff_skeleton_eq`,
  `MeshParams2D.asdsmIter_eq_fineSol_iff_fc_cf_eq`,
  `MeshParams2D.asdsmIter_residual_skeleton_nonzero_of_ne`: Algorithm 4 (`ASDSM`) and
  Remark 3.4.

## Source correspondence

* `asdsm.tex`:
  * Section 3.1, Algorithm 1,
    Algorithm 2, Algorithm 3:
    `linearSplineX`, `linearSplineY`, `skeletonBuilder`, `holeFiller`, `initialGuess`.
  * Proposition 3.2 and Remark 3.3: items (1)–(3) and discretization independence.
  * Section 3.2, Algorithm 4,
    and Remark 3.4: `optimalStepSize`, `asdsmStep`, `asdsmIter`, residual monotonicity, and
    Proposition 3.2 invariants for all `k ≥ 0`.
-/

public section

namespace Papers.arxiv_2303_01163

open scoped Matrix

/-! ### 1. General Indicator-Projected Matrix & Euclidean Vector Norm Lemmas -/

/-- Conjugating a matrix `A` by `indicatorProj emb` on the left and `(indicatorProj emb)ᵀ` on
the right extracts the principal submatrix `A.submatrix emb emb`. -/
theorem indicatorProj_mul_matrix_mul_transpose {α β : Type*} [Fintype β] [DecidableEq β]
    (emb : α → β) (A : Matrix β β ℝ) :
    indicatorProj emb * A * (indicatorProj emb)ᵀ = A.submatrix emb emb := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, indicatorProj_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Euclidean `2`-norm `‖v‖₂ = √(v ⬝ᵥ v)` of a finite real vector. -/
noncomputable def vecTwoNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v)

/-- Definitional equation for `vecTwoNorm`. -/
@[simp]
theorem vecTwoNorm_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecTwoNorm v = Real.sqrt (dotProduct v v) := by
  rw [vecTwoNorm]

/-- `vecTwoNorm v` is always non-negative. -/
theorem vecTwoNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ vecTwoNorm v :=
  Real.sqrt_nonneg _

/-- `dotProduct v v` is non-negative for every finite real vector `v`. -/
theorem dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v := by
  rw [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- `vecTwoNorm v = 0` if and only if `v = 0`. -/
theorem vecTwoNorm_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecTwoNorm v = 0 ↔ v = 0 := by
  rw [vecTwoNorm_apply, Real.sqrt_eq_zero (dotProduct_self_nonneg v), dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))]
  constructor
  · intro h
    ext i
    exact mul_self_eq_zero.mp (h i (Finset.mem_univ i))
  · intro hv i _
    simp [hv]

/-- Safe `2`-norm normalization `v / ‖v‖₂`, returning `0` when `v = 0`. -/
noncomputable def normalizeVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  if vecTwoNorm v = 0 then 0 else (vecTwoNorm v)⁻¹ • v

/-- Definitional equation for `normalizeVec`. -/
@[simp]
theorem normalizeVec_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    normalizeVec v = if vecTwoNorm v = 0 then 0 else (vecTwoNorm v)⁻¹ • v := by
  rw [normalizeVec]

/-- Normalizing a nonzero vector produces a unit vector in the Euclidean `2`-norm. -/
theorem vecTwoNorm_normalizeVec {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    vecTwoNorm (normalizeVec v) = 1 := by
  have hnorm : vecTwoNorm v ≠ 0 := mt (vecTwoNorm_eq_zero_iff v).mp hv
  rw [normalizeVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnorm),
    vecTwoNorm_apply, vecTwoNorm_apply]
  rw [vecTwoNorm_apply] at hnorm
  have hdot : dotProduct ((√(dotProduct v v))⁻¹ • v) ((√(dotProduct v v))⁻¹ • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : √(dotProduct v v) * √(dotProduct v v) = dotProduct v v :=
      Real.mul_self_sqrt (dotProduct_self_nonneg v)
    calc (√(dotProduct v v))⁻¹ * ((√(dotProduct v v))⁻¹ * dotProduct v v)
        = (√(dotProduct v v))⁻¹ * ((√(dotProduct v v))⁻¹ *
            (√(dotProduct v v) * √(dotProduct v v))) := by rw [hsq]
      _ = ((√(dotProduct v v))⁻¹ * √(dotProduct v v)) *
            ((√(dotProduct v v))⁻¹ * √(dotProduct v v)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hnorm, one_mul]
  rw [hdot, Real.sqrt_one]

/-- One-dimensional piecewise-linear nodal interpolation on `Fin nf` from `Fin nc` interior nodes
spaced by `nx` (`nf + 1 = nx * (nc + 1)`) with zero Dirichlet boundary values at `0` and
`nc + 1`. -/
noncomputable def linearInterp1D (nx nc nf : ℕ) (v : Fin nc → ℝ) (i : Fin nf) : ℝ :=
  let m := i.1 + 1
  let q := m / nx
  let r := m % nx
  let vL : ℝ := if hq : 0 < q ∧ q ≤ nc then v ⟨q - 1, by omega⟩ else 0
  let vR : ℝ := if hq1 : q < nc then v ⟨q, hq1⟩ else 0
  (((nx - r : ℕ) : ℝ) / (nx : ℝ)) * vL + ((r : ℝ) / (nx : ℝ)) * vR

/-- At every coarse interior index `(ic + 1) * nx - 1`, `linearInterp1D` reproduces `v ic`
exactly. -/
theorem linearInterp1D_nodal {nx nc nf : ℕ} (hnx : 0 < nx) (hcompat : nf + 1 = nx * (nc + 1))
    (v : Fin nc → ℝ) (ic : Fin nc) :
    linearInterp1D nx nc nf v
      ⟨(ic.1 + 1) * nx - 1, by
        have hic : ic.1 < nc := ic.2
        have hle1 : (ic.1 + 1) * nx ≤ nc * nx := Nat.mul_le_mul_right nx (by omega)
        have hle2 : nc * nx + nx = nf + 1 := by
          calc nc * nx + nx = nx * (nc + 1) := by ring
            _ = nf + 1 := hcompat.symm
        have hpos : 0 < (ic.1 + 1) * nx := Nat.mul_pos (Nat.succ_pos _) hnx
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (by omega)⟩ = v ic := by
  simp only [linearInterp1D]
  have hic : ic.1 < nc := ic.2
  have hpos : 0 < (ic.1 + 1) * nx := Nat.mul_pos (Nat.succ_pos _) hnx
  have hm : (ic.1 + 1) * nx - 1 + 1 = (ic.1 + 1) * nx := by omega
  have hq : ((ic.1 + 1) * nx - 1 + 1) / nx = ic.1 + 1 := by
    rw [hm]
    exact Nat.mul_div_cancel (ic.1 + 1) hnx
  have hr : ((ic.1 + 1) * nx - 1 + 1) % nx = 0 := by
    rw [hm]
    exact Nat.mul_mod_left (ic.1 + 1) nx
  have hnx_ne : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnx)
  have hq_cond : 0 < ((ic.1 + 1) * nx - 1 + 1) / nx ∧
      ((ic.1 + 1) * nx - 1 + 1) / nx ≤ nc := by
    rw [hq]
    exact ⟨Nat.succ_pos _, by omega⟩
  simp only [hq_cond, and_self, ↓reduceDIte]
  have hfin : (⟨((ic.1 + 1) * nx - 1 + 1) / nx - 1, by omega⟩ : Fin nc) = ic := by
    ext
    dsimp only
    rw [hq]
    simp
  rw [hfin, hr]
  simp [div_self hnx_ne]

namespace MeshParams2D

variable (p : MeshParams2D)

/-! ### 2. Hole-Projected Operator Bridge (Remark 2.5 & Filler Step 2) -/

/-- `holeFineCoord` and `holeToFineIdx` coincide pointwise. -/
theorem holeFineCoord_eq_holeToFineIdx
    (h : (Fin (p.ncy + 1) × Fin (p.ncx + 1)) × (Fin (p.ny - 1) × Fin (p.nx - 1))) :
    p.holeFineCoord h.1.1 h.1.2 h.2 = p.holeToFineIdx h :=
  Prod.ext
    (Fin.ext (by rw [holeFineCoord_fst_val, holeToFineIdx_fst_val]))
    (Fin.ext (by rw [holeFineCoord_snd_val, holeToFineIdx_snd_val]))

/-- Conjugating any fine-grid operator `A` by `P_{ff}^{holes}` and `P_{holes}^{ff}` extracts its
principal submatrix along `holeToFineIdx`. -/
theorem projFFToHoles_mul_matrix_mul_projHolesToFF
    (A : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ) :
    p.projFFToHoles * A * p.projHolesToFF = A.submatrix p.holeToFineIdx p.holeToFineIdx := by
  ext h₁ h₂
  simp [Matrix.mul_apply]

/-- Remark 2.5 / Algorithm 3 Step 2: `P_{ff}^{holes} A_{ff} P_{holes}^{ff}` equals the
block-diagonal hole operator `holesBlockDiagMat α β = I ⊗ A_{(ij)}`. -/
theorem projFFToHoles_mul_matFF_mul_projHolesToFF (α β : ℝ) :
    p.projFFToHoles * p.matFF α β * p.projHolesToFF = p.holesBlockDiagMat α β := by
  rw [p.projFFToHoles_mul_matrix_mul_projHolesToFF, p.holesBlockDiagMat_eq_submatrix]
  ext h₁ h₂
  simp only [Matrix.submatrix_apply, p.holeFineCoord_eq_holeToFineIdx]

/-- In the pure-diffusion regime `0 < α, β = 0` with `2 ≤ nx` and `2 ≤ ny`, the hole-projected
operator `P_{ff}^{holes} A_{ff} P_{holes}^{ff}` is invertible. -/
theorem isUnit_projFFToHoles_mul_matFF_mul_projHolesToFF {α : ℝ} (hα : 0 < α)
    (hnx : 2 ≤ p.nx) (hny : 2 ≤ p.ny) :
    IsUnit (p.projFFToHoles * p.matFF α 0 * p.projHolesToFF) := by
  rw [p.projFFToHoles_mul_matFF_mul_projHolesToFF,
    p.isUnit_holesBlockDiagMat_iff α 0 hnx hny]
  exact p.isUnit_matHole hα

/-! ### 3. Piecewise-Linear Nodal Splines and Skeleton Builder (Algorithm 2) -/

/-- Piecewise-linear nodal spline interpolator along `x` from `Ω^{H_x, H_y}` to `Ω^{h_x, H_y}`
with zero Dirichlet boundary values. -/
noncomputable def linearSplineX
    (e : Fin p.ncy × Fin p.ncx → ℝ) (ji : Fin p.ncy × Fin p.nfx) : ℝ :=
  linearInterp1D p.nx p.ncx p.nfx (fun ic ↦ e (ji.1, ic)) ji.2

/-- Piecewise-linear nodal spline interpolator along `y` from `Ω^{H_x, H_y}` to `Ω^{H_x, h_y}`
with zero Dirichlet boundary values. -/
noncomputable def linearSplineY
    (e : Fin p.ncy × Fin p.ncx → ℝ) (ji : Fin p.nfy × Fin p.ncx) : ℝ :=
  linearInterp1D p.ny p.ncy p.nfy (fun jc ↦ e (jc, ji.2)) ji.1

/-- Evaluation of `linearSplineX`. -/
@[simp]
theorem linearSplineX_apply (e : Fin p.ncy × Fin p.ncx → ℝ) (ji : Fin p.ncy × Fin p.nfx) :
    p.linearSplineX e ji = linearInterp1D p.nx p.ncx p.nfx (fun ic ↦ e (ji.1, ic)) ji.2 := by
  rw [linearSplineX]

/-- Evaluation of `linearSplineY`. -/
@[simp]
theorem linearSplineY_apply (e : Fin p.ncy × Fin p.ncx → ℝ) (ji : Fin p.nfy × Fin p.ncx) :
    p.linearSplineY e ji = linearInterp1D p.ny p.ncy p.nfy (fun jc ↦ e (jc, ji.2)) ji.1 := by
  rw [linearSplineY]

/-- `linearSplineX` satisfies exact nodal interpolation `P_{fc}^{cc} (linearSplineX e) = e`. -/
theorem projFCToCC_mulVec_linearSplineX (e : Fin p.ncy × Fin p.ncx → ℝ) :
    p.projFCToCC *ᵥ p.linearSplineX e = e := by
  ext ⟨jc, ic⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [projFCToCC_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, linearSplineX_apply, ccToFCIdx_fst]
  have hidx : (p.ccToFCIdx (jc, ic)).2 =
      ⟨(ic.1 + 1) * p.nx - 1, by
        have hic : ic.1 < p.ncx := ic.2
        have hle1 : (ic.1 + 1) * p.nx ≤ p.ncx * p.nx := Nat.mul_le_mul_right p.nx (by omega)
        have hle2 : p.ncx * p.nx + p.nx = p.nfx + 1 := by
          calc p.ncx * p.nx + p.nx = p.nx * (p.ncx + 1) := by ring
            _ = p.nfx + 1 := p.hx_compat.symm
        have hle3 : p.ncx * p.nx ≤ p.nfx := by
          have := p.nx_pos
          linarith
        have hpos : 0 < (ic.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (hle1.trans hle3)⟩ :=
    Fin.ext (p.ccToFCIdx_snd_val jc ic)
  rw [hidx]
  exact linearInterp1D_nodal p.nx_pos p.hx_compat (fun ic' ↦ e (jc, ic')) ic

/-- `linearSplineY` satisfies exact nodal interpolation `P_{cf}^{cc} (linearSplineY e) = e`. -/
theorem projCFToCC_mulVec_linearSplineY (e : Fin p.ncy × Fin p.ncx → ℝ) :
    p.projCFToCC *ᵥ p.linearSplineY e = e := by
  ext ⟨jc, ic⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [projCFToCC_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, linearSplineY_apply, ccToCFIdx_snd]
  have hidx : (p.ccToCFIdx (jc, ic)).1 =
      ⟨(jc.1 + 1) * p.ny - 1, by
        have hjc : jc.1 < p.ncy := jc.2
        have hle1 : (jc.1 + 1) * p.ny ≤ p.ncy * p.ny := Nat.mul_le_mul_right p.ny (by omega)
        have hle2 : p.ncy * p.ny + p.ny = p.nfy + 1 := by
          calc p.ncy * p.ny + p.ny = p.ny * (p.ncy + 1) := by ring
            _ = p.nfy + 1 := p.hy_compat.symm
        have hle3 : p.ncy * p.ny ≤ p.nfy := by
          have := p.ny_pos
          linarith
        have hpos : 0 < (jc.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) (hle1.trans hle3)⟩ :=
    Fin.ext (p.ccToCFIdx_fst_val jc ic)
  rw [hidx]
  exact linearInterp1D_nodal p.ny_pos p.hy_compat (fun jc' ↦ e (jc', ic)) jc

/-- Steps 1–3 of Algorithm 2: compute the target coarse cross-point values `û_{cc}`, either via
Richardson extrapolation `reFn` when `u_cc = some ucc` or by selecting `P_{fc}^{cc} u_{fc}` vs
`P_{cf}^{cc} u_{cf}` when `u_cc = none`. -/
def skeletonCrossPoints
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    Fin p.ncy × Fin p.ncx → ℝ :=
  let u_cc_1 := p.projFCToCC *ᵥ u_fc
  let u_cc_2 := p.projCFToCC *ᵥ u_cf
  match u_cc with
  | some ucc => reFn u_cc_1 u_cc_2 ucc
  | none => if chooseLeft then u_cc_1 else u_cc_2

/-- Steps 4.1 and 5.1 of Algorithm 2: adjust `u_{fc}` so its coarse projection equals `û_{cc}`. -/
def skeletonCorrectedFC
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (u_cc_hat : Fin p.ncy × Fin p.ncx → ℝ) (u_fc : Fin p.ncy × Fin p.nfx → ℝ) :
    Fin p.ncy × Fin p.nfx → ℝ :=
  u_fc + interpX (u_cc_hat - p.projFCToCC *ᵥ u_fc)

/-- Steps 4.2 and 5.2 of Algorithm 2: adjust `u_{cf}` so its coarse projection equals `û_{cc}`. -/
def skeletonCorrectedCF
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc_hat : Fin p.ncy × Fin p.ncx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ) :
    Fin p.nfy × Fin p.ncx → ℝ :=
  u_cf + interpY (u_cc_hat - p.projCFToCC *ᵥ u_cf)

/-- Step 6 of Algorithm 2: prolong `ũ_{fc}` and `ũ_{cf}` to `Ω^{h_x, h_y}` and subtract the
double-counted coarse cross-points `P_{cc}^{ff} P_{cf}^{cc} ũ_{cf}`. -/
def skeletonMerge
    (u_fc_tilde : Fin p.ncy × Fin p.nfx → ℝ) (u_cf_tilde : Fin p.nfy × Fin p.ncx → ℝ) :
    Fin p.nfy × Fin p.nfx → ℝ :=
  p.projFCToFF *ᵥ u_fc_tilde + p.projCFToFF *ᵥ u_cf_tilde -
    p.projCCToFF *ᵥ (p.projCFToCC *ᵥ u_cf_tilde)

/-- Algorithm 2 (`Skeleton`): merge anisotropic solutions `u_{fc}, u_{cf}` (and optional coarse
solution `u_{cc}`) into a fine-grid skeleton function vanishing on the holes. -/
def skeletonBuilder
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    Fin p.nfy × Fin p.nfx → ℝ :=
  let u_cc_hat := p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc
  p.skeletonMerge (p.skeletonCorrectedFC interpX u_cc_hat u_fc)
    (p.skeletonCorrectedCF interpY u_cc_hat u_cf)

/-- Evaluation of `skeletonBuilder`. -/
@[simp]
theorem skeletonBuilder_apply
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc =
      let u_cc_hat := p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc
      p.skeletonMerge (p.skeletonCorrectedFC interpX u_cc_hat u_fc)
        (p.skeletonCorrectedCF interpY u_cc_hat u_cf) := by
  rw [skeletonBuilder]

/-- Algorithm 2 property 1a: `P_{fc}^{cc} ũ_{fc} = û_{cc}` whenever `interpX` is a nodal
interpolator on `Ω^{H_x, H_y}`. -/
theorem projFCToCC_mulVec_skeletonCorrectedFC
    {interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ}
    (hX : ∀ e, p.projFCToCC *ᵥ interpX e = e)
    (u_cc_hat : Fin p.ncy × Fin p.ncx → ℝ) (u_fc : Fin p.ncy × Fin p.nfx → ℝ) :
    p.projFCToCC *ᵥ p.skeletonCorrectedFC interpX u_cc_hat u_fc = u_cc_hat := by
  rw [skeletonCorrectedFC, Matrix.mulVec_add, hX]
  exact add_sub_cancel _ _

/-- Algorithm 2 property 1b: `P_{cf}^{cc} ũ_{cf} = û_{cc}` whenever `interpY` is a nodal
interpolator on `Ω^{H_x, H_y}`. -/
theorem projCFToCC_mulVec_skeletonCorrectedCF
    {interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ}
    (hY : ∀ e, p.projCFToCC *ᵥ interpY e = e)
    (u_cc_hat : Fin p.ncy × Fin p.ncx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ) :
    p.projCFToCC *ᵥ p.skeletonCorrectedCF interpY u_cc_hat u_cf = u_cc_hat := by
  rw [skeletonCorrectedCF, Matrix.mulVec_add, hY]
  exact add_sub_cancel _ _

/-- Algorithm 2 property 2: the skeleton output vanishes identically over the holes
`Ω^{h_x, h_y}_{holes}`. -/
theorem projFFToHoles_mulVec_skeletonBuilder
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.projFFToHoles *ᵥ p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc = 0 := by
  rw [skeletonBuilder_apply, skeletonMerge, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    p.projFFToHoles_mul_projFCToFF, p.projFFToHoles_mul_projCFToFF,
    p.projFFToHoles_mul_projCCToFF]
  simp

private theorem projFFToFC_mul_projCCToFF :
    p.projFFToFC * p.projCCToFF = p.projCCToFC := by
  ext a c
  simp only [Matrix.mul_apply, projFFToFC_apply, projCCToFF_apply, projCCToFC_apply]
  rw [← p.fcToFineIdx_comp_ccToFCIdx, Function.comp_apply, Finset.sum_eq_single (p.fcToFineIdx a)]
  · simp [p.fcToFineIdx_injective.eq_iff, eq_comm]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem projFFToCF_mul_projCCToFF :
    p.projFFToCF * p.projCCToFF = p.projCCToCF := by
  ext a c
  simp only [Matrix.mul_apply, projFFToCF_apply, projCCToFF_apply, projCCToCF_apply]
  rw [← p.cfToFineIdx_comp_ccToCFIdx, Function.comp_apply, Finset.sum_eq_single (p.cfToFineIdx a)]
  · simp [p.cfToFineIdx_injective.eq_iff, eq_comm]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Algorithm 2 property 3a: restricting the skeleton output to `Ω^{h_x, H_y}` recovers `ũ_{fc}`
without double-counting the cross-points. -/
theorem projFFToFC_mulVec_skeletonBuilder
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.projFFToFC *ᵥ p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc =
      p.skeletonCorrectedFC interpX
        (p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc) u_fc := by
  rw [skeletonBuilder_apply, skeletonMerge, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    p.projFFToFC_mul_transpose, p.projFFToFC_mul_projCFToFF, p.projFFToFC_mul_projCCToFF,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  exact add_sub_cancel_right _ _

/-- Algorithm 2 property 3b: restricting the skeleton output to `Ω^{H_x, h_y}` recovers `ũ_{cf}`
whenever `interpX` and `interpY` are nodal interpolators on `Ω^{H_x, H_y}`. -/
theorem projFFToCF_mulVec_skeletonBuilder
    {interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ}
    {interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ}
    (hX : ∀ e, p.projFCToCC *ᵥ interpX e = e)
    (hY : ∀ e, p.projCFToCC *ᵥ interpY e = e)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.projFFToCF *ᵥ p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc =
      p.skeletonCorrectedCF interpY
        (p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc) u_cf := by
  set u_cc_hat := p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc
  have h1 : p.projFCToCC *ᵥ p.skeletonCorrectedFC interpX u_cc_hat u_fc = u_cc_hat :=
    p.projFCToCC_mulVec_skeletonCorrectedFC hX u_cc_hat u_fc
  have h2 : p.projCFToCC *ᵥ p.skeletonCorrectedCF interpY u_cc_hat u_cf = u_cc_hat :=
    p.projCFToCC_mulVec_skeletonCorrectedCF hY u_cc_hat u_cf
  rw [skeletonBuilder_apply, skeletonMerge, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    p.projFFToCF_mul_projFCToFF, p.projFFToCF_mul_transpose, p.projFFToCF_mul_projCCToFF,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
  exact add_sub_cancel_left _ _

/-- Algorithm 2 property 4: restricting the skeleton output to `Ω^{H_x, H_y}` equals the target
cross-point vector `û_{cc}`. -/
theorem projFFToCC_mulVec_skeletonBuilder
    {interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ}
    {interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ}
    (hX : ∀ e, p.projFCToCC *ᵥ interpX e = e)
    (hY : ∀ e, p.projCFToCC *ᵥ interpY e = e)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (u_fc : Fin p.ncy × Fin p.nfx → ℝ) (u_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (u_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.projFFToCC *ᵥ p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc =
      p.skeletonCrossPoints reFn chooseLeft u_fc u_cf u_cc := by
  rw [← p.projCFToCC_mul_projFFToCF, ← Matrix.mulVec_mulVec,
    p.projFFToCF_mulVec_skeletonBuilder hX hY, p.projCFToCC_mulVec_skeletonCorrectedCF hY]

/-! ### 4. Hole Filler (Algorithm 3) and Initial Guess Builder (Algorithm 1) -/

/-- Algorithm 3 (`Filler`): using `ũ_{ff}` as boundary conditions on the skeleton, solve the
decoupled hole systems `(P_{ff}^{holes} A_{ff} P_{holes}^{ff}) v = P_{ff}^{holes} (b_{ff} -
A_{ff} ũ_{ff})` and update `ũ_{ff} + P_{holes}^{ff} v`. -/
noncomputable def holeFiller
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ) :
    Fin p.nfy × Fin p.nfx → ℝ :=
  let c := -(p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff_tilde))
  let v := (p.projFFToHoles * A_ff * p.projHolesToFF)⁻¹ *ᵥ (p.projFFToHoles *ᵥ b_ff + c)
  u_ff_tilde + p.projHolesToFF *ᵥ v

/-- Definitional equation for `holeFiller`. -/
theorem holeFiller_def
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ) :
    p.holeFiller A_ff b_ff u_ff_tilde =
      let c := -(p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff_tilde))
      let v := (p.projFFToHoles * A_ff * p.projHolesToFF)⁻¹ *ᵥ (p.projFFToHoles *ᵥ b_ff + c)
      u_ff_tilde + p.projHolesToFF *ᵥ v := by
  rw [holeFiller]

/-- `holeFiller` leaves the skeleton projection `(I - P_{holes}^{ff} P_{ff}^{holes})`
unchanged. -/
theorem skeletonProj_mulVec_holeFiller
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ) :
    (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ p.holeFiller A_ff b_ff u_ff_tilde =
      (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u_ff_tilde := by
  rw [holeFiller_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, p.projFFToHoles_mul_transpose, Matrix.mul_one, sub_self,
    Matrix.zero_mulVec, add_zero]

/-- `holeFiller` preserves restriction to `Ω^{h_x, H_y}`. -/
theorem projFFToFC_mulVec_holeFiller
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ) :
    p.projFFToFC *ᵥ p.holeFiller A_ff b_ff u_ff_tilde = p.projFFToFC *ᵥ u_ff_tilde := by
  have horth : p.projFFToFC * p.projHolesToFF = 0 := by
    ext a h
    simp [Matrix.mul_apply, (p.holeToFineIdx_ne_fcToFineIdx h a).symm]
  rw [holeFiller_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, horth,
    Matrix.zero_mulVec, add_zero]

/-- `holeFiller` preserves restriction to `Ω^{H_x, h_y}`. -/
theorem projFFToCF_mulVec_holeFiller
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ) :
    p.projFFToCF *ᵥ p.holeFiller A_ff b_ff u_ff_tilde = p.projFFToCF *ᵥ u_ff_tilde := by
  have horth : p.projFFToCF * p.projHolesToFF = 0 := by
    ext a h
    simp [Matrix.mul_apply, (p.holeToFineIdx_ne_cfToFineIdx h a).symm]
  rw [holeFiller_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, horth,
    Matrix.zero_mulVec, add_zero]

/-- Algorithm 1 (`InitialGuess`): solve `A_{fc} u_{fc} = b_{fc}` and `A_{cf} u_{cf} = b_{cf}`,
solve `A_{cc} u_{cc} = b_{cc}` when `b_{cc} = some bcc` (or normalize `u_{fc}, u_{cf}` when
`b_{cc} = none`), build the skeleton via Algorithm 2, and fill the holes via Algorithm 3. -/
noncomputable def initialGuess
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    Fin p.nfy × Fin p.nfx → ℝ :=
  let u_fc_raw := A_fc⁻¹ *ᵥ b_fc
  let u_cf_raw := A_cf⁻¹ *ᵥ b_cf
  let u_fc := match b_cc with | some _ => u_fc_raw | none => normalizeVec u_fc_raw
  let u_cf := match b_cc with | some _ => u_cf_raw | none => normalizeVec u_cf_raw
  let u_cc := b_cc.map (fun bcc ↦ A_cc⁻¹ *ᵥ bcc)
  p.holeFiller A_ff b_ff (p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc)

/-- Definitional equation for `initialGuess`. -/
theorem initialGuess_def
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc =
      let u_fc_raw := A_fc⁻¹ *ᵥ b_fc
      let u_cf_raw := A_cf⁻¹ *ᵥ b_cf
      let u_fc := match b_cc with | some _ => u_fc_raw | none => normalizeVec u_fc_raw
      let u_cf := match b_cc with | some _ => u_cf_raw | none => normalizeVec u_cf_raw
      let u_cc := b_cc.map (fun bcc ↦ A_cc⁻¹ *ᵥ bcc)
      p.holeFiller A_ff b_ff
        (p.skeletonBuilder interpX interpY reFn chooseLeft u_fc u_cf u_cc) := by
  rw [initialGuess.eq_def]
  rfl

/-! ### 5. Proposition 3.2 and Remark 3.3 -/

private theorem skeleton_eq_iff_fc_cf_eq (x y : Fin p.nfy × Fin p.nfx → ℝ) :
    (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ x =
        (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ y ↔
      p.projFFToFC *ᵥ x = p.projFFToFC *ᵥ y ∧ p.projFFToCF *ᵥ x = p.projFFToCF *ᵥ y := by
  constructor
  · intro h
    have hfc_orth : p.projFFToFC * (1 - p.projHolesToFF * p.projFFToHoles) = p.projFFToFC := by
      have horth : p.projFFToFC * p.projHolesToFF = 0 := by
        ext a h'
        simp [Matrix.mul_apply, (p.holeToFineIdx_ne_fcToFineIdx h' a).symm]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, horth, Matrix.zero_mul, sub_zero]
    have hcf_orth : p.projFFToCF * (1 - p.projHolesToFF * p.projFFToHoles) = p.projFFToCF := by
      have horth : p.projFFToCF * p.projHolesToFF = 0 := by
        ext a h'
        simp [Matrix.mul_apply, (p.holeToFineIdx_ne_cfToFineIdx h' a).symm]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, horth, Matrix.zero_mul, sub_zero]
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (p.projFFToFC *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hfc_orth] at h1
    · have h2 := congrArg (p.projFFToCF *ᵥ ·) h
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcf_orth] at h2
  · rintro ⟨hfc, hcf⟩
    have hid : 1 - p.projHolesToFF * p.projFFToHoles =
        p.projFCToFF * p.projFFToFC + p.projCFToFF * p.projFFToCF -
          p.projCCToFF * p.projFFToCC := by
      rw [← p.partition_of_identity]
      abel
    have hcc : p.projFFToCC *ᵥ x = p.projFFToCC *ᵥ y := by
      rw [← p.projFCToCC_mul_projFFToFC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfc]
    rw [hid, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfc, hcf, hcc]

/-- Proposition 3.2(1) for `holeFiller`: when `P_{ff}^{holes} A_{ff} P_{holes}^{ff}` is
invertible and `A_{ff} u_{ff} = b_{ff}`, `holeFiller A_ff b_ff u_ff_tilde` coincides with
`u_{ff}` if and only if their skeletons `(I - P_{holes}^{ff} P_{ff}^{holes})` coincide. -/
theorem holeFiller_eq_fineSol_iff_skeleton_eq
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    {b_ff u_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ}
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff) :
    p.holeFiller A_ff b_ff u_ff_tilde = u_ff ↔
      (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ p.holeFiller A_ff b_ff u_ff_tilde =
        (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u_ff := by
  constructor
  · intro heq
    rw [heq]
  · intro hskel
    rw [p.skeletonProj_mulVec_holeFiller] at hskel
    have hdiff : u_ff - u_ff_tilde =
        p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ (u_ff - u_ff_tilde)) := by
      have h1 : u_ff_tilde - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff_tilde) =
          u_ff - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) := by
        simpa [Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hskel
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      calc u_ff - u_ff_tilde
          = (u_ff - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff)) -
              (u_ff_tilde - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff_tilde)) +
              (p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) -
                p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff_tilde)) := by abel
        _ = p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) -
              p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff_tilde) := by
            rw [h1, sub_self, zero_add]
    have hdet : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    have hv : (p.projFFToHoles * A_ff * p.projHolesToFF)⁻¹ *ᵥ
        (p.projFFToHoles *ᵥ b_ff + -(p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff_tilde))) =
        p.projFFToHoles *ᵥ (u_ff - u_ff_tilde) := by
      have hrhs : p.projFFToHoles *ᵥ b_ff + -(p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff_tilde)) =
          (p.projFFToHoles * A_ff * p.projHolesToFF) *ᵥ
            (p.projFFToHoles *ᵥ (u_ff - u_ff_tilde)) := by
        calc p.projFFToHoles *ᵥ b_ff + -(p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff_tilde))
            = p.projFFToHoles *ᵥ (A_ff *ᵥ u_ff - A_ff *ᵥ u_ff_tilde) := by
                rw [← hSol, Matrix.mulVec_sub, sub_eq_add_neg]
          _ = p.projFFToHoles *ᵥ (A_ff *ᵥ (u_ff - u_ff_tilde)) := by
                rw [← Matrix.mulVec_sub]
          _ = p.projFFToHoles *ᵥ
                (A_ff *ᵥ (p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ (u_ff - u_ff_tilde)))) := by
                nth_rw 1 [hdiff]
          _ = (p.projFFToHoles * A_ff * p.projHolesToFF) *ᵥ
                (p.projFFToHoles *ᵥ (u_ff - u_ff_tilde)) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [holeFiller_def]
    dsimp only
    rw [hv, ← hdiff]
    exact add_sub_cancel _ _

/-- Proposition 3.2(1) in anisotropic restriction form: `u^{(0)} = u_{ff}` if and only if
`P_{ff}^{fc} u^{(0)} = P_{ff}^{fc} u_{ff}` and `P_{ff}^{cf} u^{(0)} = P_{ff}^{cf} u_{ff}`. -/
theorem initialGuess_eq_fineSol_iff_skeleton_eq
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    {b_ff u_ff : Fin p.nfy × Fin p.nfx → ℝ}
    (b_fc : Fin p.ncy × Fin p.nfx → ℝ) (b_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff) :
    p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc =
        u_ff ↔
      p.projFFToFC *ᵥ
          p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc =
        p.projFFToFC *ᵥ u_ff ∧
      p.projFFToCF *ᵥ
          p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc =
        p.projFFToCF *ᵥ u_ff := by
  rw [initialGuess_def]
  dsimp only
  rw [p.holeFiller_eq_fineSol_iff_skeleton_eq hUnit hSol, p.skeleton_eq_iff_fc_cf_eq]

/-- Proposition 3.2(2a) & Remark 3.3: the residual `b_{ff} - A_{ff} (holeFiller A_ff b_ff
u_ff_tilde)` vanishes identically over `Ω^{h_x, h_y}_{holes}` whenever
`P_{ff}^{holes} A_{ff} P_{holes}^{ff}` is invertible. -/
theorem holeFiller_residual_zero_in_holes
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (b_ff u_ff_tilde : Fin p.nfy × Fin p.nfx → ℝ)
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF)) :
    p.projFFToHoles *ᵥ (b_ff - A_ff *ᵥ p.holeFiller A_ff b_ff u_ff_tilde) = 0 := by
  have hdet : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [holeFiller_def]
  dsimp only
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_add]
  have h1 : p.projFFToHoles *ᵥ (A_ff *ᵥ (p.projHolesToFF *ᵥ
      ((p.projFFToHoles * A_ff * p.projHolesToFF)⁻¹ *ᵥ
        (p.projFFToHoles *ᵥ b_ff + -(p.projFFToHoles *ᵥ A_ff *ᵥ u_ff_tilde))))) =
      p.projFFToHoles *ᵥ b_ff + -(p.projFFToHoles *ᵥ A_ff *ᵥ u_ff_tilde) := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  rw [h1]
  abel

/-- Remark 3.3: regardless of the discretization
operators `A_{fc}, A_{cf}, A_{cc}` used on the coarse/anisotropic submeshes, the initial guess
`u^{(0)}` has zero residual over the holes `Ω^{h_x, h_y}_{holes}`. -/
theorem initialGuess_residual_zero_in_holes
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF)) :
    p.projFFToHoles *ᵥ
      (b_ff - A_ff *ᵥ
        p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc) =
      0 := by
  rw [initialGuess_def]
  dsimp only
  exact p.holeFiller_residual_zero_in_holes b_ff _ hUnit

/-- Proposition 3.2(2b): when `A_{ff}` is invertible, `A_{ff} u_{ff} = b_{ff}`, and the residual
`r = b_{ff} - A_{ff} u^{(0)}` vanishes on the holes, `u^{(0)} ≠ u_{ff}` implies that the
skeleton part `(I - P_{holes}^{ff} P_{ff}^{holes}) r` of the residual is nonzero. -/
theorem residual_skeleton_nonzero_of_ne
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    {b_ff u_ff u0 : Fin p.nfy × Fin p.nfx → ℝ}
    (hUnitFF : IsUnit A_ff) (hSol : A_ff *ᵥ u_ff = b_ff)
    (hHolesZero : p.projFFToHoles *ᵥ (b_ff - A_ff *ᵥ u0) = 0)
    (hne : u0 ≠ u_ff) :
    (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ (b_ff - A_ff *ᵥ u0) ≠ 0 := by
  intro hskelZero
  set r := b_ff - A_ff *ᵥ u0
  have hr : r = 0 := by
    calc r = 1 *ᵥ r := (Matrix.one_mulVec r).symm
      _ = ((1 - p.projHolesToFF * p.projFFToHoles) + p.projHolesToFF * p.projFFToHoles) *ᵥ r := by
            rw [sub_add_cancel]
      _ = (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ r +
            p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ r) := by
            rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hskelZero, hHolesZero, Matrix.mulVec_zero, add_zero]
  have hdet : IsUnit A_ff.det := (Matrix.isUnit_iff_isUnit_det _).mp hUnitFF
  have hAu : A_ff *ᵥ u0 = A_ff *ᵥ u_ff := by
    rw [hSol]
    exact (sub_eq_zero.mp hr).symm
  have heq : u0 = u_ff := by
    have h1 := congrArg (A_ff⁻¹ *ᵥ ·) hAu
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at h1
  exact hne heq

/-- Proposition 3.2(1) for any vector `u` with zero hole residual: when
`P_{ff}^{holes} A_{ff} P_{holes}^{ff}` is invertible, `A_{ff} u_{ff} = b_{ff}`, and
`P_{ff}^{holes} (b_{ff} - A_{ff} u) = 0`, we have `u = u_{ff}` if and only if their skeletons
`(I - P_{holes}^{ff} P_{ff}^{holes})` coincide. -/
theorem eq_fineSol_iff_skeleton_eq_of_residual_zero_in_holes
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    {b_ff u_ff u : Fin p.nfy × Fin p.nfx → ℝ}
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff)
    (hHolesZero : p.projFFToHoles *ᵥ (b_ff - A_ff *ᵥ u) = 0) :
    u = u_ff ↔
      (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u =
        (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u_ff := by
  constructor
  · intro heq
    rw [heq]
  · intro hskel
    have hdiff : u_ff - u = p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ (u_ff - u)) := by
      have h1 : u - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u) =
          u_ff - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) := by
        simpa [Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hskel
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      calc u_ff - u
          = (u_ff - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff)) -
              (u - p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u)) +
              (p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) -
                p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u)) := by abel
        _ = p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u_ff) -
              p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ u) := by
            rw [h1, sub_self, zero_add]
    have hmul : (p.projFFToHoles * A_ff * p.projHolesToFF) *ᵥ
        (p.projFFToHoles *ᵥ (u_ff - u)) = 0 := by
      calc (p.projFFToHoles * A_ff * p.projHolesToFF) *ᵥ (p.projFFToHoles *ᵥ (u_ff - u))
          = p.projFFToHoles *ᵥ
              (A_ff *ᵥ (p.projHolesToFF *ᵥ (p.projFFToHoles *ᵥ (u_ff - u)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = p.projFFToHoles *ᵥ (A_ff *ᵥ (u_ff - u)) := by rw [← hdiff]
        _ = p.projFFToHoles *ᵥ (b_ff - A_ff *ᵥ u) := by rw [Matrix.mulVec_sub, hSol]
        _ = 0 := hHolesZero
    have hdet : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    have hholes : p.projFFToHoles *ᵥ (u_ff - u) = 0 := by
      have h1 := congrArg ((p.projFFToHoles * A_ff * p.projHolesToFF)⁻¹ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    have hzero : u_ff - u = 0 := by rw [hdiff, hholes, Matrix.mulVec_zero]
    exact (sub_eq_zero.mp hzero).symm

private theorem skeletonProj_mulVec_apply (u : Fin p.nfy × Fin p.nfx → ℝ)
    (rc : Fin p.nfy × Fin p.nfx) :
    ((1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u) rc =
      if (rc.1.1 + 1) % p.ny = 0 ∨ (rc.2.1 + 1) % p.nx = 0 then u rc else 0 := by
  classical
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ x : Fin p.nfy × Fin p.nfx,
      (p.projHolesToFF * p.projFFToHoles) rc x * u x =
        if rc = x ∧ (rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0 then u rc else 0 := by
    intro x
    simp only [Matrix.mul_apply, projHolesToFF_apply, projFFToHoles_apply]
    by_cases hrcx : rc = x
    · subst hrcx
      have hrng : (∃ h, p.holeToFineIdx h = rc) ↔
          (rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0 := by
        constructor
        · rintro ⟨⟨⟨j, i⟩, ⟨l, k⟩⟩, heq⟩
          have hr1 : (p.holeToFineIdx ((j, i), (l, k))).1.1 = rc.1.1 :=
            congrArg (fun z : Fin p.nfy × Fin p.nfx ↦ z.1.1) heq
          have hc1 : (p.holeToFineIdx ((j, i), (l, k))).2.1 = rc.2.1 :=
            congrArg (fun z : Fin p.nfy × Fin p.nfx ↦ z.2.1) heq
          rw [holeToFineIdx_fst_val] at hr1
          rw [holeToFineIdx_snd_val] at hc1
          have hl : l.1 + 1 < p.ny := by have := l.2; omega
          have hk : k.1 + 1 < p.nx := by have := k.2; omega
          have hr2 : p.ny * j.1 + (l.1 + 1) = rc.1.1 + 1 := by
            linarith [mul_comm j.1 p.ny]
          have hc2 : p.nx * i.1 + (k.1 + 1) = rc.2.1 + 1 := by
            linarith [mul_comm i.1 p.nx]
          have hmr := congrArg (· % p.ny) hr2
          have hmc := congrArg (· % p.nx) hc2
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl] at hmr
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk] at hmc
          exact ⟨by omega, by omega⟩
        · rintro ⟨hr, hc⟩
          have hj_le : (rc.1.1 + 1) / p.ny ≤ p.ncy := by
            have hmul : (rc.1.1 + 1) / p.ny * p.ny ≤ rc.1.1 + 1 :=
              Nat.div_mul_le_self (rc.1.1 + 1) p.ny
            have hlt : (rc.1.1 + 1) / p.ny * p.ny < (p.ncy + 1) * p.ny := by
              linarith [rc.1.2, p.hy_compat, mul_comm p.ny (p.ncy + 1)]
            have hlt' : (rc.1.1 + 1) / p.ny < p.ncy + 1 := Nat.lt_of_mul_lt_mul_right hlt
            omega
          have hi_le : (rc.2.1 + 1) / p.nx ≤ p.ncx := by
            have hmul : (rc.2.1 + 1) / p.nx * p.nx ≤ rc.2.1 + 1 :=
              Nat.div_mul_le_self (rc.2.1 + 1) p.nx
            have hlt : (rc.2.1 + 1) / p.nx * p.nx < (p.ncx + 1) * p.nx := by
              linarith [rc.2.2, p.hx_compat, mul_comm p.nx (p.ncx + 1)]
            have hlt' : (rc.2.1 + 1) / p.nx < p.ncx + 1 := Nat.lt_of_mul_lt_mul_right hlt
            omega
          have hrmod_lt : (rc.1.1 + 1) % p.ny < p.ny := Nat.mod_lt (rc.1.1 + 1) p.ny_pos
          have hcmod_lt : (rc.2.1 + 1) % p.nx < p.nx := Nat.mod_lt (rc.2.1 + 1) p.nx_pos
          have hr_eucl : (rc.1.1 + 1) / p.ny * p.ny + (rc.1.1 + 1) % p.ny = rc.1.1 + 1 := by
            linarith [Nat.div_add_mod (rc.1.1 + 1) p.ny, mul_comm p.ny ((rc.1.1 + 1) / p.ny)]
          have hc_eucl : (rc.2.1 + 1) / p.nx * p.nx + (rc.2.1 + 1) % p.nx = rc.2.1 + 1 := by
            linarith [Nat.div_add_mod (rc.2.1 + 1) p.nx, mul_comm p.nx ((rc.2.1 + 1) / p.nx)]
          refine ⟨((⟨(rc.1.1 + 1) / p.ny, by omega⟩, ⟨(rc.2.1 + 1) / p.nx, by omega⟩),
            (⟨(rc.1.1 + 1) % p.ny - 1, by omega⟩, ⟨(rc.2.1 + 1) % p.nx - 1, by omega⟩)),
            Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
          · simp only [holeToFineIdx_fst_val]
            omega
          · simp only [holeToFineIdx_snd_val]
            omega
      by_cases hex : ∃ h, p.holeToFineIdx h = rc
      · obtain ⟨h₀, hh₀⟩ := hex
        have hcond : (rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0 := hrng.mp ⟨h₀, hh₀⟩
        have hsum1 :
            (∑ h, (if p.holeToFineIdx h = rc then (1 : ℝ) else 0) *
              (if p.holeToFineIdx h = rc then 1 else 0)) = 1 := by
          rw [Finset.sum_eq_single h₀]
          · simp [hh₀]
          · intro h _ hh
            have hne : p.holeToFineIdx h ≠ rc :=
              fun heq ↦ hh (p.holeToFineIdx_injective (heq.trans hh₀.symm))
            simp [hne]
          · intro hmem
            exact absurd (Finset.mem_univ h₀) hmem
        rw [hsum1, one_mul, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hcond⟩ h)]
      · have hnot : ¬ ((rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0) :=
          fun h ↦ hex (hrng.mpr h)
        have hsum0 :
            (∑ h, (if p.holeToFineIdx h = rc then (1 : ℝ) else 0) *
              (if p.holeToFineIdx h = rc then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun h _ ↦ ?_
          have hne : p.holeToFineIdx h ≠ rc := fun heq ↦ hex ⟨h, heq⟩
          simp [hne]
        rw [hsum0, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot)]
    · have hsum0 :
          (∑ h, (if p.holeToFineIdx h = rc then (1 : ℝ) else 0) *
            (if p.holeToFineIdx h = x then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        by_cases h1 : p.holeToFineIdx h = rc
        · simp only [h1, ↓reduceIte, hrcx, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      rw [hsum0, zero_mul, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hrcx)]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  have hsum : (∑ x : Fin p.nfy × Fin p.nfx,
      if rc = x ∧ (rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0 then u rc else 0) =
      if (rc.1.1 + 1) % p.ny ≠ 0 ∧ (rc.2.1 + 1) % p.nx ≠ 0 then u rc else 0 := by
    rw [Finset.sum_eq_single rc]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hmem
      exact absurd (Finset.mem_univ rc) hmem
  rw [hsum]
  by_cases hr : (rc.1.1 + 1) % p.ny = 0 <;> by_cases hc : (rc.2.1 + 1) % p.nx = 0 <;>
    simp [hr, hc]

/-- Proposition 3.2(3a): at every coarse cross-point `p.ccToFineIdx (j, i)` (`((j + 1) * ny - 1,
(i + 1) * nx - 1)`), every nonzero stencil neighbor in `p.matFF α β` lies on the skeleton, so
`(p.matFF α β *ᵥ u) (p.ccToFineIdx (j, i))` depends solely on the skeleton values
`(I - P_{holes}^{ff} P_{ff}^{holes}) u`. -/
theorem coarse_point_matFF_mulVec_skeleton_only (α β : ℝ)
    (j : Fin p.ncy) (i : Fin p.ncx) (u : Fin p.nfy × Fin p.nfx → ℝ) :
    (p.matFF α β *ᵥ u) (p.ccToFineIdx (j, i)) =
      (p.matFF α β *ᵥ ((1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u))
        (p.ccToFineIdx (j, i)) := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun rc _ ↦ ?_
  by_cases hmat : p.matFF α β (p.ccToFineIdx (j, i)) rc = 0
  · rw [hmat, zero_mul, zero_mul]
  · have hskel : (rc.1.1 + 1) % p.ny = 0 ∨ (rc.2.1 + 1) % p.nx = 0 := by
      by_contra hnot
      push Not at hnot
      apply hmat
      simp only [matFF_apply, advectionDiffusionOp2D_apply]
      have hy_ne : (p.ccToFineIdx (j, i)).1 ≠ rc.1 := by
        intro heq
        have hv : (p.ccToFineIdx (j, i)).1.1 = rc.1.1 := congrArg Fin.val heq
        rw [ccToFineIdx_fst_val] at hv
        have hp : 0 < (j.1 + 1) * p.ny := Nat.mul_pos (Nat.succ_pos _) p.ny_pos
        have hr1 : rc.1.1 + 1 = (j.1 + 1) * p.ny := by omega
        exact hnot.1 (by rw [hr1, Nat.mul_mod_left])
      have hx_ne : (p.ccToFineIdx (j, i)).2 ≠ rc.2 := by
        intro heq
        have hv : (p.ccToFineIdx (j, i)).2.1 = rc.2.1 := congrArg Fin.val heq
        rw [ccToFineIdx_snd_val] at hv
        have hp : 0 < (i.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
        have hc1 : rc.2.1 + 1 = (i.1 + 1) * p.nx := by omega
        exact hnot.2 (by rw [hc1, Nat.mul_mod_left])
      simp [hy_ne, hx_ne]
    rw [p.skeletonProj_mulVec_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hskel h)]

/-- Proposition 3.2(3b): at the adjacent non-coarse horizontal skeleton point
`((j + 1) * ny - 1, (i + 1) * nx)` (`2 ≤ nx, 2 ≤ ny`), the south and north 5-point stencil
neighbors lie in two distinct hole subdomains `(j, i + 1)` and `(j + 1, i + 1)` with explicit
vertical coupling coefficients `-(α / hy^2) ∓ β / (2 hy)`. -/
theorem adjacent_skeleton_matFF_mulVec_couples_two_holes (α β : ℝ)
    (hnx : 2 ≤ p.nx) (hny : 2 ≤ p.ny) (j : Fin p.ncy) (i : Fin p.ncx) :
    let adjIdx : Fin p.nfy × Fin p.nfx :=
      (⟨(j.1 + 1) * p.ny - 1,
          Nat.lt_of_lt_of_le
            (Nat.sub_lt (Nat.mul_pos (Nat.succ_pos j.1) p.ny_pos) Nat.one_pos)
            (p.mul_ny_le_nfy (by have := j.2; omega))⟩,
       ⟨(i.1 + 1) * p.nx, by
          have hi_lt : i.1 < p.ncx := i.2
          have hle := p.hole_x_le_nfx (by omega : i.1 + 1 ≤ p.ncx) (by omega : 1 < p.nx)
          omega⟩)
    let southHoleIdx :=
      p.holeToFineIdx ((⟨j.1, by omega⟩, ⟨i.1 + 1, by omega⟩),
        (⟨p.ny - 2, by omega⟩, ⟨0, by omega⟩))
    let northHoleIdx :=
      p.holeToFineIdx ((⟨j.1 + 1, by omega⟩, ⟨i.1 + 1, by omega⟩),
        (⟨0, by omega⟩, ⟨0, by omega⟩))
    (∀ c : Fin p.ncy × Fin p.ncx, p.ccToFineIdx c ≠ adjIdx) ∧
      p.matFF α β adjIdx southHoleIdx = -(α / p.hy ^ 2) - β / (2 * p.hy) ∧
      p.matFF α β adjIdx northHoleIdx = -(α / p.hy ^ 2) + β / (2 * p.hy) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨jc, ic⟩ heq
    have hc : (p.ccToFineIdx (jc, ic)).2.1 = (i.1 + 1) * p.nx :=
      congrArg (fun z : Fin p.nfy × Fin p.nfx ↦ z.2.1) heq
    rw [ccToFineIdx_snd_val] at hc
    have hp : 0 < (ic.1 + 1) * p.nx := Nat.mul_pos (Nat.succ_pos _) p.nx_pos
    have hmul : (ic.1 + 1) * p.nx = p.nx * (i.1 + 1) + 1 := by
      have : (i.1 + 1) * p.nx = p.nx * (i.1 + 1) := mul_comm _ _
      omega
    have hmod := congrArg (· % p.nx) hmul
    rw [Nat.mul_mod_left, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p.nx)] at hmod
    omega
  · have hsouth : p.holeToFineIdx ((⟨j.1, by omega⟩, ⟨i.1 + 1, by omega⟩),
        (⟨p.ny - 2, by omega⟩, ⟨0, by omega⟩)) =
      (⟨j.1 * p.ny + (p.ny - 2), by
          have hlt := p.hole_y_le_nfy (by have := j.2; omega : j.1 ≤ p.ncy)
            (by omega : p.ny - 1 < p.ny)
          omega⟩,
       ⟨(i.1 + 1) * p.nx, by
          have hlt := p.hole_x_le_nfx (by have := i.2; omega : i.1 + 1 ≤ p.ncx)
            (by omega : 1 < p.nx)
          omega⟩) :=
      Prod.ext (Fin.ext (p.holeToFineIdx_fst_val _ _ _ _))
        (Fin.ext ((p.holeToFineIdx_snd_val _ _ _ _).trans (Nat.add_zero _)))
    rw [hsouth]
    simp only [matFF_apply, advectionDiffusionOp2D_apply, Fin.ext_iff, ↓reduceIte]
    have hy_ne : ¬ ((j.1 + 1) * p.ny - 1 = j.1 * p.ny + (p.ny - 2)) := by
      rw [Nat.add_one_mul]
      omega
    have hy_step : (j.1 * p.ny + (p.ny - 2)) + 1 = (j.1 + 1) * p.ny - 1 := by
      rw [Nat.add_one_mul]
      omega
    have hy_not_fwd : ¬ ((j.1 + 1) * p.ny - 1 + 1 = j.1 * p.ny + (p.ny - 2)) := by
      rw [Nat.add_one_mul]
      omega
    simp only [hy_ne, ↓reduceIte, Matrix.poissonTridiag_apply, advectionTridiag_apply,
      hy_step, hy_not_fwd, or_true]
    ring
  · have hnorth : p.holeToFineIdx ((⟨j.1 + 1, by omega⟩, ⟨i.1 + 1, by omega⟩),
        (⟨0, by omega⟩, ⟨0, by omega⟩)) =
      (⟨(j.1 + 1) * p.ny, by
          have hlt := p.hole_y_le_nfy (by have := j.2; omega : j.1 + 1 ≤ p.ncy)
            (by omega : 1 < p.ny)
          omega⟩,
       ⟨(i.1 + 1) * p.nx, by
          have hlt := p.hole_x_le_nfx (by have := i.2; omega : i.1 + 1 ≤ p.ncx)
            (by omega : 1 < p.nx)
          omega⟩) :=
      Prod.ext (Fin.ext ((p.holeToFineIdx_fst_val _ _ _ _).trans (Nat.add_zero _)))
        (Fin.ext ((p.holeToFineIdx_snd_val _ _ _ _).trans (Nat.add_zero _)))
    rw [hnorth]
    simp only [matFF_apply, advectionDiffusionOp2D_apply, Fin.ext_iff, ↓reduceIte]
    have hy_ne : ¬ ((j.1 + 1) * p.ny - 1 = (j.1 + 1) * p.ny) := by
      rw [Nat.add_one_mul]
      omega
    have hy_step : ((j.1 + 1) * p.ny - 1) + 1 = (j.1 + 1) * p.ny := by
      rw [Nat.add_one_mul]
      omega
    simp only [hy_ne, ↓reduceIte, Matrix.poissonTridiag_apply, advectionTridiag_apply,
      hy_step, true_or]
    ring

/-! ### 6. Iterative ASDSM Algorithm (Algorithm 4) and Remark 3.4 -/

/-- Step 6 of Algorithm 4: optimal non-negative step size
`ŝ = argmin_{s ≥ 0} ‖r - s d‖₂`, given by `max(0, (r ⬝ᵥ d) / (d ⬝ᵥ d))` (and `0` when
`d ⬝ᵥ d = 0`). -/
noncomputable def optimalStepSize (r d : Fin p.nfy × Fin p.nfx → ℝ) : ℝ :=
  if dotProduct d d = 0 then 0 else max 0 (dotProduct r d / dotProduct d d)

/-- Definitional equation for `optimalStepSize`. -/
@[simp]
theorem optimalStepSize_apply (r d : Fin p.nfy × Fin p.nfx → ℝ) :
    p.optimalStepSize r d =
      if dotProduct d d = 0 then 0 else max 0 (dotProduct r d / dotProduct d d) := by
  rw [optimalStepSize]

/-- `optimalStepSize r d` is always non-negative (`ŝ ∈ ℝ⁺`). -/
theorem optimalStepSize_nonneg (r d : Fin p.nfy × Fin p.nfx → ℝ) :
    0 ≤ p.optimalStepSize r d := by
  rw [optimalStepSize_apply]
  split_ifs
  · exact le_refl 0
  · exact le_max_left 0 _

private theorem dotProduct_sub_smul_self (r d : Fin p.nfy × Fin p.nfx → ℝ) (t : ℝ) :
    dotProduct (r - t • d) (r - t • d) =
      dotProduct r r - 2 * t * dotProduct r d + t ^ 2 * dotProduct d d := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm d r, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `optimalStepSize r d` minimizes `‖r - s d‖₂²` over all `s ≥ 0`. -/
theorem optimalStepSize_minimizes_residual_norm_sq
    (r d : Fin p.nfy × Fin p.nfx → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    dotProduct (r - p.optimalStepSize r d • d) (r - p.optimalStepSize r d • d) ≤
      dotProduct (r - s • d) (r - s • d) := by
  by_cases hdd : dotProduct d d = 0
  · have hd0 : d = 0 :=
      (vecTwoNorm_eq_zero_iff d).mp (by rw [vecTwoNorm_apply, hdd, Real.sqrt_zero])
    subst hd0
    simp
  · rw [optimalStepSize_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hdd),
      dotProduct_sub_smul_self, dotProduct_sub_smul_self]
    have hdd_pos : 0 < dotProduct d d :=
      lt_of_le_of_ne (dotProduct_self_nonneg d) (Ne.symm hdd)
    set A := dotProduct d d
    set B := dotProduct r d
    set t₀ := max 0 (B / A)
    have hsq_diff :
        (dotProduct r r - 2 * s * B + s ^ 2 * A) -
          (dotProduct r r - 2 * t₀ * B + t₀ ^ 2 * A) =
          A * ((s - B / A) ^ 2 - (t₀ - B / A) ^ 2) := by
      field_simp [hdd]
      ring
    have hcomp : (t₀ - B / A) ^ 2 ≤ (s - B / A) ^ 2 := by
      by_cases hBA : B / A ≤ 0
      · have ht₀ : t₀ = 0 := max_eq_left hBA
        rw [ht₀]
        nlinarith
      · push Not at hBA
        have ht₀ : t₀ = B / A := max_eq_right (le_of_lt hBA)
        rw [ht₀]
        nlinarith
    have hnonneg : 0 ≤ A * ((s - B / A) ^ 2 - (t₀ - B / A) ^ 2) :=
      mul_nonneg (le_of_lt hdd_pos) (sub_nonneg.mpr hcomp)
    linarith

/-- Evaluating at `s = optimalStepSize r d` never increases the squared Euclidean residual norm
`‖r - ŝ d‖₂² ≤ ‖r‖₂²`. -/
theorem residual_norm_sq_optimalStepSize_le (r d : Fin p.nfy × Fin p.nfx → ℝ) :
    dotProduct (r - p.optimalStepSize r d • d) (r - p.optimalStepSize r d • d) ≤
      dotProduct r r := by
  have h := p.optimalStepSize_minimizes_residual_norm_sq r d (le_refl 0)
  simpa using h

/-- Steps 3–7 of Algorithm 4: one ASDSM correction step `u ↦ u + ŝ ẽ_{ff}` from residual
`r_{ff} = b_{ff} - A_{ff} u`. -/
noncomputable def asdsmStep
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (b_ff u : Fin p.nfy × Fin p.nfx → ℝ) :
    Fin p.nfy × Fin p.nfx → ℝ :=
  let r_ff := b_ff - A_ff *ᵥ u
  let e_tilde := p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
    0 (p.projFFToFC *ᵥ r_ff) (p.projFFToCF *ᵥ r_ff) none
  u + p.optimalStepSize r_ff (A_ff *ᵥ e_tilde) • e_tilde

/-- Definitional equation for `asdsmStep`. -/
theorem asdsmStep_def
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : Bool)
    (b_ff u : Fin p.nfy × Fin p.nfx → ℝ) :
    p.asdsmStep A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff u =
      let r_ff := b_ff - A_ff *ᵥ u
      let e_tilde := p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
        0 (p.projFFToFC *ᵥ r_ff) (p.projFFToCF *ᵥ r_ff) none
      u + p.optimalStepSize r_ff (A_ff *ᵥ e_tilde) • e_tilde := by
  rw [asdsmStep]

end MeshParams2D

namespace MeshParams2D

variable (p : MeshParams2D)

/-- Algorithm 4 (`ASDSM`): iterate sequence `u^{(k)}` for `k ≥ 0`, starting at
`u^{(0)} = InitialGuess(b_{ff}, b_{fc}, b_{cf}, b_{cc})` and applying `asdsmStep` at each
step with per-iteration cross-point selection `chooseLeft : ℕ → Bool`. -/
noncomputable def asdsmIter (p : MeshParams2D)
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    ℕ → (Fin p.nfy × Fin p.nfx → ℝ)
  | 0 => p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft 0)
      b_ff b_fc b_cf b_cc
  | k + 1 => p.asdsmStep A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft (k + 1)) b_ff
      (p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
        b_ff b_fc b_cf b_cc k)

/-- Base-case evaluation `u^{(0)}` of `asdsmIter`. -/
@[simp]
theorem asdsmIter_zero
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ)) :
    p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc 0 =
      p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft 0)
        b_ff b_fc b_cf b_cc := by
  rw [asdsmIter]

/-- Recursive step evaluation `u^{(k + 1)}` of `asdsmIter`. -/
@[simp]
theorem asdsmIter_succ
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (k : ℕ) :
    p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
        b_ff b_fc b_cf b_cc (k + 1) =
      p.asdsmStep A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft (k + 1)) b_ff
        (p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
          b_ff b_fc b_cf b_cc k) := by
  rw [asdsmIter]

/-- Remark 3.4(1): the squared Euclidean residual norm `‖b_{ff} - A_{ff} u^{(k)}‖₂²` is
non-increasing at every ASDSM iteration `k ≥ 0`. -/
theorem asdsmIter_residual_norm_sq_antitone
    (A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ)
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (k : ℕ) :
    let u := p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc
    dotProduct (b_ff - A_ff *ᵥ u (k + 1)) (b_ff - A_ff *ᵥ u (k + 1)) ≤
      dotProduct (b_ff - A_ff *ᵥ u k) (b_ff - A_ff *ᵥ u k) := by
  dsimp only
  rw [asdsmIter_succ, asdsmStep_def]
  dsimp only
  set u_k := p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
    b_ff b_fc b_cf b_cc k
  set r_k := b_ff - A_ff *ᵥ u_k
  set e_tilde := p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft (k + 1))
    0 (p.projFFToFC *ᵥ r_k) (p.projFFToCF *ᵥ r_k) none
  have hres :
      b_ff - A_ff *ᵥ (u_k + p.optimalStepSize r_k (A_ff *ᵥ e_tilde) • e_tilde) =
        r_k - p.optimalStepSize r_k (A_ff *ᵥ e_tilde) • (A_ff *ᵥ e_tilde) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, ← sub_sub]
  rw [hres]
  exact p.residual_norm_sq_optimalStepSize_le r_k (A_ff *ᵥ e_tilde)

/-- Remark 3.4(2) / Proposition 3.2(2a): for every iteration `k ≥ 0`, the residual
`b_{ff} - A_{ff} u^{(k)}` of the ASDSM iterate vanishes identically over the holes
`Ω^{h_x, h_y}_{holes}`. -/
theorem asdsmIter_residual_zero_in_holes
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    (b_ff : Fin p.nfy × Fin p.nfx → ℝ) (b_fc : Fin p.ncy × Fin p.nfx → ℝ)
    (b_cf : Fin p.nfy × Fin p.ncx → ℝ) (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (k : ℕ) :
    p.projFFToHoles *ᵥ
      (b_ff - A_ff *ᵥ
        p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc k) =
      0 := by
  induction k with
  | zero =>
    rw [asdsmIter_zero]
    exact p.initialGuess_residual_zero_in_holes A_fc A_cf A_cc interpX interpY reFn
      (chooseLeft 0) b_ff b_fc b_cf b_cc hUnit
  | succ k ih =>
    rw [asdsmIter_succ, asdsmStep_def]
    dsimp only
    set u_k := p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft
      b_ff b_fc b_cf b_cc k
    set r_k := b_ff - A_ff *ᵥ u_k
    set e_tilde := p.initialGuess A_ff A_fc A_cf A_cc interpX interpY reFn (chooseLeft (k + 1))
      0 (p.projFFToFC *ᵥ r_k) (p.projFFToCF *ᵥ r_k) none
    set s_hat := p.optimalStepSize r_k (A_ff *ᵥ e_tilde)
    have hres :
        b_ff - A_ff *ᵥ (u_k + s_hat • e_tilde) = r_k + s_hat • (0 - A_ff *ᵥ e_tilde) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, zero_sub, smul_neg, ← sub_eq_add_neg, ← sub_sub]
    have herr_holes : p.projFFToHoles *ᵥ (0 - A_ff *ᵥ e_tilde) = 0 :=
      p.initialGuess_residual_zero_in_holes A_fc A_cf A_cc interpX interpY reFn
        (chooseLeft (k + 1)) 0 (p.projFFToFC *ᵥ r_k) (p.projFFToCF *ᵥ r_k) none hUnit
    rw [hres, Matrix.mulVec_add, Matrix.mulVec_smul, ih, herr_holes, smul_zero, add_zero]

/-- Remark 3.4 / Proposition 3.2(1): for every ASDSM iterate `k ≥ 0`, `u^{(k)}` coincides with
`u_{ff}` if and only if their skeletons `(I - P_{holes}^{ff} P_{ff}^{holes})` coincide. -/
theorem asdsmIter_eq_fineSol_iff_skeleton_eq
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    {b_ff u_ff : Fin p.nfy × Fin p.nfx → ℝ}
    (b_fc : Fin p.ncy × Fin p.nfx → ℝ) (b_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff)
    (k : ℕ) :
    let u := p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc
    u k = u_ff ↔
      (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u k =
        (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ u_ff :=
  p.eq_fineSol_iff_skeleton_eq_of_residual_zero_in_holes hUnit hSol
    (p.asdsmIter_residual_zero_in_holes A_fc A_cf A_cc interpX interpY reFn chooseLeft
      b_ff b_fc b_cf b_cc hUnit k)

/-- Remark 3.4 / Proposition 3.2(1) in anisotropic restriction form: for every ASDSM iterate
`k ≥ 0`, `u^{(k)} = u_{ff}` if and only if `P_{ff}^{fc} u^{(k)} = P_{ff}^{fc} u_{ff}` and
`P_{ff}^{cf} u^{(k)} = P_{ff}^{cf} u_{ff}`. -/
theorem asdsmIter_eq_fineSol_iff_fc_cf_eq
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    {b_ff u_ff : Fin p.nfy × Fin p.nfx → ℝ}
    (b_fc : Fin p.ncy × Fin p.nfx → ℝ) (b_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnit : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff)
    (k : ℕ) :
    let u := p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc
    u k = u_ff ↔
      p.projFFToFC *ᵥ u k = p.projFFToFC *ᵥ u_ff ∧
        p.projFFToCF *ᵥ u k = p.projFFToCF *ᵥ u_ff :=
  (p.asdsmIter_eq_fineSol_iff_skeleton_eq A_fc A_cf A_cc interpX interpY reFn chooseLeft
    b_fc b_cf b_cc hUnit hSol k).trans (p.skeleton_eq_iff_fc_cf_eq _ _)

/-- Remark 3.4 / Proposition 3.2(2b): for every ASDSM iterate `k ≥ 0`, when `A_{ff}` and
`P_{ff}^{holes} A_{ff} P_{holes}^{ff}` are invertible and `u^{(k)} ≠ u_{ff}`, the skeleton part
`(I - P_{holes}^{ff} P_{ff}^{holes}) (b_{ff} - A_{ff} u^{(k)})` of the residual is nonzero. -/
theorem asdsmIter_residual_skeleton_nonzero_of_ne
    {A_ff : Matrix (Fin p.nfy × Fin p.nfx) (Fin p.nfy × Fin p.nfx) ℝ}
    (A_fc : Matrix (Fin p.ncy × Fin p.nfx) (Fin p.ncy × Fin p.nfx) ℝ)
    (A_cf : Matrix (Fin p.nfy × Fin p.ncx) (Fin p.nfy × Fin p.ncx) ℝ)
    (A_cc : Matrix (Fin p.ncy × Fin p.ncx) (Fin p.ncy × Fin p.ncx) ℝ)
    (interpX : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.ncy × Fin p.nfx → ℝ)
    (interpY : (Fin p.ncy × Fin p.ncx → ℝ) → Fin p.nfy × Fin p.ncx → ℝ)
    (reFn : (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ) →
      (Fin p.ncy × Fin p.ncx → ℝ) → (Fin p.ncy × Fin p.ncx → ℝ))
    (chooseLeft : ℕ → Bool)
    {b_ff u_ff : Fin p.nfy × Fin p.nfx → ℝ}
    (b_fc : Fin p.ncy × Fin p.nfx → ℝ) (b_cf : Fin p.nfy × Fin p.ncx → ℝ)
    (b_cc : Option (Fin p.ncy × Fin p.ncx → ℝ))
    (hUnitFF : IsUnit A_ff)
    (hUnitHoles : IsUnit (p.projFFToHoles * A_ff * p.projHolesToFF))
    (hSol : A_ff *ᵥ u_ff = b_ff)
    (k : ℕ)
    (hne :
      p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc k ≠
        u_ff) :
    (1 - p.projHolesToFF * p.projFFToHoles) *ᵥ
      (b_ff - A_ff *ᵥ
        p.asdsmIter A_ff A_fc A_cf A_cc interpX interpY reFn chooseLeft b_ff b_fc b_cf b_cc k) ≠
      0 :=
  p.residual_skeleton_nonzero_of_ne hUnitFF hSol
    (p.asdsmIter_residual_zero_in_holes A_fc A_cf A_cc interpX interpY reFn chooseLeft
      b_ff b_fc b_cf b_cc hUnitHoles k)
    hne

end MeshParams2D

/-! ### 7. Concrete Intended-Domain Instantiation on the Section 3 Model Problem -/

/-- Section 3 didactic mesh parameters (`N_f^{(x)} = N_f^{(y)} = 24`, `N_c^{(x)} = N_c^{(y)} = 4`,
`n_x = n_y = 5`). -/
def section3ModelParams : MeshParams2D where
  ncx := 4
  nfx := 24
  ncy := 4
  nfy := 24
  nx := 5
  ny := 5
  hx_compat := rfl
  hy_compat := rfl

/-- Grid dimensions of `section3ModelParams`: `N_f^{(x)} = N_f^{(y)} = 24`,
`N_c^{(x)} = N_c^{(y)} = 4`, and `n_x = n_y = 5`. -/
theorem section3ModelParams_dims :
    section3ModelParams.nfx = 24 ∧ section3ModelParams.nfy = 24 ∧
      section3ModelParams.ncx = 4 ∧ section3ModelParams.ncy = 4 ∧
      section3ModelParams.nx = 5 ∧ section3ModelParams.ny = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On the Section 3 model (`N_f = 24, N_c = 4, α = 1, β = 0`), the hole-projected fine Poisson
operator `P_{ff}^{holes} A_{ff} P_{holes}^{ff}` is invertible and every ASDSM iterate `u^{(k)}`
has zero residual in all 25 hole subdomains. -/
theorem section3Model_asdsmIter_residual_zero_in_holes
    (b_ff : Fin section3ModelParams.nfy × Fin section3ModelParams.nfx → ℝ)
    (b_fc : Fin section3ModelParams.ncy × Fin section3ModelParams.nfx → ℝ)
    (b_cf : Fin section3ModelParams.nfy × Fin section3ModelParams.ncx → ℝ)
    (b_cc : Option (Fin section3ModelParams.ncy × Fin section3ModelParams.ncx → ℝ))
    (k : ℕ) :
    section3ModelParams.projFFToHoles *ᵥ
      (b_ff - section3ModelParams.matFF 1 0 *ᵥ
        section3ModelParams.asdsmIter
          (section3ModelParams.matFF 1 0)
          (section3ModelParams.matFC 1 0)
          (section3ModelParams.matCF 1 0)
          (section3ModelParams.matCC 1 0)
          section3ModelParams.linearSplineX
          section3ModelParams.linearSplineY
          (fun u1 u2 ucc ↦ u1 + u2 - ucc)
          (fun _ ↦ true)
          b_ff b_fc b_cf b_cc k) = 0 :=
  section3ModelParams.asdsmIter_residual_zero_in_holes
    (section3ModelParams.matFC 1 0)
    (section3ModelParams.matCF 1 0)
    (section3ModelParams.matCC 1 0)
    section3ModelParams.linearSplineX
    section3ModelParams.linearSplineY
    (fun u1 u2 ucc ↦ u1 + u2 - ucc)
    (fun _ ↦ true)
    b_ff b_fc b_cf b_cc
    (section3ModelParams.isUnit_projFFToHoles_mul_matFF_mul_projHolesToFF
      zero_lt_one (by decide) (by decide))
    k

end Papers.arxiv_2303_01163
