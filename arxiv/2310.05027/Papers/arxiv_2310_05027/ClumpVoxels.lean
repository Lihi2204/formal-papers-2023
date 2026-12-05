module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Ostanin, Vasileios Angelidakis, Timo
   Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart, "Rigid Clumps in the MercuryDPM
   Particle Dynamics Code", arXiv:2310.05027, https://arxiv.org/abs/2310.05027. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.VoxelInertia
public import Papers.arxiv_2310_05027.ClumpPebbles

/-!
# Voxel Discretization and $O(1/N)$ Convergence for Rigid Pebble Clumps

Formalization of the cubic voxel-grid inertia algorithm (Section 3.3.2, equations `(6)`--`(10)`)
and the $O(1/N)$ convergence benchmark (Section 4.1) in Ostanin, Angelidakis, Plath, Pourandi,
Thornton, and Weinhart, *Rigid Clumps in the MercuryDPM Particle Dynamics Code*
(`arXiv:2310.05027v1`):

1. **Binary voxel mask and discrete voxel moments (`(6)`--`(10)`)**: `clumpVoxelMask`,
   `voxelClumpMass`, `voxelClumpFirstMoment`, `voxelClumpCOM`, `voxelClumpShiftedCenter`,
   `voxelCellInertia`, `voxelClumpInertiaAbout`, and `voxelClumpInertia`, together with
   explicit triple-sum forms over `(m, n, k) : Fin N × Fin N × Fin N` and exact algebraic
   identities equating them to `Dynamics.voxelGridMass`, `Dynamics.voxelGridFirstMoment`,
   `Dynamics.voxelGridCOM`, and `Dynamics.voxelGridInertiaTensorAbout` on `clumpRegion C`.
2. **Unconditional $O(1/N)$ convergence and two-sphere benchmark**:
   - `voxelClump_converges`: $O(1/N)$ convergence of `voxelClumpMass`, `voxelClumpFirstMoment`,
     `voxelClumpCOM`, `voxelClumpInertiaAbout`, and `voxelClumpInertia` to the exact continuous
     Lebesgue moments of `clumpRegion C` for any finite clump of positive-radius balls inside
     `Dynamics.voxelCube origin L`.
   - `twoUnitOverlapClump_exact_mass` and `twoUnitOverlapClump_voxel_converges`: specialization
     to the Section 4.1 overlapping two-sphere benchmark (`twoUnitOverlapClump`).

## Main declarations

- **Mask and discrete moments**: `clumpVoxelMask`, `clumpVoxelMask_def`,
  `clumpVoxelMask_eq_indicator`, `clumpVoxelMask_of_mem`, `clumpVoxelMask_of_notMem`,
  `voxelClumpMass`, `voxelClumpMass_def`, `voxelClumpFirstMoment`, `voxelClumpFirstMoment_def`,
  `voxelClumpCOM`, `voxelClumpCOM_def`, `voxelClumpShiftedCenter`,
  `voxelClumpShiftedCenter_def`, `voxelClumpShiftedCenter_apply`, `voxelCellInertia`,
  `voxelCellInertia_def`, `voxelCellInertia_eq_pointInertiaMatrix`, `voxelClumpInertiaAbout`,
  `voxelClumpInertiaAbout_def`, `voxelClumpInertia`, `voxelClumpInertia_def`.
- **Equivalence with `Dynamics.voxelGrid*`**: `voxelClumpMass_eq_voxelGridMass`,
  `voxelClumpFirstMoment_eq_voxelGridFirstMoment`, `voxelClumpCOM_eq_voxelGridCOM`,
  `voxelClumpInertiaAbout_eq_voxelGridInertiaTensorAbout`,
  `voxelClumpInertia_eq_voxelGridInertiaTensorAbout`, `voxelClumpMass_eq_triple_sum`,
  `voxelClumpFirstMoment_eq_triple_sum`, `voxelClumpInertia_eq_triple_sum`.
- **$O(1/N)$ convergence and Section 4.1 benchmark**: `voxelClump_converges`,
  `twoUnitOverlapClump_subset_voxelCube`, `twoUnitOverlapClump_exact_mass`,
  `twoUnitOverlapClump_voxel_converges`.

## Source correspondence

From `paper_arxiv.tex` (`arXiv:2310.05027v1`):
- **Section 3.3.2, Equations `(6)`--`(10)`** (Summation over voxels): `clumpVoxelMask`,
  `voxelClumpMass`, `voxelClumpFirstMoment`, `voxelClumpCOM`, `voxelClumpShiftedCenter`
  (clarifying the source's notation reuse $\mathbf{x}_j := \mathbf{x}_j - \mathbf{x}_c$ in `(8)`
  for shifted voxel centers $\mathbf{x}(m,n,k) - \mathbf{x}_c$), `voxelCellInertia`,
  `voxelClumpInertia`, and `voxelClumpMass_eq_triple_sum`--`voxelClumpInertia_eq_triple_sum`.
- **Section 4.1** (Computation of TOI -- precision of the summation): `voxelClump_converges`,
  `twoUnitOverlapClump_exact_mass`, and `twoUnitOverlapClump_voxel_converges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_05027

open MeasureTheory Metric Set
open scoped Matrix RealInnerProductSpace

/-! ### 1. Voxel mask and discrete clump inertia summation (Section 3.3.2) -/

section VoxelSummation

/-- Binary voxel mask $\mathcal{M}(m,n,k) \in \{0, 1\}$ equal to `1` when the voxel center
`Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k` lies in `clumpRegion C`, and `0`
otherwise. -/
noncomputable def clumpVoxelMask {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) : ℝ := by
  classical
  exact if Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k ∈ clumpRegion C then 1 else 0

/-- Definitional unfolding of `clumpVoxelMask`. -/
theorem clumpVoxelMask_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) :
    clumpVoxelMask C origin L N k =
      (clumpRegion C).indicator (fun _ ↦ (1 : ℝ))
        (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k) := by
  dsimp only [clumpVoxelMask]
  by_cases hk : Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k ∈ clumpRegion C
  · simp [hk]
  · simp [hk]

/-- Equivalence between `clumpVoxelMask` and `Set.indicator (clumpRegion C) (fun _ ↦ 1)`. -/
@[simp, grind =]
theorem clumpVoxelMask_eq_indicator {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) :
    clumpVoxelMask C origin L N k =
      (clumpRegion C).indicator (fun _ ↦ (1 : ℝ))
        (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k) :=
  clumpVoxelMask_def C origin L N k

/-- Evaluation of `clumpVoxelMask` when the voxel center belongs to `clumpRegion C`. -/
theorem clumpVoxelMask_of_mem {ι : Type*} {C : PebbleClump ι}
    {origin : EuclideanSpace ℝ (Fin 3)} {L : ℝ} {N : ℕ} {k : Fin 3 → ℕ}
    (hk : Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k ∈ clumpRegion C) :
    clumpVoxelMask C origin L N k = 1 := by
  simp [hk]

/-- Evaluation of `clumpVoxelMask` when the voxel center does not belong to `clumpRegion C`. -/
theorem clumpVoxelMask_of_notMem {ι : Type*} {C : PebbleClump ι}
    {origin : EuclideanSpace ℝ (Fin 3)} {L : ℝ} {N : ℕ} {k : Fin 3 → ℕ}
    (hk : Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k ∉ clumpRegion C) :
    clumpVoxelMask C origin L N k = 0 := by
  simp [hk]

/-- Voxel-discretized clump mass $\sum_{m,n,k} \mathcal{M}(m,n,k) \rho d^3$ (`(6)`). -/
noncomputable def voxelClumpMass {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : ℝ :=
  let d := Dynamics.voxelSide N L
  ∑ idx : Fin 3 → Fin N,
    clumpVoxelMask C origin L N (fun a ↦ (idx a).val) * (C.ρ * d ^ 3)

/-- Definitional unfolding of `voxelClumpMass`. -/
theorem voxelClumpMass_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpMass C origin L N =
      let d := Dynamics.voxelSide N L
      ∑ idx : Fin 3 → Fin N,
        clumpVoxelMask C origin L N (fun a ↦ (idx a).val) * (C.ρ * d ^ 3) := by
  dsimp only [voxelClumpMass]

/-- Voxel-discretized clump first moment $\sum_{m,n,k} \mathcal{M}(m,n,k) \mathbf{x}(m,n,k)
\rho d^3$. -/
noncomputable def voxelClumpFirstMoment {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  let d := Dynamics.voxelSide N L
  ∑ idx : Fin 3 → Fin N,
    (clumpVoxelMask C origin L N (fun a ↦ (idx a).val) * (C.ρ * d ^ 3)) •
      Dynamics.voxelCenter origin d (fun a ↦ (idx a).val)

/-- Definitional unfolding of `voxelClumpFirstMoment`. -/
theorem voxelClumpFirstMoment_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpFirstMoment C origin L N =
      let d := Dynamics.voxelSide N L
      ∑ idx : Fin 3 → Fin N,
        (clumpVoxelMask C origin L N (fun a ↦ (idx a).val) * (C.ρ * d ^ 3)) •
          Dynamics.voxelCenter origin d (fun a ↦ (idx a).val) := by
  dsimp only [voxelClumpFirstMoment]

/-- Voxel-discretized clump center of mass $\mathbf{x}_c = \frac{1}{M}\sum_{m,n,k}
\mathcal{M}(m,n,k) \mathbf{x}(m,n,k) \rho d^3$ (`(7)`). -/
noncomputable def voxelClumpCOM {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (voxelClumpMass C origin L N)⁻¹ • voxelClumpFirstMoment C origin L N

/-- Definitional unfolding of `voxelClumpCOM`. -/
theorem voxelClumpCOM_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpCOM C origin L N =
      (voxelClumpMass C origin L N)⁻¹ • voxelClumpFirstMoment C origin L N := by
  dsimp only [voxelClumpCOM]

/-- Voxel center $\mathbf{x}(m,n,k) - \mathbf{x}_c$ shifted to the discrete clump center of mass
(`(8)`, where the source writes $\mathbf{x}_j := \mathbf{x}_j - \mathbf{x}_c$). -/
noncomputable def voxelClumpShiftedCenter {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k - voxelClumpCOM C origin L N

/-- Definitional unfolding of `voxelClumpShiftedCenter`. -/
theorem voxelClumpShiftedCenter_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) :
    voxelClumpShiftedCenter C origin L N k =
      Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k - voxelClumpCOM C origin L N := by
  dsimp only [voxelClumpShiftedCenter]

/-- Coordinate `a` of `voxelClumpShiftedCenter`. -/
@[simp, grind =]
theorem voxelClumpShiftedCenter_apply {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (k : Fin 3 → ℕ) (a : Fin 3) :
    voxelClumpShiftedCenter C origin L N k a =
      Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k a -
        voxelClumpCOM C origin L N a := by
  dsimp only [voxelClumpShiftedCenter, PiLp.sub_apply]

/-- Contribution $\mathcal{M}(m,n,k) \mathbf{I}_{mnk}$ of a single voxel cell to the clump
inertia tensor about basepoint `c` (`(10)`). -/
noncomputable def voxelCellInertia {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := Dynamics.voxelSide N L
  let m := clumpVoxelMask C origin L N k * (C.ρ * d ^ 3)
  let q := Dynamics.voxelCenter origin d k - c
  let x := q 0; let y := q 1; let z := q 2
  m • Matrix.of
    ![![y ^ 2 + z ^ 2, -x * y, -x * z],
      ![-x * y, x ^ 2 + z ^ 2, -y * z],
      ![-x * z, -y * z, x ^ 2 + y ^ 2]]

/-- Definitional unfolding of `voxelCellInertia`. -/
theorem voxelCellInertia_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℕ) :
    voxelCellInertia C origin L N c k =
      let d := Dynamics.voxelSide N L
      let m := clumpVoxelMask C origin L N k * (C.ρ * d ^ 3)
      let q := Dynamics.voxelCenter origin d k - c
      let x := q 0; let y := q 1; let z := q 2
      m • Matrix.of
        ![![y ^ 2 + z ^ 2, -x * y, -x * z],
          ![-x * y, x ^ 2 + z ^ 2, -y * z],
          ![-x * z, -y * z, x ^ 2 + y ^ 2]] := by
  dsimp only [voxelCellInertia]

/-- Exact equality between `voxelCellInertia` and `Dynamics.pointInertiaMatrix`. -/
theorem voxelCellInertia_eq_pointInertiaMatrix {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℕ) :
    voxelCellInertia C origin L N c k =
      Dynamics.pointInertiaMatrix
        (clumpVoxelMask C origin L N k * (C.ρ * Dynamics.voxelSide N L ^ 3))
        (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) k - c).ofLp := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [voxelCellInertia_def, Dynamics.pointInertiaMatrix_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      smul_eq_mul, dotProduct, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Voxel-discretized clump inertia tensor about an arbitrary basepoint `c`. -/
noncomputable def voxelClumpInertiaAbout {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ idx : Fin 3 → Fin N, voxelCellInertia C origin L N c (fun a ↦ (idx a).val)

/-- Definitional unfolding of `voxelClumpInertiaAbout`. -/
theorem voxelClumpInertiaAbout_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    voxelClumpInertiaAbout C origin L N c =
      ∑ idx : Fin 3 → Fin N, voxelCellInertia C origin L N c (fun a ↦ (idx a).val) := by
  dsimp only [voxelClumpInertiaAbout]

/-- Voxel-discretized clump inertia tensor $\mathbf{I} = \sum_{m,n,k} \mathbf{I}_{mnk}$ about the
discrete center of mass `voxelClumpCOM C origin L N` (`(9)`--`(10)`). -/
noncomputable def voxelClumpInertia {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  voxelClumpInertiaAbout C origin L N (voxelClumpCOM C origin L N)

/-- Definitional unfolding of `voxelClumpInertia`. -/
theorem voxelClumpInertia_def {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpInertia C origin L N =
      voxelClumpInertiaAbout C origin L N (voxelClumpCOM C origin L N) := by
  dsimp only [voxelClumpInertia]

/-- `voxelClumpMass` equals `Dynamics.voxelGridMass C.ρ (clumpRegion C)`. -/
theorem voxelClumpMass_eq_voxelGridMass {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpMass C origin L N = Dynamics.voxelGridMass C.ρ (clumpRegion C) origin L N := by
  simp [voxelClumpMass_def, Dynamics.voxelGridMass_def]

/-- `voxelClumpFirstMoment` equals `Dynamics.voxelGridFirstMoment C.ρ (clumpRegion C)`. -/
theorem voxelClumpFirstMoment_eq_voxelGridFirstMoment {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpFirstMoment C origin L N =
      Dynamics.voxelGridFirstMoment C.ρ (clumpRegion C) origin L N := by
  simp [voxelClumpFirstMoment_def, Dynamics.voxelGridFirstMoment_def]

/-- For nonzero density `C.ρ ≠ 0`, `voxelClumpCOM` equals
`Dynamics.voxelGridCOM (clumpRegion C)`. -/
theorem voxelClumpCOM_eq_voxelGridCOM {ι : Type*} (C : PebbleClump ι) (hρ : C.ρ ≠ 0)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpCOM C origin L N = Dynamics.voxelGridCOM (clumpRegion C) origin L N := by
  have hm : voxelClumpMass C origin L N =
      C.ρ * Dynamics.voxelGridMass 1 (clumpRegion C) origin L N := by
    rw [voxelClumpMass_def, Dynamics.voxelGridMass_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [clumpVoxelMask_eq_indicator, one_mul]
    ring
  have hfm : voxelClumpFirstMoment C origin L N =
      C.ρ • Dynamics.voxelGridFirstMoment 1 (clumpRegion C) origin L N := by
    rw [voxelClumpFirstMoment_def, Dynamics.voxelGridFirstMoment_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [clumpVoxelMask_eq_indicator, one_mul, ← smul_smul]
    rw [smul_comm]
  rw [voxelClumpCOM_def, Dynamics.voxelGridCOM_def, hm, hfm, mul_inv_rev,
    mul_comm (Dynamics.voxelGridMass 1 (clumpRegion C) origin L N)⁻¹,
    ← smul_smul, smul_comm C.ρ⁻¹, smul_smul (C.ρ⁻¹) C.ρ, inv_mul_cancel₀ hρ, one_smul]

/-- `voxelClumpInertiaAbout` equals `Dynamics.voxelGridInertiaTensorAbout C.ρ (clumpRegion C)`. -/
theorem voxelClumpInertiaAbout_eq_voxelGridInertiaTensorAbout {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (c : EuclideanSpace ℝ (Fin 3)) :
    voxelClumpInertiaAbout C origin L N c =
      Dynamics.voxelGridInertiaTensorAbout C.ρ (clumpRegion C) origin L N c := by
  rw [voxelClumpInertiaAbout_def, Dynamics.voxelGridInertiaTensorAbout_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [voxelCellInertia_eq_pointInertiaMatrix, clumpVoxelMask_eq_indicator]

/-- For `C.ρ ≠ 0`, `voxelClumpInertia` equals `Dynamics.voxelGridInertiaTensorAbout` evaluated
at `Dynamics.voxelGridCOM (clumpRegion C)`. -/
theorem voxelClumpInertia_eq_voxelGridInertiaTensorAbout {ι : Type*} (C : PebbleClump ι)
    (hρ : C.ρ ≠ 0) (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpInertia C origin L N =
      Dynamics.voxelGridInertiaTensorAbout C.ρ (clumpRegion C) origin L N
        (Dynamics.voxelGridCOM (clumpRegion C) origin L N) := by
  rw [voxelClumpInertia_def, voxelClumpCOM_eq_voxelGridCOM C hρ,
    voxelClumpInertiaAbout_eq_voxelGridInertiaTensorAbout]

private def finThreeEquivProd (N : ℕ) : (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N where
  toFun idx := (idx 0, idx 1, idx 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv idx := by ext a; fin_cases a <;> rfl
  right_inv p := by rcases p with ⟨m, n, k⟩; rfl

private lemma sum_fin_three_eq_triple_sum {M : Type*} [AddCommMonoid M] (N : ℕ)
    (f : (Fin 3 → Fin N) → M) :
    (∑ idx : Fin 3 → Fin N, f idx) =
      ∑ m : Fin N, ∑ n : Fin N, ∑ k : Fin N, f ![m, n, k] := by
  rw [← Equiv.sum_comp (finThreeEquivProd N).symm]
  simp [finThreeEquivProd, Fintype.sum_prod_type]

/-- Explicit triple-sum representation of `voxelClumpMass` over `(m, n, k)` (`(6)`). -/
theorem voxelClumpMass_eq_triple_sum {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpMass C origin L N =
      let d := Dynamics.voxelSide N L
      ∑ m : Fin N, ∑ n : Fin N, ∑ k : Fin N,
        clumpVoxelMask C origin L N ![m.val, n.val, k.val] * (C.ρ * d ^ 3) := by
  rw [voxelClumpMass_def, sum_fin_three_eq_triple_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (fun a : Fin 3 ↦ ((![m, n, k] : Fin 3 → Fin N) a).val) = ![m.val, n.val, k.val] := by
    ext a; fin_cases a <;> rfl
  rw [hvec]

/-- Explicit triple-sum representation of `voxelClumpFirstMoment` over `(m, n, k)` (`(7)`). -/
theorem voxelClumpFirstMoment_eq_triple_sum {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpFirstMoment C origin L N =
      let d := Dynamics.voxelSide N L
      ∑ m : Fin N, ∑ n : Fin N, ∑ k : Fin N,
        (clumpVoxelMask C origin L N ![m.val, n.val, k.val] * (C.ρ * d ^ 3)) •
          Dynamics.voxelCenter origin d ![m.val, n.val, k.val] := by
  rw [voxelClumpFirstMoment_def, sum_fin_three_eq_triple_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (fun a : Fin 3 ↦ ((![m, n, k] : Fin 3 → Fin N) a).val) = ![m.val, n.val, k.val] := by
    ext a; fin_cases a <;> rfl
  rw [hvec]

/-- Explicit triple-sum representation of `voxelClumpInertia` over `(m, n, k)` (`(9)`). -/
theorem voxelClumpInertia_eq_triple_sum {ι : Type*} (C : PebbleClump ι)
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) :
    voxelClumpInertia C origin L N =
      ∑ m : Fin N, ∑ n : Fin N, ∑ k : Fin N,
        voxelCellInertia C origin L N (voxelClumpCOM C origin L N) ![m.val, n.val, k.val] := by
  rw [voxelClumpInertia_def, voxelClumpInertiaAbout_def, sum_fin_three_eq_triple_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hvec : (fun a : Fin 3 ↦ ((![m, n, k] : Fin 3 → Fin N) a).val) = ![m.val, n.val, k.val] := by
    ext a; fin_cases a <;> rfl
  rw [hvec]

end VoxelSummation

/-! ### 2. Unconditional $O(1/N)$ convergence and two-sphere benchmark (Section 4.1) -/

section VoxelConvergence

private lemma pointInertiaMatrix_entry_abs_le (m : ℝ) (q : Fin 3 → ℝ) (a b : Fin 3) :
    |Dynamics.pointInertiaMatrix m q a b| ≤ 2 * |m| * (∑ k : Fin 3, |q k|) ^ 2 := by
  rw [Dynamics.pointInertiaMatrix_apply, abs_mul]
  have hq : ∀ c : Fin 3, |q c| ≤ ∑ k : Fin 3, |q k| := fun c ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (q k)) (Finset.mem_univ c)
  have hS : 0 ≤ ∑ k : Fin 3, |q k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (q k)
  have hdot : |q ⬝ᵥ q| ≤ (∑ k : Fin 3, |q k|) ^ 2 := by
    rw [dotProduct]
    calc
      |∑ k : Fin 3, q k * q k| ≤ ∑ k : Fin 3, |q k * q k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 3, |q k| * |q k| := by simp [abs_mul]
      _ ≤ ∑ k : Fin 3, |q k| * (∑ j : Fin 3, |q j|) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hq k) (abs_nonneg _)
      _ = (∑ k : Fin 3, |q k|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hab : |q a * q b| ≤ (∑ k : Fin 3, |q k|) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (hq a) (hq b) (abs_nonneg _) hS
  have hdiff : |(if a = b then q ⬝ᵥ q else 0) - q a * q b| ≤ 2 * (∑ k : Fin 3, |q k|) ^ 2 := by
    calc
      |(if a = b then q ⬝ᵥ q else 0) - q a * q b|
        ≤ |if a = b then q ⬝ᵥ q else 0| + |q a * q b| := abs_sub _ _
      _ ≤ (∑ k : Fin 3, |q k|) ^ 2 + (∑ k : Fin 3, |q k|) ^ 2 := by
          split_ifs
          · exact add_le_add hdot hab
          · simp only [abs_zero]
            exact add_le_add (sq_nonneg _) hab
      _ = 2 * (∑ k : Fin 3, |q k|) ^ 2 := by ring
  calc
    |m| * |(if a = b then q ⬝ᵥ q else 0) - q a * q b|
      ≤ |m| * (2 * (∑ k : Fin 3, |q k|) ^ 2) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = 2 * |m| * (∑ k : Fin 3, |q k|) ^ 2 := by ring

private lemma voxelGridInertiaTensorAbout_shift (ρ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (origin : EuclideanSpace ℝ (Fin 3)) (L : ℝ) (N : ℕ) (p : EuclideanSpace ℝ (Fin 3))
    (hM : Dynamics.voxelGridMass ρ S origin L N ≠ 0) :
    let c_d := (Dynamics.voxelGridMass ρ S origin L N)⁻¹ •
      Dynamics.voxelGridFirstMoment ρ S origin L N
    Dynamics.voxelGridInertiaTensorAbout ρ S origin L N p =
      Dynamics.voxelGridInertiaTensorAbout ρ S origin L N c_d +
        Dynamics.pointInertiaMatrix (Dynamics.voxelGridMass ρ S origin L N) (c_d - p).ofLp := by
  intro c_d
  let d := Dynamics.voxelSide N L
  let m : (Fin 3 → Fin N) → ℝ := fun idx ↦
    S.indicator (fun _ ↦ (1 : ℝ)) (Dynamics.voxelCenter origin d (fun k ↦ (idx k).val)) *
      (ρ * d ^ 3)
  let x : (Fin 3 → Fin N) → Fin 3 → ℝ := fun idx ↦
    (Dynamics.voxelCenter origin d (fun k ↦ (idx k).val)).ofLp
  have hcomp := Dynamics.composite_steiner m x (fun _ ↦ 0) p.ofLp hM
  have hc_eq : (∑ idx : Fin 3 → Fin N, m idx)⁻¹ • ∑ idx : Fin 3 → Fin N, m idx • x idx =
      c_d.ofLp := by
    ext a
    simp [c_d, m, x, d, Dynamics.voxelGridMass_def, Dynamics.voxelGridFirstMoment_def,
      Finset.sum_apply]
  dsimp only at hcomp
  rw [hc_eq] at hcomp
  simpa only [zero_add, Dynamics.voxelGridInertiaTensorAbout_def, m, x, d,
    Dynamics.voxelGridMass_def, ← WithLp.ofLp_sub] using hcomp

/-- Unconditional $O(1/N)$ convergence of voxel-discretized clump mass, first moment, center of
mass, and inertia tensor (both about an arbitrary basepoint `p` and about the discrete center of
mass `voxelClumpCOM`) to the exact continuous clump moments for any finite pebble clump with
positive radii contained in `Dynamics.voxelCube origin L` (Section 4.1). -/
theorem voxelClump_converges {ι : Type*} [Finite ι] (C : PebbleClump ι) (hρ : C.ρ ≠ 0)
    (hr : ∀ i, 0 < C.radius i) (origin : EuclideanSpace ℝ (Fin 3)) {L : ℝ} (hL : 0 ≤ L)
    (hsub : clumpRegion C ⊆ Dynamics.voxelCube origin L) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      |Dynamics.setMass C.ρ (clumpRegion C) - voxelClumpMass C origin L N| ≤ K / (N : ℝ) ∧
      ‖Dynamics.setFirstMoment C.ρ (clumpRegion C) - voxelClumpFirstMoment C origin L N‖ ≤
        K / (N : ℝ) ∧
      ‖Dynamics.setCOM (clumpRegion C) - voxelClumpCOM C origin L N‖ ≤ K / (N : ℝ) ∧
      (∀ a b : Fin 3,
        |(Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) p -
            voxelClumpInertiaAbout C origin L N p) a b| ≤ K / (N : ℝ)) ∧
      (∀ a b : Fin 3,
        |(Dynamics.setInertiaTensorAbout C.ρ (clumpRegion C) (Dynamics.setCOM (clumpRegion C)) -
            voxelClumpInertia C origin L N) a b| ≤ K / (N : ℝ)) := by
  have hsub' : (⋃ i : ι, Metric.ball (C.center i) (C.radius i)) ⊆ Dynamics.voxelCube origin L := by
    simpa only [clumpRegion_def] using hsub
  obtain ⟨K₀, hK₀, hconv₀⟩ := Dynamics.voxelDiscretization_converges_iUnion_ball
    C.ρ C.center C.radius hr origin hL hsub' p
  obtain ⟨K₁, hK₁, hconv₁⟩ := Dynamics.voxelDiscretization_converges_iUnion_ball
    C.ρ C.center C.radius hr origin hL hsub' (Dynamics.setCOM (clumpRegion C))
  set M_c := Dynamics.setMass C.ρ (clumpRegion C)
  let K_shift := 18 * (|M_c| + K₀) * K₀ ^ 2
  refine ⟨max (max K₀ K₁) (K₁ + K_shift),
    le_trans hK₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hm₀, hfm₀, hcom₀, hI₀⟩ := hconv₀ N hN
  obtain ⟨_, _, _, hI₁⟩ := hconv₁ N hN
  rw [← clumpRegion_def] at hm₀ hfm₀ hcom₀ hI₀ hI₁
  have hK₀_le : K₀ / (N : ℝ) ≤ max (max K₀ K₁) (K₁ + K_shift) / (N : ℝ) :=
    div_le_div_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hNpos.le
  have hK₁_le : K₁ / (N : ℝ) ≤ max (max K₀ K₁) (K₁ + K_shift) / (N : ℝ) :=
    div_le_div_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hNpos.le
  have hKsum_le : (K₁ + K_shift) / (N : ℝ) ≤ max (max K₀ K₁) (K₁ + K_shift) / (N : ℝ) :=
    div_le_div_of_nonneg_right (le_max_right _ _) hNpos.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [voxelClumpMass_eq_voxelGridMass]; exact hm₀.trans hK₀_le
  · rw [voxelClumpFirstMoment_eq_voxelGridFirstMoment]; exact hfm₀.trans hK₀_le
  · rw [voxelClumpCOM_eq_voxelGridCOM C hρ]; exact hcom₀.trans hK₀_le
  · intro a b; rw [voxelClumpInertiaAbout_eq_voxelGridInertiaTensorAbout]
    exact (hI₀ a b).trans hK₀_le
  · intro a b
    rw [voxelClumpInertia_eq_voxelGridInertiaTensorAbout C hρ]
    set S := clumpRegion C
    set c_c := Dynamics.setCOM S
    set c_d := Dynamics.voxelGridCOM S origin L N
    set M_d := Dynamics.voxelGridMass C.ρ S origin L N
    by_cases hMd0 : M_d = 0
    · have hMd1 : Dynamics.voxelGridMass 1 S origin L N = 0 := by
        have hrel : M_d = C.ρ * Dynamics.voxelGridMass 1 S origin L N := by
          change Dynamics.voxelGridMass C.ρ (clumpRegion C) origin L N =
            C.ρ * Dynamics.voxelGridMass 1 (clumpRegion C) origin L N
          rw [← voxelClumpMass_eq_voxelGridMass, voxelClumpMass_def, Dynamics.voxelGridMass_def,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          simp only [clumpVoxelMask_eq_indicator, one_mul]; ring
        rw [hMd0] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left hρ
      have hterm0 : ∀ idx : Fin 3 → Fin N,
          S.indicator (fun _ ↦ (1 : ℝ))
            (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) (fun k ↦ (idx k).val)) *
            (C.ρ * Dynamics.voxelSide N L ^ 3) = 0 := fun idx ↦ by
        have hnonneg : ∀ idx' : Fin 3 → Fin N,
            0 ≤ S.indicator (fun _ ↦ (1 : ℝ))
              (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) (fun k ↦ (idx' k).val)) *
              (1 * Dynamics.voxelSide N L ^ 3) := fun idx' ↦ by
          have h1 : 0 ≤ S.indicator (fun _ ↦ (1 : ℝ))
              (Dynamics.voxelCenter origin (Dynamics.voxelSide N L)
                (fun k ↦ (idx' k).val)) := by
            by_cases hx : Dynamics.voxelCenter origin (Dynamics.voxelSide N L)
                (fun k ↦ (idx' k).val) ∈ S <;> simp [hx]
          have hd_nonneg : 0 ≤ Dynamics.voxelSide N L := div_nonneg hL (Nat.cast_nonneg N)
          positivity
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun idx' _ ↦ hnonneg idx')).mp
          (by simpa [Dynamics.voxelGridMass_def] using hMd1) idx (Finset.mem_univ idx)
        rw [one_mul] at h0
        calc
          S.indicator (fun _ ↦ (1 : ℝ))
              (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) (fun k ↦ (idx k).val)) *
              (C.ρ * Dynamics.voxelSide N L ^ 3)
            = C.ρ * (S.indicator (fun _ ↦ (1 : ℝ))
                (Dynamics.voxelCenter origin (Dynamics.voxelSide N L) (fun k ↦ (idx k).val)) *
                Dynamics.voxelSide N L ^ 3) := by ring
          _ = 0 := by rw [h0, mul_zero]
      have hId0 : Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_d = 0 := by
        ext i j
        rw [Dynamics.voxelGridInertiaTensorAbout_def, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        simp [hterm0 idx]
      have hId_c : Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_c = 0 := by
        ext i j
        rw [Dynamics.voxelGridInertiaTensorAbout_def, Matrix.sum_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        simp [hterm0 idx]
      have h1_ab := hI₁ a b
      rw [hId_c, sub_zero] at h1_ab
      rw [hId0, sub_zero]
      exact h1_ab.trans hK₁_le
    · have hshift := voxelGridInertiaTensorAbout_shift C.ρ S origin L N c_c hMd0
      have hcd_eq : (Dynamics.voxelGridMass C.ρ S origin L N)⁻¹ •
          Dynamics.voxelGridFirstMoment C.ρ S origin L N = c_d := by
        rw [← voxelClumpMass_eq_voxelGridMass, ← voxelClumpFirstMoment_eq_voxelGridFirstMoment,
          ← voxelClumpCOM_def, voxelClumpCOM_eq_voxelGridCOM C hρ]
      dsimp only at hshift
      rw [hcd_eq] at hshift
      have hMd_le : |M_d| ≤ |M_c| + K₀ := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        have hdiv : K₀ / (N : ℝ) ≤ K₀ := div_le_self hK₀ hN1
        have hsub_le : |M_d| - |M_c| ≤ |M_c - M_d| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub M_d M_c
        linarith [hm₀]
      have hcoord_sum : ∑ k : Fin 3, |(c_d - c_c).ofLp k| ≤ 3 * (K₀ / (N : ℝ)) := by
        have hle_k : ∀ k : Fin 3, |(c_d - c_c).ofLp k| ≤ K₀ / (N : ℝ) := fun k ↦ by
          have hk_norm : |(c_d - c_c) k| ≤ ‖c_d - c_c‖ :=
            PiLp.norm_apply_le (c_d - c_c) k
          rw [norm_sub_rev] at hk_norm
          exact hk_norm.trans hcom₀
        calc
          ∑ k : Fin 3, |(c_d - c_c).ofLp k| ≤ ∑ _k : Fin 3, (K₀ / (N : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ hle_k k
          _ = 3 * (K₀ / (N : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hpt_le : |Dynamics.pointInertiaMatrix M_d (c_d - c_c).ofLp a b| ≤
          K_shift / (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
        have hsq_le : (K₀ / (N : ℝ)) ^ 2 ≤ K₀ ^ 2 / (N : ℝ) := by
          rw [div_pow, sq (N : ℝ)]
          exact div_le_div_of_nonneg_left (sq_nonneg K₀) hNpos
            (le_mul_of_one_le_right hNpos.le hN1)
        calc
          |Dynamics.pointInertiaMatrix M_d (c_d - c_c).ofLp a b|
            ≤ 2 * |M_d| * (∑ k : Fin 3, |(c_d - c_c).ofLp k|) ^ 2 :=
              pointInertiaMatrix_entry_abs_le M_d (c_d - c_c).ofLp a b
          _ ≤ 2 * (|M_c| + K₀) * (3 * (K₀ / (N : ℝ))) ^ 2 := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left hMd_le zero_le_two
              · exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcoord_sum 2
              · exact sq_nonneg _
              · positivity
          _ = 18 * (|M_c| + K₀) * (K₀ / (N : ℝ)) ^ 2 := by ring
          _ ≤ 18 * (|M_c| + K₀) * (K₀ ^ 2 / (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hsq_le
              positivity
          _ = K_shift / (N : ℝ) := by simp [K_shift]; ring
      have hdiff_eq : (Dynamics.setInertiaTensorAbout C.ρ S c_c -
          Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_d) a b =
          (Dynamics.setInertiaTensorAbout C.ρ S c_c -
            Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_c) a b +
            Dynamics.pointInertiaMatrix M_d (c_d - c_c).ofLp a b := by
        rw [hshift]
        simp only [Matrix.sub_apply, Matrix.add_apply]
        ring
      calc
        |(Dynamics.setInertiaTensorAbout C.ρ S c_c -
            Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_d) a b|
          ≤ |(Dynamics.setInertiaTensorAbout C.ρ S c_c -
              Dynamics.voxelGridInertiaTensorAbout C.ρ S origin L N c_c) a b| +
            |Dynamics.pointInertiaMatrix M_d (c_d - c_c).ofLp a b| := by
            rw [hdiff_eq]; exact abs_add_le _ _
        _ ≤ K₁ / (N : ℝ) + K_shift / (N : ℝ) := add_le_add (hI₁ a b) hpt_le
        _ = (K₁ + K_shift) / (N : ℝ) := (add_div _ _ _).symm
        _ ≤ max (max K₀ K₁) (K₁ + K_shift) / (N : ℝ) := hKsum_le

/-- The two-pebble benchmark `twoUnitOverlapClump` is contained in the cubic bounding box
`Dynamics.voxelCube (WithLp.toLp 2 ![-2, -2, -2]) 4`. -/
theorem twoUnitOverlapClump_subset_voxelCube :
    clumpRegion twoUnitOverlapClump ⊆
      Dynamics.voxelCube (WithLp.toLp 2 ![-2, -2, -2]) 4 := by
  intro x hx
  rw [mem_clumpRegion_iff] at hx
  rw [Dynamics.mem_voxelCube_iff]
  obtain ⟨i, hi⟩ := hx
  intro k
  have hcoord : |x k - twoUnitOverlapClump.center i k| < twoUnitOverlapClump.radius i := by
    have hle : |x k - twoUnitOverlapClump.center i k| ≤ dist x (twoUnitOverlapClump.center i) := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (x - twoUnitOverlapClump.center i) k
    exact lt_of_le_of_lt hle hi
  rcases abs_lt.mp hcoord with ⟨h1, h2⟩
  fin_cases i <;> fin_cases k <;>
    simp only [Set.mem_Ioc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      twoUnitOverlapClump_center_zero, twoUnitOverlapClump_center_one,
      twoUnitOverlapClump_radius_zero, twoUnitOverlapClump_radius_one, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
      at h1 h2 ⊢ <;>
    constructor <;> linarith

/-- Exact continuous mass $\frac{9}{4}\pi$ of the Section 4.1 overlapping two-pebble benchmark
`twoUnitOverlapClump`. -/
theorem twoUnitOverlapClump_exact_mass :
    Dynamics.setMass twoUnitOverlapClump.ρ (clumpRegion twoUnitOverlapClump) =
      (9 / 4 : ℝ) * Real.pi := by
  have hr : ∀ i : Fin 2, 0 ≤ twoUnitOverlapClump.radius i := fun i ↦ by fin_cases i <;> simp
  have h3 : PairwiseNullTripleOverlap twoUnitOverlapClump := fun i j k hij hik hjk ↦ by
    exfalso; fin_cases i <;> fin_cases j <;> fin_cases k <;> contradiction
  have hm := setMass_clumpRegion_sub_pair_overlaps twoUnitOverlapClump hr h3
  simp only [Fin.sum_univ_two, Finset.sum_filter, lt_self_iff_false, ↓reduceIte, zero_lt_one,
    not_lt_of_gt, add_zero, zero_add, twoUnitOverlapClump_rho, Dynamics.setMass_def, one_mul,
    twoUnitOverlapClump_lens_volume.1, pebbleMass_apply, twoUnitOverlapClump_radius_zero,
    twoUnitOverlapClump_radius_one, Dynamics.ballMass_def] at hm
  rw [Dynamics.setMass_def, twoUnitOverlapClump_rho, one_mul]
  linarith

/-- Unconditional $O(1/N)$ voxel-grid convergence for the Section 4.1 two-pebble benchmark
`twoUnitOverlapClump` inside `Dynamics.voxelCube (WithLp.toLp 2 ![-2, -2, -2]) 4`. -/
theorem twoUnitOverlapClump_voxel_converges (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      |(9 / 4 : ℝ) * Real.pi -
          voxelClumpMass twoUnitOverlapClump (WithLp.toLp 2 ![-2, -2, -2]) 4 N| ≤ K / (N : ℝ) ∧
      ‖Dynamics.setFirstMoment 1 (clumpRegion twoUnitOverlapClump) -
          voxelClumpFirstMoment twoUnitOverlapClump (WithLp.toLp 2 ![-2, -2, -2]) 4 N‖ ≤
        K / (N : ℝ) ∧
      ‖Dynamics.setCOM (clumpRegion twoUnitOverlapClump) -
          voxelClumpCOM twoUnitOverlapClump (WithLp.toLp 2 ![-2, -2, -2]) 4 N‖ ≤ K / (N : ℝ) ∧
      (∀ a b : Fin 3,
        |(Dynamics.setInertiaTensorAbout 1 (clumpRegion twoUnitOverlapClump) p -
            voxelClumpInertiaAbout twoUnitOverlapClump (WithLp.toLp 2 ![-2, -2, -2]) 4 N p)
            a b| ≤ K / (N : ℝ)) ∧
      (∀ a b : Fin 3,
        |(Dynamics.setInertiaTensorAbout 1 (clumpRegion twoUnitOverlapClump)
              (Dynamics.setCOM (clumpRegion twoUnitOverlapClump)) -
            voxelClumpInertia twoUnitOverlapClump (WithLp.toLp 2 ![-2, -2, -2]) 4 N) a b| ≤
          K / (N : ℝ)) := by
  have hr : ∀ i : Fin 2, 0 < twoUnitOverlapClump.radius i := fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨K, hK, hconv⟩ := voxelClump_converges twoUnitOverlapClump one_ne_zero hr
    (WithLp.toLp 2 ![-2, -2, -2]) (by norm_num) twoUnitOverlapClump_subset_voxelCube p
  refine ⟨K, hK, fun N hN ↦ ?_⟩
  obtain ⟨hm, hfm, hcom, hIp, hIc⟩ := hconv N hN
  rw [twoUnitOverlapClump_exact_mass] at hm
  rw [twoUnitOverlapClump_rho] at hfm hIp hIc
  exact ⟨hm, hfm, hcom, hIp, hIc⟩

end VoxelConvergence

end Papers.arxiv_2310_05027
