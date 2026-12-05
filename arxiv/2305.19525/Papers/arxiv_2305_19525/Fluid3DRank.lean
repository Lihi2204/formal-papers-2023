module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.Fluid3D
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 3D Ideal Incompressible Fluid Element: Jacobian Rank and Functional Independence

Formalizes the functional independence rank `14` for the 16 conserved quantities of the 3D
tetrahedral fluid element (Section 3.2, Footnote 4, Appendix C.3.2, and Figure
`fluid_3D_3poly_sv.pdf`, `poincare_application.tex`, lines 416–418, 700–718, 862–866) of Liu,
Sturm, Bharadwaj, Silva, and Tegmark (`arXiv:2305.19525`), using standard Lean axioms.

## Main declarations

- `fluid3DAll16`, `fluid3DBasis14`: the 16 conserved quantities and the 14-element basis
  omitting `L^{cm}_z` and `C_4`.
- `rank_gradMatrix_fluid3D_all16_le_init`, `rank_gradMatrix_fluid3D_init_le`,
  `rank_gradMatrix_fluid3D_all16_le`: global rank bound `(gradMatrix fluid3DAll16 z).rank ≤ 14`.
- `rank_gradMatrix_fluid3D_with_LcmZ_and_C4`, `rank_gradMatrix_fluid3D_all16_eq_basis14`: rank
  equality with `fluid3DBasis14` whenever `fluid3DWcm z ≠ 0`.
- `fluid3DWitness`, `gradMatrix_fluid3D_rank_fourteen`, `gradMatrix_fluid3D_init_rank_fourteen`,
  `gradMatrix_fluid3D_all16_rank_fourteen`: non-degenerate incompressible tetrahedral witness
  (`V = 1`, `Q = 6`, `D = 0`, `w_{cm} = 1/4`) attaining exact rank `14`.
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section ConservedQuantityTuples

/-- All 16 conserved quantities of the 3D tetrahedral fluid-element system:
`[u_{cm}, v_{cm}, w_{cm}, L^{cm}_x, L^{cm}_y, L^{cm}_z, L_x, L_y, L_z, E, V, D, C_1, C_2, C_3,
C_4]`. -/
noncomputable def fluid3DAll16 : Fin 16 → EuclideanSpace ℝ (Fin 24) → ℝ :=
  ![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY, fluid3DLcmZ,
    fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
    fluid3DC1, fluid3DC2, fluid3DC3, fluid3DC4]

theorem fluid3DAll16_def : fluid3DAll16 =
    ![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY, fluid3DLcmZ,
      fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
      fluid3DC1, fluid3DC2, fluid3DC3, fluid3DC4] := by rfl

@[simp]
theorem fluid3DAll16_apply (j : Fin 16) : fluid3DAll16 j =
    (![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY, fluid3DLcmZ,
      fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
      fluid3DC1, fluid3DC2, fluid3DC3, fluid3DC4] :
      Fin 16 → EuclideanSpace ℝ (Fin 24) → ℝ) j := by rfl

/-- Canonical 14-element functionally independent basis obtained from `fluid3DAll16` by omitting
`L^{cm}_z` and `C_4`. -/
noncomputable def fluid3DBasis14 : Fin 14 → EuclideanSpace ℝ (Fin 24) → ℝ :=
  ![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY,
    fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
    fluid3DC1, fluid3DC2, fluid3DC3]

theorem fluid3DBasis14_def : fluid3DBasis14 =
    ![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY,
      fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
      fluid3DC1, fluid3DC2, fluid3DC3] := by rfl

@[simp]
theorem fluid3DBasis14_apply (j : Fin 14) : fluid3DBasis14 j =
    (![fluid3DUcm, fluid3DVcm, fluid3DWcm, fluid3DLcmX, fluid3DLcmY,
      fluid3DLx, fluid3DLy, fluid3DLz, fluid3DE, fluid3DV, fluid3DD,
      fluid3DC1, fluid3DC2, fluid3DC3] :
      Fin 14 → EuclideanSpace ℝ (Fin 24) → ℝ) j := by rfl

private def embed14To16 : Fin 14 → Fin 16 := fun k ↦ ((5 : Fin 15).succAbove k).castSucc

private theorem fluid3DAll16_embed14To16 (k : Fin 14) :
    fluid3DAll16 (embed14To16 k) = fluid3DBasis14 k := by fin_cases k <;> rfl

private theorem fluid3D_init_succAbove_five (k : Fin 14) :
    Fin.init fluid3DAll16 ((5 : Fin 15).succAbove k) = fluid3DBasis14 k := by fin_cases k <;> rfl

end ConservedQuantityTuples

section GlobalRankUpperBound

private theorem piLp_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | @insert a s ha ih => simp [ha, PiLp.add_apply, ih]

private theorem rank_gradMatrix_succAbove_le {d n : ℕ}
    (H : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (k₀ : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (ha : a k₀ ≠ 0)
    (hrel : ∑ j : Fin (n + 1), a j • gradient (H j) z = 0) :
    (gradMatrix H z).rank ≤ (gradMatrix (fun k : Fin n ↦ H (k₀.succAbove k)) z).rank := by
  let M := gradMatrix H z
  let M' := gradMatrix (fun k : Fin n ↦ H (k₀.succAbove k)) z
  let c : Fin n → ℝ := fun k ↦ -(a (k₀.succAbove k) / a k₀)
  have h1 : a k₀ • gradient (H k₀) z =
      -(∑ k : Fin n, a (k₀.succAbove k) • gradient (H (k₀.succAbove k)) z) :=
    eq_neg_of_add_eq_zero_left (by simpa [Fin.sum_univ_succAbove _ k₀] using hrel)
  have hk₀ : gradient (H k₀) z = ∑ k : Fin n, c k • gradient (H (k₀.succAbove k)) z := by
    rw [← inv_smul_smul₀ ha (gradient (H k₀) z), h1, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← neg_smul]; congr 1; simp only [c]; ring
  have hrange : LinearMap.range M.mulVecLin ≤ LinearMap.range M'.mulVecLin := by
    rintro v ⟨w, rfl⟩
    refine ⟨fun k ↦ w (k₀.succAbove k) + w k₀ * c k, ?_⟩
    ext i
    have hk₀_i : gradient (H k₀) z i = ∑ k : Fin n, c k * gradient (H (k₀.succAbove k)) z i := by
      simpa [piLp_sum_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hk₀
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, M', gradMatrix_apply]
    rw [Fin.sum_univ_succAbove (fun j ↦ gradient (H j) z i * w j) k₀, hk₀_i,
      Finset.sum_mul, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact Submodule.finrank_mono hrange

private theorem rank_gradMatrix_le_of_syzygy {d n : ℕ}
    (H : Fin (n + 1) → EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (k₀ : Fin (n + 1)) (a : Fin (n + 1) → ℝ) (ha : a k₀ ≠ 0)
    (hrel : ∑ j : Fin (n + 1), a j • gradient (H j) z = 0) :
    (gradMatrix H z).rank ≤ n :=
  (rank_gradMatrix_succAbove_le H z k₀ a ha hrel).trans
    (by simpa using (gradMatrix (fun k : Fin n ↦ H (k₀.succAbove k)) z).rank_le_width)

private theorem sum_univ_fifteen {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ j : Fin 15, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  have huniv : (Finset.univ : Finset (Fin 15)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private theorem sum_univ_sixteen {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ j : Fin 16, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have huniv : (Finset.univ : Finset (Fin 16)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

/-- Dropping `C_4` from `fluid3DAll16` never decreases the Jacobian rank (unconditionally on all
of `ℝ^24`). -/
theorem rank_gradMatrix_fluid3D_all16_le_init (z : EuclideanSpace ℝ (Fin 24)) :
    (gradMatrix fluid3DAll16 z).rank ≤ (gradMatrix (Fin.init fluid3DAll16) z).rank := by
  let a : Fin 16 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]
  have ha : a 15 ≠ 0 := by norm_num [a]
  have hrel : ∑ j : Fin 16, a j • gradient (fluid3DAll16 j) z = 0 := by
    rw [sum_univ_sixteen]
    simp only [a, fluid3DAll16_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, zero_smul, one_smul, zero_add]
    rw [gradient_fluid3DC4_eq_neg_sum]; abel
  have hsub : (fun k : Fin 15 ↦ fluid3DAll16 ((15 : Fin 16).succAbove k)) =
      Fin.init fluid3DAll16 := by
    funext k; rw [show (15 : Fin 16) = Fin.last 15 from rfl, Fin.succAbove_last]; rfl
  have hle := rank_gradMatrix_succAbove_le fluid3DAll16 z 15 a ha hrel
  rwa [hsub] at hle

private theorem gradient_fluid3D_lcm_pos_syzygy {z : EuclideanSpace ℝ (Fin 24)}
    (hu : fluid3DUcm z = 0) (hv : fluid3DVcm z = 0) (hw : fluid3DWcm z = 0) :
    fluid3DXcm z • gradient fluid3DLcmX z + fluid3DYcm z • gradient fluid3DLcmY z +
      fluid3DZcm z • gradient fluid3DLcmZ z = 0 := by
  apply ext_inner_right ℝ; intro v
  simp only [inner_zero_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    inner_gradient_fluid3DLcmX, inner_gradient_fluid3DLcmY, inner_gradient_fluid3DLcmZ,
    hu, hv, hw]
  ring

private theorem gradient_fluid3DLcmZ_eq_zero {z : EuclideanSpace ℝ (Fin 24)}
    (hu : fluid3DUcm z = 0) (hv : fluid3DVcm z = 0)
    (hx : fluid3DXcm z = 0) (hy : fluid3DYcm z = 0) : gradient fluid3DLcmZ z = 0 := by
  apply ext_inner_right ℝ; intro v
  simp only [inner_zero_left, inner_gradient_fluid3DLcmZ, hu, hv, hx, hy]; ring

private noncomputable def lcmVelCoeffs (z : EuclideanSpace ℝ (Fin 24)) : Fin 15 → ℝ :=
  ![fluid3DLcmX z, fluid3DLcmY z, fluid3DLcmZ z, fluid3DUcm z, fluid3DVcm z, fluid3DWcm z,
    0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem lcmVelCoeffs_syzygy (z : EuclideanSpace ℝ (Fin 24)) :
    ∑ j : Fin 15, lcmVelCoeffs z j • gradient (Fin.init fluid3DAll16 j) z = 0 := by
  rw [sum_univ_fifteen]
  simp only [lcmVelCoeffs, Fin.init, fluid3DAll16_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_smul, add_zero]
  rw [← gradient_fluid3D_lcm_syzygy z]; ac_rfl

/-- Dropping `L^{cm}_z` reduces the 15-element tuple to `fluid3DBasis14` whenever `w_{cm} ≠ 0`. -/
theorem rank_gradMatrix_fluid3D_init_le_basis14 {z : EuclideanSpace ℝ (Fin 24)}
    (hw : fluid3DWcm z ≠ 0) :
    (gradMatrix (Fin.init fluid3DAll16) z).rank ≤ (gradMatrix fluid3DBasis14 z).rank := by
  have hle := rank_gradMatrix_succAbove_le (Fin.init fluid3DAll16) z 5 (lcmVelCoeffs z) hw
    (lcmVelCoeffs_syzygy z)
  have hsub : (fun k : Fin 14 ↦ Fin.init fluid3DAll16 ((5 : Fin 15).succAbove k)) =
      fluid3DBasis14 := funext fluid3D_init_succAbove_five
  rwa [hsub] at hle

/-- Dropping `L^{cm}_z` and `C_4` reduces the 16-element tuple to `fluid3DBasis14` whenever
`w_{cm} ≠ 0`. -/
theorem rank_gradMatrix_fluid3D_with_LcmZ_and_C4 {z : EuclideanSpace ℝ (Fin 24)}
    (hw : fluid3DWcm z ≠ 0) :
    (gradMatrix fluid3DAll16 z).rank ≤ (gradMatrix fluid3DBasis14 z).rank :=
  (rank_gradMatrix_fluid3D_all16_le_init z).trans (rank_gradMatrix_fluid3D_init_le_basis14 hw)

/-- The 15 conserved quantities obtained after dropping `C_4` have Jacobian rank at most `14`
everywhere on `ℝ^24`. -/
theorem rank_gradMatrix_fluid3D_init_le (z : EuclideanSpace ℝ (Fin 24)) :
    (gradMatrix (Fin.init fluid3DAll16) z).rank ≤ 14 := by
  by_cases hw : fluid3DWcm z ≠ 0
  · exact rank_gradMatrix_le_of_syzygy _ z 5 (lcmVelCoeffs z) hw (lcmVelCoeffs_syzygy z)
  · by_cases hv : fluid3DVcm z ≠ 0
    · exact rank_gradMatrix_le_of_syzygy _ z 4 (lcmVelCoeffs z) hv (lcmVelCoeffs_syzygy z)
    · by_cases hu : fluid3DUcm z ≠ 0
      · exact rank_gradMatrix_le_of_syzygy _ z 3 (lcmVelCoeffs z) hu (lcmVelCoeffs_syzygy z)
      · push Not at hu hv hw
        let aPos : Fin 15 → ℝ :=
          ![0, 0, 0, fluid3DXcm z, fluid3DYcm z, fluid3DZcm z, 0, 0, 0, 0, 0, 0, 0, 0, 0]
        have hPos : ∑ j : Fin 15, aPos j • gradient (Fin.init fluid3DAll16 j) z = 0 := by
          rw [sum_univ_fifteen]
          simp only [aPos, Fin.init, fluid3DAll16_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, zero_smul, zero_add, add_zero]
          rw [← gradient_fluid3D_lcm_pos_syzygy hu hv hw]; ac_rfl
        by_cases hz : fluid3DZcm z ≠ 0
        · exact rank_gradMatrix_le_of_syzygy _ z 5 aPos hz hPos
        · by_cases hy : fluid3DYcm z ≠ 0
          · exact rank_gradMatrix_le_of_syzygy _ z 4 aPos hy hPos
          · by_cases hx : fluid3DXcm z ≠ 0
            · exact rank_gradMatrix_le_of_syzygy _ z 3 aPos hx hPos
            · push Not at hx hy hz
              let aZero : Fin 15 → ℝ := Pi.single 5 1
              have hZero : ∑ j : Fin 15, aZero j • gradient (Fin.init fluid3DAll16 j) z = 0 := by
                simp [aZero, show Fin.init fluid3DAll16 5 = fluid3DLcmZ from rfl,
                  gradient_fluid3DLcmZ_eq_zero hu hv hx hy]
              exact rank_gradMatrix_le_of_syzygy _ z 5 aZero (by simp [aZero]) hZero

/-- Global rank upper bound: all 16 conserved quantities of the 3D tetrahedral fluid-element
system have Jacobian rank at most `14` everywhere on `ℝ^24`. -/
theorem rank_gradMatrix_fluid3D_all16_le (z : EuclideanSpace ℝ (Fin 24)) :
    (gradMatrix fluid3DAll16 z).rank ≤ 14 :=
  (rank_gradMatrix_fluid3D_all16_le_init z).trans (rank_gradMatrix_fluid3D_init_le z)

/-- The 14-element basis has Jacobian rank at most that of the full 16-element tuple. -/
theorem rank_gradMatrix_fluid3D_basis14_le_all16 (z : EuclideanSpace ℝ (Fin 24)) :
    (gradMatrix fluid3DBasis14 z).rank ≤ (gradMatrix fluid3DAll16 z).rank := by
  have hsub : gradMatrix fluid3DBasis14 z = (gradMatrix fluid3DAll16 z).submatrix id embed14To16 :=
    Matrix.ext fun i k ↦ by
      simp only [Matrix.submatrix_apply, id_eq, gradMatrix_apply, fluid3DAll16_embed14To16]
  rw [hsub]; exact (gradMatrix fluid3DAll16 z).rank_submatrix_le id embed14To16

/-- Whenever `w_{cm} ≠ 0`, the full 16-quantity Jacobian rank equals that of `fluid3DBasis14`. -/
theorem rank_gradMatrix_fluid3D_all16_eq_basis14 {z : EuclideanSpace ℝ (Fin 24)}
    (hw : fluid3DWcm z ≠ 0) :
    (gradMatrix fluid3DAll16 z).rank = (gradMatrix fluid3DBasis14 z).rank :=
  Nat.le_antisymm (rank_gradMatrix_fluid3D_with_LcmZ_and_C4 hw)
    (rank_gradMatrix_fluid3D_basis14_le_all16 z)

end GlobalRankUpperBound

section IndependenceWitness

/-- Explicit non-degenerate incompressible 3D tetrahedral configuration (`V = 1`, `Q = 6`, `D = 0`,
`w_{cm} = 1 / 4`) with vertices `(0,0,0), (1,0,0), (0,1,0), (0,0,1)` and velocities
`(0,0,0), (1,0,1), (0,1,2), (1,3,-2)`. -/
noncomputable def fluid3DWitness : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2]

theorem fluid3DWitness_def : fluid3DWitness =
    WithLp.toLp 2 ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2] := by
  rfl

@[simp]
theorem fluid3DWitness_apply (k : Fin 24) : fluid3DWitness k =
    (![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 3, -2] :
      Fin 24 → ℝ) k := by rfl

private theorem pos3D_witness (i : Fin 4) : pos3D i fluid3DWitness =
    (![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) i := by
  fin_cases i <;> simp [pos3D_apply]

private theorem vel3D_witness (i : Fin 4) : vel3D i fluid3DWitness =
    (![![0, 0, 0], ![1, 0, 1], ![0, 1, 2], ![1, 3, -2]] : Fin 4 → Fin 3 → ℝ) i := by
  fin_cases i <;> simp [vel3D_apply]

private theorem faceAreaVec_witness (i : Fin 4) : faceAreaVec i fluid3DWitness =
    (![![-1, -1, -1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) i := by
  fin_cases i <;> simp [faceAreaVec_apply]

private theorem cm_witness :
    fluid3DXcm fluid3DWitness = 1 / 4 ∧ fluid3DYcm fluid3DWitness = 1 / 4 ∧
      fluid3DZcm fluid3DWitness = 1 / 4 ∧ fluid3DUcm fluid3DWitness = 1 / 2 ∧
      fluid3DVcm fluid3DWitness = 1 ∧ fluid3DWcm fluid3DWitness = 1 / 4 := by
  simp [fluid3DXcm_apply, fluid3DYcm_apply, fluid3DZcm_apply, fluid3DUcm_apply,
    fluid3DVcm_apply, fluid3DWcm_apply]
  norm_num

private theorem barX_witness (i : Fin 4) :
    fluid3DBarX i fluid3DWitness = (![-1 / 4, 3 / 4, -1 / 4, -1 / 4] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarX_apply] <;> norm_num
private theorem barY_witness (i : Fin 4) :
    fluid3DBarY i fluid3DWitness = (![-1 / 4, -1 / 4, 3 / 4, -1 / 4] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarY_apply] <;> norm_num
private theorem barZ_witness (i : Fin 4) :
    fluid3DBarZ i fluid3DWitness = (![-1 / 4, -1 / 4, -1 / 4, 3 / 4] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarZ_apply] <;> norm_num
private theorem barU_witness (i : Fin 4) :
    fluid3DBarU i fluid3DWitness = (![-1 / 2, 1 / 2, -1 / 2, 1 / 2] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarU_apply] <;> norm_num
private theorem barV_witness (i : Fin 4) :
    fluid3DBarV i fluid3DWitness = (![-1, -1, 0, 2] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarV_apply] <;> norm_num
private theorem barW_witness (i : Fin 4) :
    fluid3DBarW i fluid3DWitness = (![-1 / 4, 3 / 4, 7 / 4, -9 / 4] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [fluid3DBarW_apply] <;> norm_num

theorem fluid3DV_witness : fluid3DV fluid3DWitness = 1 := by
  rw [fluid3DV_eq_det]; simp [dotProduct, Fin.sum_univ_three, cross_apply]

theorem fluid3DQ_witness : fluid3DQ fluid3DWitness = 6 := by
  rw [fluid3DQ_eq_J, fluid3DJ_apply, Fin.sum_univ_four]; simp; norm_num

theorem fluid3DQ_witness_ne_zero : fluid3DQ fluid3DWitness ≠ 0 := by
  rw [fluid3DQ_witness]; norm_num

theorem fluid3DD_witness : fluid3DD fluid3DWitness = 0 := by
  rw [fluid3DD_eq_sum_dot, Fin.sum_univ_four]; simp [dotProduct, Fin.sum_univ_three]; norm_num

theorem fluid3DWcm_witness : fluid3DWcm fluid3DWitness = 1 / 4 := cm_witness.2.2.2.2.2

theorem fluid3DWcm_witness_ne_zero : fluid3DWcm fluid3DWitness ≠ 0 := by
  rw [fluid3DWcm_witness]; norm_num

/-- All 16 functions in `fluid3DAll16` are genuinely conserved at `fluid3DWitness`. -/
theorem fluid3D_isConservedAt_all16_witness (j : Fin 16) :
    IsConservedAt fluid3DField (fluid3DAll16 j) fluid3DWitness := by
  fin_cases j <;> simp only [fluid3DAll16_apply]
  · exact isConservedAt_fluid3DUcm _
  · exact isConservedAt_fluid3DVcm _
  · exact isConservedAt_fluid3DWcm _
  · exact isConservedAt_fluid3DLcmX _
  · exact isConservedAt_fluid3DLcmY _
  · exact isConservedAt_fluid3DLcmZ _
  · exact isConservedAt_fluid3DLx _
  · exact isConservedAt_fluid3DLy _
  · exact isConservedAt_fluid3DLz _
  · exact isConservedAt_fluid3DE fluid3DD_witness
  · exact isConservedAt_fluid3DV fluid3DD_witness
  · exact isConservedAt_fluid3DD fluid3DQ_witness_ne_zero
  · exact isConservedAt_fluid3DC1 _
  · exact isConservedAt_fluid3DC2 _
  · exact isConservedAt_fluid3DC3 _
  · exact isConservedAt_fluid3DC4 _

/-- Both algebraic syzygies hold consistently at `fluid3DWitness`. -/
theorem fluid3D_syzygies_witness :
    fluid3DC1 fluid3DWitness + fluid3DC2 fluid3DWitness + fluid3DC3 fluid3DWitness +
        fluid3DC4 fluid3DWitness = 0 ∧
      fluid3DUcm fluid3DWitness * fluid3DLcmX fluid3DWitness +
        fluid3DVcm fluid3DWitness * fluid3DLcmY fluid3DWitness +
        fluid3DWcm fluid3DWitness * fluid3DLcmZ fluid3DWitness = 0 :=
  ⟨fluid3D_circulation_sum_zero fluid3DWitness, fluid3D_vel_dot_Lcm_zero fluid3DWitness⟩

private noncomputable def eUnit (k : Fin 24) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 (Pi.single k 1)
private theorem inner_eUnit_left (u : EuclideanSpace ℝ (Fin 24)) (k : Fin 24) :
    u k = inner ℝ u (eUnit k) := by
  simp [eUnit, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
private theorem gradient_apply_eq_inner (H : EuclideanSpace ℝ (Fin 24) → ℝ)
    (z : EuclideanSpace ℝ (Fin 24)) (k : Fin 24) :
    gradient H z k = inner ℝ (gradient H z) (eUnit k) := inner_eUnit_left (gradient H z) k

private noncomputable def shiftPos (cx cy cz : ℝ) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2
    ![cx, cy, cz, 0, 0, 0, cx, cy, cz, 0, 0, 0, cx, cy, cz, 0, 0, 0, cx, cy, cz, 0, 0, 0]
private noncomputable def shiftVel (cu cv cw : ℝ) : EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2
    ![0, 0, 0, cu, cv, cw, 0, 0, 0, cu, cv, cw, 0, 0, 0, cu, cv, cw, 0, 0, 0, cu, cv, cw]

private theorem shiftPos_apply (cx cy cz : ℝ) (k : Fin 24) :
    shiftPos cx cy cz k = (![cx, cy, cz, 0, 0, 0, cx, cy, cz, 0, 0, 0,
      cx, cy, cz, 0, 0, 0, cx, cy, cz, 0, 0, 0] : Fin 24 → ℝ) k := by rfl
private theorem shiftVel_apply (cu cv cw : ℝ) (k : Fin 24) :
    shiftVel cu cv cw k = (![0, 0, 0, cu, cv, cw, 0, 0, 0, cu, cv, cw,
      0, 0, 0, cu, cv, cw, 0, 0, 0, cu, cv, cw] : Fin 24 → ℝ) k := by rfl

private theorem shiftPos_evals (cx cy cz : ℝ) :
    (∀ i, p3x i (shiftPos cx cy cz) = cx) ∧ (∀ i, p3y i (shiftPos cx cy cz) = cy) ∧
      (∀ i, p3z i (shiftPos cx cy cz) = cz) ∧ (∀ i, p3u i (shiftPos cx cy cz) = 0) ∧
      (∀ i, p3v i (shiftPos cx cy cz) = 0) ∧ (∀ i, p3w i (shiftPos cx cy cz) = 0) ∧
      fluid3DXcm (shiftPos cx cy cz) = cx ∧ fluid3DYcm (shiftPos cx cy cz) = cy ∧
      fluid3DZcm (shiftPos cx cy cz) = cz ∧ fluid3DUcm (shiftPos cx cy cz) = 0 ∧
      fluid3DVcm (shiftPos cx cy cz) = 0 ∧ fluid3DWcm (shiftPos cx cy cz) = 0 := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try fin_cases i) <;>
    simp [fluid3DXcm_apply, fluid3DYcm_apply, fluid3DZcm_apply, fluid3DUcm_apply,
      fluid3DVcm_apply, fluid3DWcm_apply, shiftPos_apply] <;>
    ring

private theorem shiftVel_evals (cu cv cw : ℝ) :
    (∀ i, p3x i (shiftVel cu cv cw) = 0) ∧ (∀ i, p3y i (shiftVel cu cv cw) = 0) ∧
      (∀ i, p3z i (shiftVel cu cv cw) = 0) ∧ (∀ i, p3u i (shiftVel cu cv cw) = cu) ∧
      (∀ i, p3v i (shiftVel cu cv cw) = cv) ∧ (∀ i, p3w i (shiftVel cu cv cw) = cw) ∧
      fluid3DXcm (shiftVel cu cv cw) = 0 ∧ fluid3DYcm (shiftVel cu cv cw) = 0 ∧
      fluid3DZcm (shiftVel cu cv cw) = 0 ∧ fluid3DUcm (shiftVel cu cv cw) = cu ∧
      fluid3DVcm (shiftVel cu cv cw) = cv ∧ fluid3DWcm (shiftVel cu cv cw) = cw := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try fin_cases i) <;>
    simp [fluid3DXcm_apply, fluid3DYcm_apply, fluid3DZcm_apply, fluid3DUcm_apply,
      fluid3DVcm_apply, fluid3DWcm_apply, shiftVel_apply] <;>
    ring

private theorem sum_univ_fourteen {M : Type*} [AddCommMonoid M] (f : Fin 14 → M) :
    ∑ j : Fin 14, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  have huniv : (Finset.univ : Finset (Fin 14)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private theorem eUnit_p3 (k : Fin 24) (i : Fin 4) :
    p3x i (eUnit k) = (if (⟨6 * i.1, by omega⟩ : Fin 24) = k then 1 else 0) ∧
      p3y i (eUnit k) = (if (⟨6 * i.1 + 1, by omega⟩ : Fin 24) = k then 1 else 0) ∧
      p3z i (eUnit k) = (if (⟨6 * i.1 + 2, by omega⟩ : Fin 24) = k then 1 else 0) ∧
      p3u i (eUnit k) = (if (⟨6 * i.1 + 3, by omega⟩ : Fin 24) = k then 1 else 0) ∧
      p3v i (eUnit k) = (if (⟨6 * i.1 + 4, by omega⟩ : Fin 24) = k then 1 else 0) ∧
      p3w i (eUnit k) = (if (⟨6 * i.1 + 5, by omega⟩ : Fin 24) = k then 1 else 0) := by
  simp [p3x_apply, p3y_apply, p3z_apply, p3u_apply, p3v_apply, p3w_apply, eUnit, eq_comm]

/-- The 14-element basis `[u_{cm}, v_{cm}, w_{cm}, L^{cm}_x, L^{cm}_y, L_x, L_y, L_z, E, V, D,
C_1, C_2, C_3]` attains full Jacobian rank `14` at `fluid3DWitness`. -/
theorem gradMatrix_fluid3D_rank_fourteen :
    (gradMatrix fluid3DBasis14 fluid3DWitness).rank = 14 := by
  let M := gradMatrix fluid3DBasis14 fluid3DWitness
  change M.rank = 14
  have hli : LinearIndependent ℝ M.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hgrad : ∑ j : Fin 14, c j • gradient (fluid3DBasis14 j) fluid3DWitness = 0 := by
      ext k; rw [inner_eUnit_left, sum_inner]
      simp_rw [inner_smul_left, RCLike.conj_to_real, ← gradient_apply_eq_inner]
      simpa [M, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        gradMatrix_apply] using congr_fun hc k
    have htest (v : EuclideanSpace ℝ (Fin 24)) :
        ∑ j : Fin 14, c j * inner ℝ (gradient (fluid3DBasis14 j) fluid3DWitness) v = 0 := by
      simpa [sum_inner, inner_smul_left, RCLike.conj_to_real] using
        congrArg (fun u ↦ inner ℝ u v) hgrad
    have hsX := htest (shiftPos 1 0 0); have hsY := htest (shiftPos 0 1 0)
    have hsU := htest (shiftVel 1 0 0); have hsV := htest (shiftVel 0 1 0)
    have hsW := htest (shiftVel 0 0 1)
    rw [sum_univ_fourteen] at hsX hsY hsU hsV hsW
    simp only [fluid3DBasis14_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, inner_gradient_fluid3DUcm, inner_gradient_fluid3DVcm, inner_gradient_fluid3DWcm,
      inner_gradient_fluid3DLcmX, inner_gradient_fluid3DLcmY, inner_gradient_fluid3DLx,
      inner_gradient_fluid3DLy, inner_gradient_fluid3DLz, inner_gradient_fluid3DE,
      inner_gradient_fluid3DV, inner_gradient_fluid3DD, inner_gradient_fluid3DC1,
      inner_gradient_fluid3DC2, inner_gradient_fluid3DC3] at hsX hsY hsU hsV hsW
    simp only [Fin.sum_univ_four, fluid3DBarX_apply, fluid3DBarY_apply, fluid3DBarZ_apply,
      fluid3DBarU_apply, fluid3DBarV_apply, fluid3DBarW_apply, pos3D_apply, vel3D_apply,
      shiftPos_evals, shiftVel_evals, faceAreaVec_witness, cm_witness, dotProduct,
      Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hsX hsY hsU hsV hsW
    norm_num at hsX hsY hsU hsV hsW
    have hc4 : c 4 = 0 := hsX; have hc3 : c 3 = 0 := hsY
    have hc0 : c 0 = 0 := (by linarith); have hc1 : c 1 = 0 := (by linarith)
    have hc2 : c 2 = 0 := by linarith
    have hrow (k : Fin 24) :
        c 5 * inner ℝ (gradient fluid3DLx fluid3DWitness) (eUnit k) +
          c 6 * inner ℝ (gradient fluid3DLy fluid3DWitness) (eUnit k) +
          c 7 * inner ℝ (gradient fluid3DLz fluid3DWitness) (eUnit k) +
          c 8 * inner ℝ (gradient fluid3DE fluid3DWitness) (eUnit k) +
          c 9 * inner ℝ (gradient fluid3DV fluid3DWitness) (eUnit k) +
          c 10 * inner ℝ (gradient fluid3DD fluid3DWitness) (eUnit k) +
          c 11 * inner ℝ (gradient fluid3DC1 fluid3DWitness) (eUnit k) +
          c 12 * inner ℝ (gradient fluid3DC2 fluid3DWitness) (eUnit k) +
          c 13 * inner ℝ (gradient fluid3DC3 fluid3DWitness) (eUnit k) = 0 := by
      have hk := htest (eUnit k); rw [sum_univ_fourteen] at hk
      simpa [fluid3DBasis14_apply, hc0, hc1, hc2, hc3, hc4] using hk
    have e0 := hrow 0; have e3 := hrow 3; have e9 := hrow 9
    have e10 := hrow 10; have e12 := hrow 12; have e14 := hrow 14
    have e15 := hrow 15; have e16 := hrow 16; have e23 := hrow 23
    simp only [inner_gradient_fluid3DLx, inner_gradient_fluid3DLy, inner_gradient_fluid3DLz,
      inner_gradient_fluid3DE, inner_gradient_fluid3DV, inner_gradient_fluid3DD,
      inner_gradient_fluid3DC1, inner_gradient_fluid3DC2, inner_gradient_fluid3DC3,
      Fin.sum_univ_four, barX_witness, barY_witness, barZ_witness, barU_witness, barV_witness,
      barW_witness, pos3D_witness, vel3D_witness,
      faceAreaVec_witness] at e0 e3 e9 e10 e12 e14 e15 e16 e23
    simp only [fluid3DBarX_apply, fluid3DBarY_apply, fluid3DBarZ_apply, fluid3DBarU_apply,
      fluid3DBarV_apply, fluid3DBarW_apply, fluid3DXcm_apply, fluid3DYcm_apply, fluid3DZcm_apply,
      fluid3DUcm_apply, fluid3DVcm_apply, fluid3DWcm_apply, pos3D_apply, vel3D_apply, eUnit_p3,
      dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.ext_iff] at e0 e3 e9 e10 e12 e14 e15 e16 e23
    norm_num at e0 e3 e9 e10 e12 e14 e15 e16 e23
    have hc6 : c 6 = 0 := (by linarith); have hc7 : c 7 = 0 := (by linarith)
    have hc5 : c 5 = 0 := (by linarith); have hc8 : c 8 = 0 := (by linarith)
    have hc10 : c 10 = 0 := (by linarith); have hc11 : c 11 = 0 := (by linarith)
    have hc12 : c 12 = 0 := (by linarith); have hc13 : c 13 = 0 := (by linarith)
    have hc9 : c 9 = 0 := by linarith
    intro j
    fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12,
      hc13]
  have hrankT : Mᵀ.rank = 14 := by simpa using LinearIndependent.rank_matrix (R := ℝ) (M := Mᵀ) hli
  rw [← Matrix.rank_transpose]; exact hrankT

/-- The 15-element tuple obtained by dropping `C_4` (while keeping `L^{cm}_z`) attains exact
Jacobian rank `14` at `fluid3DWitness`. -/
theorem gradMatrix_fluid3D_init_rank_fourteen :
    (gradMatrix (Fin.init fluid3DAll16) fluid3DWitness).rank = 14 := by
  have hsub : gradMatrix fluid3DBasis14 fluid3DWitness =
      (gradMatrix (Fin.init fluid3DAll16) fluid3DWitness).submatrix id (5 : Fin 15).succAbove :=
    Matrix.ext fun i k ↦ by
      simp only [Matrix.submatrix_apply, id_eq, gradMatrix_apply, fluid3D_init_succAbove_five]
  refine Nat.le_antisymm (rank_gradMatrix_fluid3D_init_le fluid3DWitness) ?_
  calc
    14 = (gradMatrix fluid3DBasis14 fluid3DWitness).rank := gradMatrix_fluid3D_rank_fourteen.symm
    _ ≤ (gradMatrix (Fin.init fluid3DAll16) fluid3DWitness).rank := by
        rw [hsub]; exact (gradMatrix (Fin.init fluid3DAll16) fluid3DWitness).rank_submatrix_le _ _

/-- The full 16-element conserved-quantity tuple attains exact Jacobian rank `14` at
`fluid3DWitness`, confirming both algebraic syzygies leave 14 independent invariants. -/
theorem gradMatrix_fluid3D_all16_rank_fourteen :
    (gradMatrix fluid3DAll16 fluid3DWitness).rank = 14 := by
  rw [rank_gradMatrix_fluid3D_all16_eq_basis14 fluid3DWcm_witness_ne_zero,
    gradMatrix_fluid3D_rank_fourteen]

end IndependenceWitness

end Papers.arxiv_2305_19525
