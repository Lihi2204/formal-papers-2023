/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.ROMCoupling

/-!
# Intended-Domain Coupled SCB + FV ROM Solution Witness

Non-degenerate positive two-group (`G = 2`, `M = 4`, `X = 1`, `X_f = 4`, `C = 4`, `0 < k ≤ 2`)
coupled simple corner balance (SCB) and 2D finite-volume (FV) radiative transfer solution witness
instantiating `SatisfiesFOMTimeStep`, `SatisfiesROMTimeStep`, `computeOfflineRom`, and exact
FOM–ROM consistency from Coale and Anistratov (`arXiv:2308.15375v1`, Sections 7–8).

## Main declarations

- `Papers.arxiv_2308_15375.exists_nontrivial_coupled_scb_fv_rom_witness`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 7 (`\label{sec:loqd_disc}`, lines 1091–1160) and Section 8 (`\label{sec:rom}`,
    lines 1167–1383): non-vacuity instantiation of `\label{podpg-nbte}`–`\label{eb-grey}`, and
    `\label{alg:offline_alg}`.

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

/-! ### 1. Non-Degenerate Coupled SCB + FV ROM Witness (`G = 2, M = 4, X = 1, X_f = 4, C = 4`) -/

section NontrivialCoupledWitness

/-- **Non-degenerate coupled SCB + FV ROM witness**
(`G = 2, M = 4, X = 1, X_f = 4, C = 4, 0 < k ≤ 2`):
there exist distinct positive frequency-group opacities `κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0)`, distinct
Planckians `B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0)` obeying `4π ∑_g B_g(T₀) = c a_R T₀^4`, positive
quadrature weights summing to `4π`, unit 3D directions `Ω m` and `+`/`-` boundary normals
`nΓPlus i α`, `nΓMinus i α`, `W`-orthonormal positive-rank (`0 < off.rank ≤ 2`) offline POD data
from `computeOfflineRom` whose cell zeroth-moment snapshots match `1 * (U_fv g i).energyCell`,
and positive FV moments solving `SatisfiesFOMTimeStep`, `SatisfiesROMTimeStep` (with nonzero
`Λ ≠ 0`, `Ibar = off.basis *ᵥ Λ`, matching precomputed boundary modes, and uniqueness in `Λ`),
and `IsROMOuterStep` simultaneously with positive discrete total radiation energy density. -/
theorem exists_nontrivial_coupled_scb_fv_rom_witness :
    ∃ (w : Fin 4 → ℝ) (Ω : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (nΓPlus nΓMinus : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 3))
      (κ_fn B_fn : Fin 2 → ℝ → ℝ) (I_inPlus I_inMinus : Fin 2 → Fin 4 → Fin 1 → Fin 4 → ℝ)
      (Ibar : (Fin 2 × Fin 4 × Fin 1 × Fin 4) → ℝ) (T₀ : Fin 1 → ℝ) (ε : ℝ → ℝ)
      (dt_snap : Fin 2 → ℝ) (A : Matrix (Fin (2 * 4 * 1 * 4)) (Fin 2) ℝ)
      (φ_hist : Fin 2 → Fin (2 * (1 + 4)) → ℝ) (U_fv : Fin 2 → Fin 1 → FVCellUnknowns),
      let mesh := rectCornerCellMesh 1 1 1 1
      let W := scbWeightMatrix 2 w mesh.area
      let off := computeOfflineRom (G := 2) w mesh.area Ω nΓPlus nΓMinus dt_snap A φ_hist 0
      (∀ m, 0 < w m) ∧ (∑ m, w m = 4 * Real.pi) ∧ (∀ m, ‖Ω m‖ = 1) ∧
      (∀ i α, ‖nΓPlus i α‖ = 1) ∧ (∀ i α, ‖nΓMinus i α‖ = 1) ∧
      κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0) ∧ B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0) ∧
      (∀ g i, 0 < κ_fn g (T₀ i)) ∧ (∀ p, 0 < Ibar p) ∧
      (∀ g i α, discreteQuadSumOp w Ibar g i α = 1) ∧
      0 < off.rank ∧ off.rank ≤ 2 ∧ Matrix.IsQOrthonormal W off.basis ∧
      (∀ g i n, off.phiSnapshots (finProdFinEquiv (g, Fin.castAdd 4 i)) n =
        1 * (U_fv g i).energyCell) ∧
      SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
        Ibar Ibar T₀ T₀ ε U_fv U_fv ∧
      (∃ Λ : Fin off.rank → ℝ,
        Λ ≠ 0 ∧ Ibar = off.basis *ᵥ Λ ∧
        fvBoundaryGridOfModes Λ off.bndModesPlus off.bndModesMinus =
          fvBoundaryGridOfPod w Ω off.basis Λ ∧
        SatisfiesROMTimeStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
          W off.basis Ibar T₀ T₀ ε U_fv U_fv Λ ∧
        (∀ Λ' : Fin off.rank → ℝ,
          SatisfiesROMTimeStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
            W off.basis Ibar T₀ T₀ ε U_fv U_fv Λ' → Λ' = Λ) ∧
        IsROMOuterStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
          W off.basis Ibar T₀ U_fv ε 1 ⟨Λ, U_fv, T₀⟩ ⟨Λ, U_fv, T₀⟩) ∧
      0 < (sumFVCellUnknowns (fun g ↦ U_fv g 0)).energyCell := by
  let c₀ : ℝ := (4 * Real.pi)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hc₀ : 0 < c₀ := inv_pos.mpr h4pi
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let w : Fin 4 → ℝ := fun _ ↦ Real.pi
  let Ω : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e0, -e0, e1, -e1]
  let nΓPlus : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 3) := rectNormalPlus3D
  let nΓMinus : Fin 1 → Fin 4 → EuclideanSpace ℝ (Fin 3) := rectNormalMinus3D
  let κ_fn : Fin 2 → ℝ → ℝ := fun g _ ↦ (g : ℝ) + 1
  let B_fn : Fin 2 → ℝ → ℝ := fun g θ ↦ (((g : ℝ) + 1) / 3) * θ ^ 4
  let T₀ : Fin 1 → ℝ := fun _ ↦ (3 : ℝ) ^ (1 / 4 : ℝ)
  have hT4 : ∀ i : Fin 1, T₀ i ^ 4 = 3 := fun _ ↦ by
    dsimp [T₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  let κ : Fin 2 → Fin 1 → ℝ := fun g i ↦ κ_fn g (T₀ i)
  let B : Fin 2 → Fin 1 → ℝ := fun g i ↦ B_fn g (T₀ i)
  have hB_eval : ∀ g i, B g i = (g : ℝ) + 1 := fun g i ↦ by
    dsimp [B, B_fn]; rw [hT4 i]; ring
  let φ : Fin 2 → Fin 1 → ℝ := fun g _ ↦ 4 * Real.pi * ((g : ℝ) + 1)
  let I_inPlus : Fin 2 → Fin 4 → Fin 1 → Fin 4 → ℝ := fun g _ _ _ ↦ (g : ℝ) + 1
  let I_inMinus : Fin 2 → Fin 4 → Fin 1 → Fin 4 → ℝ := fun g _ _ _ ↦ (g : ℝ) + 1
  let Ibar : (Fin 2 × Fin 4 × Fin 1 × Fin 4) → ℝ := fun _ ↦ c₀
  let ε : ℝ → ℝ := fun θ ↦ θ
  let dt_snap : Fin 2 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin (2 * 4 * 1 * 4)) (Fin 2) ℝ := fun _ _ ↦ c₀
  let φ_hist : Fin 2 → Fin (2 * (1 + 4)) → ℝ :=
    fun _ r ↦ 4 * Real.pi * (((finProdFinEquiv.symm r).1 : ℝ) + 1)
  let edIso : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun μ ν : Fin 3 ↦ if μ = ν ∧ μ.1 < 2 then (1 / 2 : ℝ) else 0
  let U_fv : Fin 2 → Fin 1 → FVCellUnknowns := fun g _ ↦
    { energyCell := 4 * Real.pi * ((g : ℝ) + 1), energyL := 4 * Real.pi * ((g : ℝ) + 1),
      energyR := 4 * Real.pi * ((g : ℝ) + 1), energyB := 4 * Real.pi * ((g : ℝ) + 1),
      energyT := 4 * Real.pi * ((g : ℝ) + 1), fluxXL := 0, fluxXR := 0, fluxYB := 0, fluxYT := 0 }
  let mesh := rectCornerCellMesh 1 1 1 1
  have hw_mesh : mesh.IsWellFormed := isWellFormed_rectCornerCellMesh 1 1 zero_lt_one zero_lt_one
  have hw_pos : ∀ m : Fin 4, 0 < w m := fun _ ↦ hpi
  have hw_sum : ∑ m : Fin 4, w m = 4 * Real.pi := by simp [w]
  have hΩ_norm : ∀ m : Fin 4, ‖Ω m‖ = 1 := fun m ↦ by fin_cases m <;> simp [Ω, e0, e1]
  have hnΓPlus_norm : ∀ i : Fin 1, ∀ α : Fin 4, ‖nΓPlus i α‖ = 1 := fun _ α ↦ by
    fin_cases α
    · change ‖fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖-fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖-fvUnitY‖ = 1; rw [fvUnitY_def]; simp
  have hnΓMinus_norm : ∀ i : Fin 1, ∀ α : Fin 4, ‖nΓMinus i α‖ = 1 := fun _ α ↦ by
    fin_cases α
    · change ‖-fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖-fvUnitX‖ = 1; rw [fvUnitX_def]; simp
  have hκ_ne : κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0) := by simp [κ_fn]
  have hB_ne : B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0) := by
    dsimp [B_fn]; rw [hT4 0]; norm_num
  have hκ_pos : ∀ g i, 0 < κ g i := fun g _ ↦ by fin_cases g <;> simp [κ, κ_fn]
  have hκ_nn : ∀ g i, 0 ≤ κ g i := fun g i ↦ (hκ_pos g i).le
  have hIbar_pos : ∀ p, 0 < Ibar p := fun _ ↦ hc₀
  have hIbar_norm : ∀ g i α, discreteQuadSumOp w Ibar g i α = 1 := fun g i α ↦ by
    rw [discreteQuadSumOp_apply, Fin.sum_univ_four]
    simp [Ibar, w, c₀]; field_simp [hpi.ne']; ring
  let off := computeOfflineRom (G := 2) w mesh.area Ω nΓPlus nΓMinus dt_snap A φ_hist 0
  have hrank_le : off.rank ≤ 2 :=
    (minimalPodRank_le_rank _ _).trans (min_le_right _ _)
  obtain ⟨hthin, hU_orth, _, hΦ_eq, _, _, _⟩ :=
    computeOfflineRom_spec (G := 2) hw_pos hw_mesh.area_pos Ω nΓPlus nΓMinus dt_snap A φ_hist 0
  have hsvd := ((Matrix.CompactSVD.isOrderedThinSVD_iff off.svd
    (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp hthin).1
  have hAhat_eq := ((Matrix.CompactSVD.isCompactSVD_def off.svd
    (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp hsvd).2.2.2
  have hk_pos : 0 < off.rank := by
    by_contra h0; have hrz : off.rank = 0 := Nat.eq_zero_of_not_pos h0
    have herr := podRelFrobErrorSq_minimalPodRank_le off.svd.s 0
    change podRelFrobErrorSq off.svd.s off.rank ≤ 0 ^ 2 at herr
    rw [hrz, zero_pow two_ne_zero] at herr
    have hnz : ∃ l, off.svd.s l ≠ 0 := by
      by_contra h_all; push Not at h_all
      have hAz : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A = 0 := by
        rw [hAhat_eq, Matrix.CompactSVD.eval_def]
        have hdz : Matrix.diagonal off.svd.s = 0 := by
          ext a b; by_cases hab : a = b <;> simp [hab, h_all]
        rw [hdz, Matrix.mul_zero, Matrix.zero_mul]
      have hpos0 :
          0 < weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A 0 0 := by
        rw [weightedSnapshotMatrix_apply, scbWeightDiagFlat_apply, scbWeightDiag_apply]
        let p₀ := (phaseFinEquiv 2 4 1 4).symm 0
        exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (hw_pos p₀.2.1)
          (hw_mesh.area_pos p₀.2.2.1 p₀.2.2.2))) hc₀) (Real.sqrt_pos.mpr zero_lt_one)
      rw [hAz, Matrix.zero_apply] at hpos0; exact lt_irrefl 0 hpos0
    rw [podRelFrobErrorSq_zero hnz] at herr; linarith
  have hΦ_eq_fv :
      ∀ g i n, off.phiSnapshots (finProdFinEquiv (g, Fin.castAdd 4 i)) n =
        1 * (U_fv g i).energyCell := by
    intro g i n
    rw [hΦ_eq, phiSnapshotMatrix_apply]
    dsimp [φ_hist, U_fv]
    rw [finProdFinEquiv.symm_apply_apply]
    ring
  have hI_mem : ∃ Λ : Fin off.rank → ℝ, Ibar = off.basis *ᵥ Λ := by
    have hsing_ge1 : ∀ l : Fin (min (2 * 4 * 1 * 4) 2), 1 ≤ l.1 → off.svd.s l = 0 := by
      intro l hl
      have hrk : (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A).rank ≤ 1 := by
        let u : Matrix (Fin (2 * 4 * 1 * 4)) (Fin 1) ℝ :=
          fun p _ ↦ Real.sqrt (scbWeightDiagFlat 2 w mesh.area p) * c₀
        let v : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 1
        have heq : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A = u * v := by
          ext p n; rw [weightedSnapshotMatrix_apply, Matrix.mul_apply, Fin.sum_univ_one]
          simp [u, v, A, dt_snap]
        rw [heq]; exact (Matrix.rank_mul_le_right u v).trans
          ((Matrix.rank_le_card_height v).trans_eq (Fintype.card_fin 1))
      have hnot_pos : ¬ 0 < off.svd.s l := fun hpos ↦ by
        have hlt := (hthin.singularValues_pos_iff_lt_rank l).mp hpos
        omega
      exact le_antisymm (not_lt.mp hnot_pos) ((hsvd.2.2.1) l)
    let Λ : Fin off.rank → ℝ :=
      fun l ↦ (Matrix.diagonal off.svd.s * off.svd.Vᵀ) (Fin.castLE off.rank_le l) 0
    refine ⟨Λ, ?_⟩
    ext idx
    let p := phaseFinEquiv 2 4 1 4 idx
    have hdx_pos : 0 < w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2 :=
      mul_pos (hw_pos idx.2.1) (hw_mesh.area_pos idx.2.2.1 idx.2.2.2)
    have hDU : ∑ l : Fin off.rank, off.svd.U p (Fin.castLE off.rank_le l) * Λ l =
        weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 := by
      have hcol : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 =
          ∑ q, off.svd.U p q * (Matrix.diagonal off.svd.s * off.svd.Vᵀ) q 0 := by
        rw [hAhat_eq, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, Matrix.mul_apply]
      rw [hcol]
      have hsplit : ∑ q : Fin (min (2 * 4 * 1 * 4) 2),
          off.svd.U p q * (Matrix.diagonal off.svd.s * off.svd.Vᵀ) q 0 =
          ∑ l : Fin off.rank, off.svd.U p (Fin.castLE off.rank_le l) * Λ l := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun q : Fin (min (2 * 4 * 1 * 4) 2) ↦ q.1 < off.rank)]
        have htail0 : ∑ q ∈ Finset.univ.filter
            (fun q : Fin (min (2 * 4 * 1 * 4) 2) ↦ ¬ q.1 < off.rank),
            off.svd.U p q * (Matrix.diagonal off.svd.s * off.svd.Vᵀ) q 0 = 0 := by
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hq1 : 1 ≤ q.1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq; omega
          simp [Matrix.diagonal_mul, hsing_ge1 q hq1]
        rw [htail0, add_zero]
        refine (Finset.sum_bij (fun l _ ↦ Fin.castLE off.rank_le l)
          (fun l _ ↦ by simp [l.2]) (fun _ _ _ _ h ↦ Fin.castLE_injective off.rank_le h)
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            exact ⟨⟨q.1, hq⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)).symm
      exact hsplit.symm
    have hAhat_p : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 =
        Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2) * c₀ := by
      rw [weightedSnapshotMatrix_apply, scbWeightDiagFlat_phaseFinEquiv, scbWeightDiag_apply]
      simp [A, dt_snap]
    have hbasis : off.basis =
        scbPodBasisMatrix 2 w mesh.area (off.svd.U.submatrix id (Fin.castLE off.rank_le)) := rfl
    change c₀ = (off.basis *ᵥ Λ) idx
    rw [hbasis]
    simp only [Matrix.mulVec, dotProduct, scbPodBasisMatrix_apply, Matrix.submatrix_apply, id_eq]
    have hassoc : (∑ x : Fin off.rank,
        (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
          off.svd.U (phaseFinEquiv 2 4 1 4 idx) (Fin.castLE off.rank_le x) * Λ x) =
        (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
          ∑ x : Fin off.rank, off.svd.U p (Fin.castLE off.rank_le x) * Λ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    rw [hassoc, hDU, hAhat_p, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hdx_pos).ne']
  obtain ⟨Λ, hΛ_mem⟩ := hI_mem
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
    have h0' := congrFun hΛ_mem (0, 0, 0, 0)
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at h0'
    exact (hIbar_pos (0, 0, 0, 0)).ne' h0'
  have hφ_cell_eq : (fun g (i : Fin 1) ↦ 1 * (U_fv g i).energyCell) = φ := by
    ext g i; simp [U_fv, φ]
  have hfom_nbte : SatisfiesDiscreteNBTEOp mesh 1 1 (fun m ↦ projDir2D (Ω m)) κ
      (normCellPlanck (fun g i ↦ 1 * (U_fv g i).energyCell) B)
      (fun g i ↦ 1 * (U_fv g i).energyCell) (fun g i ↦ 1 * (U_fv g i).energyCell)
      I_inPlus I_inMinus Ibar Ibar := by
    rw [hφ_cell_eq]
    let I_raw : (Fin 2 × Fin 4 × Fin 1 × Fin 4) → ℝ := fun p ↦ (p.1 : ℝ) + 1
    have hφ_ne : ∀ g i, φ g i ≠ 0 := fun g i ↦ by fin_cases g <;> simp [φ, hpi.ne']
    have hIeq : normCornerIntensity φ I_raw = Ibar := by
      ext ⟨g, m, i, α⟩
      rw [normCornerIntensity_apply]
      have hg_ne : (g : ℝ) + 1 ≠ 0 := by positivity
      change ((g : ℝ) + 1) / (4 * Real.pi * ((g : ℝ) + 1)) = c₀
      dsimp [c₀]; field_simp [h4pi.ne', hg_ne]
    have hB_eq : B = (fun (g : Fin 2) (_ : Fin 1) ↦ (g : ℝ) + 1) :=
      funext fun g ↦ funext fun i ↦ hB_eval g i
    rw [hB_eq, ← hIeq, satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme mesh 1 1
      (fun m ↦ projDir2D (Ω m)) κ (fun (g : Fin 2) (_ : Fin 1) ↦ (g : ℝ) + 1) φ φ
      I_inPlus I_inMinus I_raw I_raw hφ_ne hφ_ne, satisfiesSCBScheme_iff]
    intro g m i α
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rw [satisfiesSCBCornerEq_iff, scbUpstreamPlus_def, scbUpstreamMinus_def,
      scbInternalHalfPlus_def, scbInternalHalfMinus_def,
      rectCornerCellMesh_neighborPlus_singleCell 1 1 0 α,
      rectCornerCellMesh_neighborMinus_singleCell 1 1 0 α]
    simp only [I_raw, I_inPlus, I_inMinus, sub_self, mul_zero, zero_add, ite_self]
    have hsum0 : ⟪projDir2D (Ω m), mesh.edgeVecPlus 0 α + mesh.edgeVecMinus 0 α +
        mesh.edgeVecHalfPlus 0 α + mesh.edgeVecHalfMinus 0 α⟫_ℝ = 0 := by
      rw [hw_mesh.edgeVec_sum_zero 0 α, inner_zero_right]
    simp only [inner_add_right] at hsum0; linarith [congrArg (· * ((g : ℝ) + 1)) hsum0]
  have hed_eq : discreteEddingtonOp w Ω Ibar = fun _ _ _ ↦ edIso := by
    ext g i α μ ν
    rw [discreteEddingtonOp_apply, Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;>
      simp [Ω, e0, e1, w, Ibar, c₀, edIso] <;> field_simp [hpi.ne'] <;> ring
  have hed_grid_eq : fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar g i α) =
      fun _ _ ↦
        { fxxCell := 1 / 2, fyyCell := 1 / 2, fxxL := 1 / 2, fxyL := 0,
          fxxR := 1 / 2, fxyR := 0, fyyB := 1 / 2, fxyB := 0, fyyT := 1 / 2, fxyT := 0 } := by
    rw [hed_eq]
    ext g i <;> rw [fvEddingtonGridOfCorner_def] <;> dsimp [edIso] <;>
      (try rw [Fin.sum_univ_four]) <;> norm_num
  have hbf_ho : ∀ (n_face : EuclideanSpace ℝ (Fin 3)) (h_n : n_face = fvUnitX ∨ n_face = -fvUnitX ∨
      n_face = fvUnitY ∨ n_face = -fvUnitY) (g : Fin 2) (i : Fin 1) (α : Fin 4),
      discreteBoundaryFactorOp w Ω (fun _ _ ↦ n_face) Ibar g i α = 1 / 2 := by
    intro n_face hn g i α
    rw [discreteBoundaryFactorOp_def, Fin.sum_univ_four]
    rcases hn with rfl | rfl | rfl | rfl <;>
      simp [fvUnitX_def, fvUnitY_def, Ω, e0, e1, w, Ibar, c₀, EuclideanSpace.inner_single_left] <;>
      field_simp [hpi.ne'] <;> ring
  have hbf_grid_eq : fvBoundaryGridOfHo w Ω Ibar =
      fun _ _ ↦ { βL := 1 / 2, βR := 1 / 2, βB := 1 / 2, βT := 1 / 2 } := by
    ext g i <;> rw [fvBoundaryGridOfHo_def] <;> dsimp
    · rw [hbf_ho (-fvUnitX) (Or.inr (Or.inl rfl)),
        hbf_ho (-fvUnitX) (Or.inr (Or.inl rfl))]; norm_num
    · rw [hbf_ho fvUnitX (Or.inl rfl), hbf_ho fvUnitX (Or.inl rfl)]; norm_num
    · rw [hbf_ho (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl))),
        hbf_ho (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl)))]; norm_num
    · rw [hbf_ho fvUnitY (Or.inr (Or.inr (Or.inl rfl))),
        hbf_ho fvUnitY (Or.inr (Or.inr (Or.inl rfl)))]; norm_num
  have hin_op : ∀ (n_face : EuclideanSpace ℝ (Fin 3)) (h_n : n_face = fvUnitX ∨ n_face = -fvUnitX ∨
      n_face = fvUnitY ∨ n_face = -fvUnitY) (g : Fin 2) (i : Fin 1) (α : Fin 4),
      discreteInflowFluxOp w Ω n_face I_inPlus g i α = -Real.pi * ((g : ℝ) + 1) := by
    intro n_face hn g i α
    rw [discreteInflowFluxOp_def, Fin.sum_univ_four]
    rcases hn with rfl | rfl | rfl | rfl <;>
      simp [fvUnitX_def, fvUnitY_def, Ω, e0, e1, w, I_inPlus, EuclideanSpace.inner_single_left]
  have hin_grid_eq : fvInflowGridOfCorner w Ω I_inPlus I_inMinus =
      fun g _ ↦
        { inL := -Real.pi * ((g : ℝ) + 1), inR := -Real.pi * ((g : ℝ) + 1),
          inB := -Real.pi * ((g : ℝ) + 1), inT := -Real.pi * ((g : ℝ) + 1) } := by
    have hI_eq : I_inMinus = I_inPlus := rfl
    rw [hI_eq]
    ext g i <;> rw [fvInflowGridOfCorner_def] <;> dsimp
    · rw [hin_op (-fvUnitX) (Or.inr (Or.inl rfl)),
        hin_op (-fvUnitX) (Or.inr (Or.inl rfl))]; ring
    · rw [hin_op fvUnitX (Or.inl rfl), hin_op fvUnitX (Or.inl rfl)]; ring
    · rw [hin_op (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl))),
        hin_op (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl)))]; ring
    · rw [hin_op fvUnitY (Or.inr (Or.inr (Or.inl rfl))),
        hin_op fvUnitY (Or.inr (Or.inr (Or.inl rfl)))]; ring
  have hfv_mloqd : SatisfiesMultigroupFVLOQD 1 1 1 1 1 1 κ B U_fv U_fv
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar g i α))
      (fvBoundaryGridOfHo w Ω Ibar) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus) := by
    rw [hed_grid_eq, hbf_grid_eq, hin_grid_eq]
    refine ⟨fun g i ↦ ?_, fun _ ↦ ⟨fun ix iy hx ↦ absurd hx (by omega),
      fun ix iy hy ↦ absurd hy (by omega)⟩, fun g ix iy ↦ ?_⟩
    · dsimp [U_fv]; rw [hB_eval g i]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> dsimp [U_fv] <;> ring
  have hEc_eq : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyCell = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyCell = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hEL_eq : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyL = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyL = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hER_eq : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyR = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyR = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hEB_eq : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyB = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyB = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hET_eq : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyT = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyT = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hEtot_ne : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyCell ≠ 0 :=
    fun i ↦ by rw [hEc_eq i]; positivity
  have hEL_ne : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyL ≠ 0 :=
    fun i ↦ by rw [hEL_eq i]; positivity
  have hER_ne : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyR ≠ 0 :=
    fun i ↦ by rw [hER_eq i]; positivity
  have hEB_ne : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyB ≠ 0 :=
    fun i ↦ by rw [hEB_eq i]; positivity
  have hET_ne : ∀ i : Fin 1, (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyT ≠ 0 :=
    fun i ↦ by rw [hET_eq i]; positivity
  have hB_ne_sum : ∀ i : Fin 1, ∑ g : Fin 2, B g i ≠ 0 := fun i ↦ by
    rw [Fin.sum_univ_two, hB_eval 0 i, hB_eval 1 i]; norm_num
  have hplanck_sb : ∀ i : Fin 1,
      4 * Real.pi * ∑ g : Fin 2, B_fn g (T₀ i) = 1 * (4 * Real.pi) * T₀ i ^ 4 := fun i ↦ by
    rw [Fin.sum_univ_two, hT4 i]; dsimp [B_fn]; rw [hT4 i]; ring
  have hmeb : SatisfiesDiscreteGreyMEBOp 1 (fun T i ↦ ε (T i))
      (fun φ i ↦ 1 * fvGreyOpacityE κ U_fv i * φ (i, 0))
      (fun i ↦ -(1 * fvGreyOpacityB κ B i * (4 * Real.pi) * T₀ i ^ 4))
      T₀ T₀ (fvMomentState (fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv g i))) := by
    ext i
    have hκE_eq : fvGreyOpacityE κ U_fv i = 5 / 3 := by
      rw [fvGreyOpacityE_def, hEc_eq i, Fin.sum_univ_two]; dsimp [U_fv, κ, κ_fn]
      field_simp [hpi.ne']; ring
    have hκB_eq : fvGreyOpacityB κ B i = 5 / 3 := by
      rw [fvGreyOpacityB_def, Fin.sum_univ_two, Fin.sum_univ_two, hB_eval 0 i, hB_eval 1 i]
      dsimp [κ, κ_fn]; norm_num
    simp only [Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply, Pi.add_apply,
      fvMomentState_zero, hT4 i, hκE_eq, hκB_eq, hEc_eq i]
    ring
  have hfom : SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
      Ibar Ibar T₀ T₀ ε U_fv U_fv := by
    refine ⟨hfom_nbte, ⟨hplanck_sb, hfv_mloqd, ?_, hmeb⟩⟩
    exact satisfiesGreyFVLOQD_of_multigroup hfv_mloqd hEtot_ne hEL_ne hER_ne hEB_ne hET_ne
      hB_ne_sum _ _ _ _
  let W := scbWeightMatrix 2 w mesh.area
  have hW : W.PosDef := posDef_scbWeightMatrix 2 hw_pos hw_mesh.area_pos
  have hTL := isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell mesh hw_mesh zero_lt_one
    zero_lt_one (fun m ↦ projDir2D (Ω m)) κ hκ_nn
    (fun g i ↦ 1 * (U_fv g i).energyCell)
    (rectCornerCellMesh_neighborPlus_singleCell 1 1)
    (rectCornerCellMesh_neighborMinus_singleCell 1 1)
  obtain ⟨hrom, _, _, _, _, huniq⟩ :=
    rom_reproduces_fom_of_mem_podRange mesh nΓPlus hW hU_orth hTL hfom hΛ_mem
  have hstep : IsROMOuterStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn I_inPlus I_inMinus
      W off.basis Ibar T₀ U_fv ε 1 ⟨Λ, U_fv, T₀⟩ ⟨Λ, U_fv, T₀⟩ :=
    (satisfiesROMTimeStep_iff_fixedPoint_isROMOuterStep mesh 1 (4 * Real.pi) 1 1 1 w Ω κ_fn B_fn
      I_inPlus I_inMinus W off.basis Ibar T₀ U_fv ε zero_lt_one ⟨Λ, U_fv, T₀⟩).mp hrom
  have hbnd_modes :
      fvBoundaryGridOfModes Λ off.bndModesPlus off.bndModesMinus =
        fvBoundaryGridOfPod w Ω off.basis Λ :=
    fvBoundaryGridOfModes_computeOfflineRom w mesh.area Ω dt_snap A φ_hist 0 Λ
  exact ⟨w, Ω, nΓPlus, nΓMinus, κ_fn, B_fn, I_inPlus, I_inMinus, Ibar, T₀, ε, dt_snap, A,
    φ_hist, U_fv, hw_pos, hw_sum, hΩ_norm, hnΓPlus_norm, hnΓMinus_norm, hκ_ne, hB_ne, hκ_pos,
    hIbar_pos, hIbar_norm, hk_pos, hrank_le, hU_orth, hΦ_eq_fv, hfom,
    ⟨Λ, hΛ_ne, hΛ_mem, hbnd_modes, hrom, huniq, hstep⟩,
    by rw [hEc_eq 0]; positivity⟩

end NontrivialCoupledWitness

end Papers.arxiv_2308_15375
