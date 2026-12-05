module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14688.Proposition1Bounds
public import Papers.arxiv_2307_14688.BinghamBounds
public import Papers.arxiv_2307_14688.MixedDiskElement

/-!
# Joint Non-Vacuity on `MixedDiskElement` and Errata Counterexamples

Instantiates the Proposition 1 eigenvalue enclosures (`Proposition1Bounds.lean`) and Section 3
Bingham--power-law eigenvalue bounds (`BinghamBounds.lean`) on the concrete two-dimensional
conforming mixed finite-element pair `(diskVelSubmodule, diskPressSubmodule)` over
`unitDisk2D = B(0, 1) ⊆ ℝ²` (`MixedDiskElement.lean`), proving joint non-vacuity and explicit
counterexamples to the unscaled lower bound `c₀² ε^{2 - p} ≤ λ` of Proposition 1(i) and the
sign-inverted upper-bound exponent `(p - 2) / 2` in the Figure 3 caption of `arXiv:2307.14688v1`
(`HelanowAhlkrona2023.tex`).

## Main declarations

* `Papers.«arxiv-2307.14688».exists_joint_prop1_witness_on_unitDisk2D`: joint instantiation of
  all Proposition 1(i) and Proposition 1(ii) hypotheses on `(diskVelSubmodule, diskPressSubmodule)`
  with non-constant strain rate `diskVelWitness`.
* `Papers.«arxiv-2307.14688».exists_joint_bingham_witness_on_unitDisk2D`: joint instantiation of
  all Section 3 Bingham eigenvalue bounds (eqs. (18)--(19)) on `MixedDiskElement`.
* `Papers.«arxiv-2307.14688».exists_counterexample_unrepaired_prop1_M_lowerBound`: explicit `d = 2`
  conforming mixed finite-element counterexample at `ν₀ = 2 > 1`, `ε = 1 / 2`, `p = 4 / 3`,
  `γ = 1`, `u_k = 0` showing `λ_min < c₀² ε^{2 - p}`.
* `Papers.«arxiv-2307.14688».exists_counterexample_fig3_caption_exponent`: explicit `d = 2`
  counterexample at `u_k = 0`, `ν₀ = 1`, `γ = 1`, `p = 4 / 3`, `ε = max 1 (8 / c₀³)` refuting
  the Figure 3 caption upper bound `(3 / ν₀)(ε² + ‖Du^k‖²)^{(p - 2)/2}`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 3 (eqs. (18)--(19), lines 314--327) and Section 4, Proposition 1 (`\label{prop:mainprop}`,
  `\label{prop:M_bounds}`, `\label{prop:Mnu_bounds}`, lines 405--418): joint non-vacuity.
* Section 5.2, Figure 3 caption (`\label{fig:Mgraphs}`, lines 631--635): exponent erratum witness.

## Formalization notes

* Section 4, Proposition 1(i) (`arXiv:2307.14688v1`, line 410; proof line 453; Figure 3 caption,
  line 631): the paper states `c₀² ε^{2 - p} ≤ λ`, omitting `1 / ν₀`. Theorem
  `exists_counterexample_unrepaired_prop1_M_lowerBound` disproves the unscaled lower bound at
  `ν₀ = 2`.
* Section 5.2, Figure 3 caption (`arXiv:2307.14688v1`, lines 631--635): prints exponent
  `(p - 2) / 2` in place of `(2 - p) / 2` at `γ = 1, p = 4 / 3`. Theorem
  `exists_counterexample_fig3_caption_exponent` disproves the printed caption upper bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section NonVacuityAndErrataCounterexample

private theorem stokesDivMatrix_diskModes_eq_diskCouplingMatrix :
    stokesDivMatrix diskVelModes diskPressModes = diskCouplingMatrix := by
  ext i j
  simp only [stokesDivMatrix_apply, diskCouplingMatrix_apply, coe_diskVelBasis,
    coe_diskPressBasis]

private lemma symmStrain_sq_strict_gt_half_grad_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : SobolevH10Vec Ω} (hdiv : sobolevDivH10L u ≠ 0) :
    ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 <
      2 * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 := by
  have hdiv_pos : 0 < ‖sobolevDivH10L u‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdiv)
  have hid := two_mul_norm_symmStrain_sq_eq_grad_sq_add_div_sq u
  linarith

private lemma diskViscousQuad_zero_eq (v : Fin 3 → ℝ) (w : SobolevH10Vec unitDisk2D)
    (hw : w = ∑ i : Fin 3, v i • diskVelModes i) :
    v ⬝ᵥ (stokesViscousMatrix 2 (1 / 2) (4 / 3) 1 (0 : SobolevH1Vec unitDisk2D) diskVelModes *ᵥ v) =
      (2 * (1 / 2 : ℝ) ^ ((4 / 3 : ℝ) - 2)) *
        ‖sobolevSymmStrainL (sobolevH10VecInclL w)‖ ^ 2 := by
  have h1 :
      v ⬝ᵥ (stokesViscousMatrix 2 (1 / 2) (4 / 3) 1 (0 : SobolevH1Vec unitDisk2D)
          diskVelModes *ᵥ v) =
      linearizedViscousForm 2 (1 / 2) (4 / 3) 1
        (0 : SobolevH1Vec unitDisk2D) (sobolevH10VecInclL w) (sobolevH10VecInclL w) := by
    rw [hw]
    exact dotProduct_stokesViscousMatrix_mulVec (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (4 / 3 : ℝ) ≤ 2) 1
      (0 : SobolevH1Vec unitDisk2D) diskVelModes v
  exact h1.trans ((linearizedViscousForm_zero_self (by norm_num : (0 : ℝ) < 1 / 2) 1 w).trans
    (congrArg (· * ‖sobolevSymmStrainL (sobolevH10VecInclL w)‖ ^ 2)
      (nuMax_def 2 (1 / 2) (4 / 3))))

private lemma mul_lt_two_mul_mul_of_lt {c g s A G : ℝ} (hc : 0 < c) (hG : G = g)
    (hA : A = (2 * c) * s) (hid : g < 2 * s) : c * G < A := by
  calc c * G = c * g := by rw [hG]
    _ < c * (2 * s) := mul_lt_mul_of_pos_left hid hc
    _ = (2 * c) * s := by ring
    _ = A := hA.symm

private lemma diskViscousQuad_strict_gt_grad (v₀ : Fin 3 → ℝ) (w : SobolevH10Vec unitDisk2D)
    (hw : w = ∑ i : Fin 3, v₀ i • diskVelModes i) (hdiv : sobolevDivH10L w ≠ 0) :
    ((1 / 2 : ℝ) ^ ((4 / 3 : ℝ) - 2)) *
        (v₀ ⬝ᵥ (stokesGradInnerMatrix diskVelModes *ᵥ v₀)) <
      v₀ ⬝ᵥ (stokesViscousMatrix 2 (1 / 2) (4 / 3) 1 (0 : SobolevH1Vec unitDisk2D)
        diskVelModes *ᵥ v₀) := by
  have hG_quad : v₀ ⬝ᵥ (stokesGradInnerMatrix diskVelModes *ᵥ v₀) =
      ‖sobolevGradL (sobolevH10VecInclL w)‖ ^ 2 := by
    rw [hw]
    exact dotProduct_stokesGradInnerMatrix_mulVec diskVelModes v₀
  exact mul_lt_two_mul_mul_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _)
    hG_quad (diskViscousQuad_zero_eq v₀ w hw) (symmStrain_sq_strict_gt_half_grad_sq hdiv)

/-- **Joint intended-domain non-vacuity on `MixedDiskElement`**: over `unitDisk2D = B(0, 1) ⊆ ℝ²`
(`d = 2`), the conforming finite-element pair `(diskVelSubmodule, diskPressSubmodule)` with
bases `(diskVelModes, diskPressModes)` and non-constant background iterate
`u_k = sobolevH10VecInclL diskVelWitness` (`strainLInftyNorm u_k > 0`) jointly satisfies every
hypothesis of Proposition 1(i) and Proposition 1(ii) (`p = 4/3`, `γ = 1`, `ν₀ = 2`, `ε = 1/2`),
with strictly positive discrete inf--sup constants `c₀ > 0`, `c_ν > 0` and preconditioned Schur
eigenvalues satisfying both two-sided enclosures. -/
theorem exists_joint_prop1_witness_on_unitDisk2D :
    let u_k : SobolevH1Vec unitDisk2D :=
      sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
    let c₀ := discreteLbbConst diskVelSubmodule diskPressSubmodule
    let c_nu :=
      discreteWeightedInfSupConst 2 (1 / 2) (4 / 3) u_k diskVelSubmodule diskPressSubmodule
    let M := pressureMassMatrix diskPressModes
    let M_nu := weightedPressureMassMatrix 2 (1 / 2) (4 / 3) u_k diskPressModes
    let S := stokesSchurMatrix 2 (1 / 2) (4 / 3) 1 u_k diskVelModes diskPressModes
    HasBoundedStrain u_k ∧
      0 < strainLInftyNorm u_k ∧
      0 < c₀ ∧
      0 < c_nu ∧
      (∃ lam_M : ℝ, IsPrecondSchurEigenvalue M S lam_M ∧
        (c₀ ^ 2 / 2) * (1 / 2 : ℝ) ^ (2 - (4 / 3 : ℝ)) ≤ lam_M ∧
        lam_M ≤ ((1 / 2 : ℝ) ^ 2 + strainLInftyNorm u_k ^ 2) ^ ((2 - (4 / 3 : ℝ)) / 2) /
          (2 * (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2)))) ∧
      (∃ lam_Mnu : ℝ, IsPrecondSchurEigenvalue M_nu S lam_Mnu ∧
        c_nu ^ 2 ≤ lam_Mnu ∧
        lam_Mnu ≤ (2 : ℝ) / (1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2))) := by
  intro u_k c₀ c_nu M M_nu S
  have hu_k : HasBoundedStrain u_k := hasBoundedStrain_diskVelWitness
  have hB : (stokesDivMatrix diskVelModes diskPressModes).HasFullRowRank := by
    rw [stokesDivMatrix_diskModes_eq_diskCouplingMatrix]
    exact hasFullRowRank_diskCouplingMatrix
  have hM := posDef_pressureMassMatrix linearIndependent_diskPressModes
  have hMnu := posDef_weightedPressureMassMatrix (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (4 / 3 : ℝ) ≤ 2) hu_k
    linearIndependent_diskPressModes
  have hS := isSymm_stokesSchurMatrix 2 (1 / 2) (4 / 3) 1 u_k diskVelModes diskPressModes
  have hp1 := prop1_M_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (4 / 3 : ℝ) ≤ 2) zero_le_one (by norm_num) hu_k
    linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  have hp2 := prop1_Mnu_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (4 / 3 : ℝ) ≤ 2) zero_le_one (by norm_num) hu_k
    linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  exact ⟨hu_k, strainLInftyNorm_diskVelWitness_pos,
    discreteLbbConst_pos isBounded_unitDisk2D
      linearIndependent_diskVelModes linearIndependent_diskPressModes hB,
    discreteWeightedInfSupConst_pos isBounded_unitDisk2D (by norm_num) (by norm_num)
      (by norm_num) hu_k linearIndependent_diskVelModes linearIndependent_diskPressModes hB,
    ⟨precondSchurMinEig hM hS, isPrecondSchurEigenvalue_precondSchurMinEig hM hS,
      hp1.1 _ (isPrecondSchurEigenvalue_precondSchurMinEig hM hS)⟩,
    ⟨precondSchurMinEig hMnu hS, isPrecondSchurEigenvalue_precondSchurMinEig hMnu hS,
      hp2.1 _ (isPrecondSchurEigenvalue_precondSchurMinEig hMnu hS)⟩⟩

/-- **Compiling counterexample to the unscaled lower bound `c₀² ε^{2 - p} ≤ λ` of Proposition 1(i)**
(`arXiv:2307.14688v1`, `\label{prop:M_bounds}`, line 410): on the concrete `d = 2` conforming
mixed finite-element space `(diskVelSubmodule, diskPressSubmodule)` over `unitDisk2D = B(0, 1)`
with `u_k = 0`, `p = 4/3`, `γ = 1`, `ε = 1/2`, and `ν₀ = 2 > 1`, `c₀ > 0` and the minimum
eigenvalue `λ_min` of `M⁻¹ S` satisfies
`λ_min < c₀² ε^{2 - p}`,
refuting the paper's unscaled lower bound `c₀² ε^{2 - p} ≤ λ` whenever `ν₀ > 1`. -/
theorem exists_counterexample_unrepaired_prop1_M_lowerBound :
    let u_k : SobolevH1Vec unitDisk2D := 0
    let c₀ := discreteLbbConst diskVelSubmodule diskPressSubmodule
    let M := pressureMassMatrix diskPressModes
    let S := stokesSchurMatrix 2 (1 / 2) (4 / 3) 1 u_k diskVelModes diskPressModes
    0 < c₀ ∧
      ∃ lam : ℝ, IsPrecondSchurEigenvalue M S lam ∧
        lam < c₀ ^ 2 * (1 / 2 : ℝ) ^ (2 - (4 / 3 : ℝ)) := by
  intro u_k c₀ M S
  have hB : (stokesDivMatrix diskVelModes diskPressModes).HasFullRowRank := by
    rw [stokesDivMatrix_diskModes_eq_diskCouplingMatrix]
    exact hasFullRowRank_diskCouplingMatrix
  have hc₀_pos : 0 < c₀ :=
    discreteLbbConst_pos isBounded_unitDisk2D
      linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  have hM := posDef_pressureMassMatrix linearIndependent_diskPressModes
  have hGrad := posDef_stokesGradInnerMatrix (Ω := unitDisk2D) isBounded_unitDisk2D
    linearIndependent_diskVelModes
  have hA := posDef_stokesViscousMatrix (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (4 / 3 : ℝ) ≤ 2) zero_le_one (by norm_num)
    (HasBoundedStrain.zero (Ω := unitDisk2D)) linearIndependent_diskVelModes
  have hS := isSymm_stokesSchurMatrix 2 (1 / 2) (4 / 3) 1 u_k diskVelModes diskPressModes
  have hS0 := isSymm_schurMatrix hGrad.isHermitian.isSymm
    (stokesDivMatrix diskVelModes diskPressModes)
  obtain ⟨q₀, hq₀_ne, hq₀_eig⟩ :=
    (isPrecondSchurEigenvalue_iff_genEigen hM).mp
      (isPrecondSchurEigenvalue_precondSchurMinEig hM hS0)
  have hq₀_M : 0 < q₀ ⬝ᵥ (M *ᵥ q₀) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hq₀_ne
  have hc₀_sq : c₀ ^ 2 = precondSchurMinEig hM hS0 := by
    have halg : c₀ = Matrix.algInfSup (stokesDivMatrix diskVelModes diskPressModes)
        (stokesGradInnerMatrix diskVelModes) M :=
      discreteLbbConst_eq_algInfSup linearIndependent_diskVelModes linearIndependent_diskPressModes
    rw [halg, Matrix.algInfSup_sq_eq_minEigenvalue hB hGrad hM, precondSchurMinEig_def]
    simp only [schurMatrix_def]
  have hq₀_S0 : q₀ ⬝ᵥ (schurMatrix (stokesGradInnerMatrix diskVelModes)
      (stokesDivMatrix diskVelModes diskPressModes) *ᵥ q₀) =
      c₀ ^ 2 * (q₀ ⬝ᵥ (M *ᵥ q₀)) := by
    rw [hq₀_eig, dotProduct_smul, smul_eq_mul, hc₀_sq]
  obtain ⟨B, hB_def⟩ :
      ∃ B : Matrix (Fin 2) (Fin 3) ℝ, B = stokesDivMatrix diskVelModes diskPressModes := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ :
      ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
        A = stokesViscousMatrix 2 (1 / 2) (4 / 3) 1 (0 : SobolevH1Vec unitDisk2D) diskVelModes :=
    ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ :
      ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G = stokesGradInnerMatrix diskVelModes := ⟨_, rfl⟩
  have hA' : A.PosDef := hA_def ▸ hA
  have hGrad' : G.PosDef := hG_def ▸ hGrad
  have hB' : B.HasFullRowRank := hB_def ▸ hB
  obtain ⟨v₀, hv₀_def⟩ : ∃ v₀ : Fin 3 → ℝ, v₀ = A⁻¹ *ᵥ (Bᵀ *ᵥ q₀) := ⟨_, rfl⟩
  have hAv₀ : A *ᵥ v₀ = Bᵀ *ᵥ q₀ := by
    rw [hv₀_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA'.isUnit), Matrix.one_mulVec]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
    hq₀_ne (hB'.transpose_mulVec_eq_zero_iff.mp (by rw [← hAv₀, h0, Matrix.mulVec_zero]))
  have hv₀_A_pos : 0 < v₀ ⬝ᵥ (A *ᵥ v₀) := by
    simpa only [star_trivial] using hA'.dotProduct_mulVec_pos hv₀_ne
  have hv₀_G_pos : 0 < v₀ ⬝ᵥ (G *ᵥ v₀) := by
    simpa only [star_trivial] using hGrad'.dotProduct_mulVec_pos hv₀_ne
  obtain ⟨w, hw⟩ : ∃ w : SobolevH10Vec unitDisk2D, w = ∑ i : Fin 3, v₀ i • diskVelModes i :=
    ⟨_, rfl⟩
  have hdiv_w_ne : sobolevDivH10L w ≠ 0 := by
    intro hdiv0
    have hBv₀ : B *ᵥ v₀ = 0 := by
      ext i
      rw [Matrix.mulVec_apply, Pi.zero_apply, dotProduct]
      simp only [Matrix.row_apply]
      have hpair : ∑ j : Fin 3, B i j * v₀ j =
          -⟪sobolevDivH10L w, diskPressModes i⟫_ℝ := by
        rw [hw, map_sum, sum_inner]
        simp_rw [map_smul, real_inner_smul_left]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB_def, stokesDivMatrix_apply]
        ring
      rw [hpair, hdiv0, inner_zero_left, neg_zero]
    have hzero : v₀ ⬝ᵥ (A *ᵥ v₀) = 0 := by
      rw [hAv₀, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm, hBv₀, dotProduct_zero]
    linarith
  have hA_strict : ((1 / 2 : ℝ) ^ ((4 / 3 : ℝ) - 2)) * (v₀ ⬝ᵥ (G *ᵥ v₀)) < v₀ ⬝ᵥ (A *ᵥ v₀) := by
    rw [hG_def, hA_def]
    exact diskViscousQuad_strict_gt_grad v₀ w hw hdiv_w_ne
  have hS_q₀ : q₀ ⬝ᵥ (S *ᵥ q₀) = v₀ ⬝ᵥ (A *ᵥ v₀) := by
    have hS_eq : S = schurMatrix A B := by
      dsimp only [S]
      rw [stokesSchurMatrix_def, hA_def, hB_def]
    rw [hS_eq, dotProduct_schurMatrix_mulVec, ← hAv₀, dotProduct_comm]
    change A⁻¹ *ᵥ (A *ᵥ v₀) ⬝ᵥ (A *ᵥ v₀) = v₀ ⬝ᵥ (A *ᵥ v₀)
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA'.isUnit), Matrix.one_mulVec]
  have hray_G : (v₀ ⬝ᵥ (A *ᵥ v₀)) ^ 2 ≤
      (q₀ ⬝ᵥ (schurMatrix G B *ᵥ q₀)) * (v₀ ⬝ᵥ (G *ᵥ v₀)) := by
    have h1 : (v₀ ⬝ᵥ (Bᵀ *ᵥ q₀)) ^ 2 ≤
        (q₀ ⬝ᵥ (schurMatrix G B *ᵥ q₀)) * (v₀ ⬝ᵥ (G *ᵥ v₀)) :=
      (div_le_iff₀ hv₀_G_pos).mp (div_le_dotProduct_schurMatrix hGrad' B q₀ hv₀_ne)
    rwa [← hAv₀] at h1
  have hq₀_S0' : q₀ ⬝ᵥ (schurMatrix G B *ᵥ q₀) = c₀ ^ 2 * (q₀ ⬝ᵥ (M *ᵥ q₀)) := by
    rw [hG_def, hB_def]
    exact hq₀_S0
  obtain ⟨c_neg, hc_neg⟩ : ∃ c_neg : ℝ, c_neg = (1 / 2 : ℝ) ^ ((4 / 3 : ℝ) - 2) := ⟨_, rfl⟩
  obtain ⟨c_pos, hc_pos⟩ : ∃ c_pos : ℝ, c_pos = (1 / 2 : ℝ) ^ (2 - (4 / 3 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨a_val, ha_val⟩ : ∃ a_val : ℝ, a_val = v₀ ⬝ᵥ (A *ᵥ v₀) := ⟨_, rfl⟩
  obtain ⟨g_val, hg_val⟩ : ∃ g_val : ℝ, g_val = v₀ ⬝ᵥ (G *ᵥ v₀) := ⟨_, rfl⟩
  obtain ⟨s0_val, hs0_val⟩ : ∃ s0_val : ℝ, s0_val = q₀ ⬝ᵥ (schurMatrix G B *ᵥ q₀) := ⟨_, rfl⟩
  obtain ⟨m_val, hm_val⟩ : ∃ m_val : ℝ, m_val = q₀ ⬝ᵥ (M *ᵥ q₀) := ⟨_, rfl⟩
  have hpow_neg_pos : 0 < c_neg := by
    rw [hc_neg]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hpow_pos : 0 < c_pos := by
    rw [hc_pos]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hS0_pos : 0 < s0_val := by
    rw [hs0_val, hq₀_S0']
    exact mul_pos (sq_pos_of_ne_zero hc₀_pos.ne') hq₀_M
  have hA_strict' : c_neg * g_val < a_val := by
    rw [hc_neg, hg_val, ha_val]
    exact hA_strict
  have hray_G' : a_val ^ 2 ≤ s0_val * g_val := by
    rw [ha_val, hs0_val, hg_val]
    exact hray_G
  have ha_pos : 0 < a_val := ha_val ▸ hv₀_A_pos
  have hstep1 : c_neg * a_val ^ 2 < s0_val * a_val := by
    calc c_neg * a_val ^ 2
        ≤ c_neg * (s0_val * g_val) := mul_le_mul_of_nonneg_left hray_G' hpow_neg_pos.le
      _ = s0_val * (c_neg * g_val) := by ring
      _ < s0_val * a_val := mul_lt_mul_of_pos_left hA_strict' hS0_pos
  have hstep2 : c_neg * a_val < s0_val := by
    have hstep1' : (c_neg * a_val) * a_val < s0_val * a_val := by
      calc (c_neg * a_val) * a_val = c_neg * a_val ^ 2 := by ring
        _ < s0_val * a_val := hstep1
    exact lt_of_mul_lt_mul_right hstep1' ha_pos.le
  have hS_lt : q₀ ⬝ᵥ (S *ᵥ q₀) < (c₀ ^ 2 * c_pos) * m_val := by
    have hprod_one : c_pos * c_neg = 1 := by
      rw [hc_pos, hc_neg, ← Real.rpow_add (by norm_num)]
      norm_num
    have hs0_eq : s0_val = c₀ ^ 2 * m_val := by
      rw [hs0_val, hm_val, hq₀_S0']
    rw [hS_q₀, ← ha_val]
    calc a_val
        = c_pos * (c_neg * a_val) := by
          rw [← mul_assoc, hprod_one, one_mul]
      _ < c_pos * s0_val := mul_lt_mul_of_pos_left hstep2 hpow_pos
      _ = s0_val * c_pos := mul_comm _ _
      _ = (c₀ ^ 2 * c_pos) * m_val := by
          rw [hs0_eq]
          ring
  let z₀ : Fin 2 → ℝ := hM.invSqrt⁻¹ *ᵥ q₀
  have hinvSqrt_symm : hM.invSqrtᵀ = hM.invSqrt := hM.posDef_invSqrt.isHermitian.isSymm.eq
  have hinvSqrt_unit : IsUnit hM.invSqrt.det :=
    (hM.invSqrt.isUnit_iff_isUnit_det).mp hM.posDef_invSqrt.isUnit
  have hinvSqrt_z₀ : hM.invSqrt *ᵥ z₀ = q₀ := by
    dsimp only [z₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinvSqrt_unit, Matrix.one_mulVec]
  have hz₀_dot : z₀ ⬝ᵥ z₀ = m_val := by
    have hM_eq : M = (hM.invSqrt * hM.invSqrt)⁻¹ := by
      rw [hM.invSqrt_mul_invSqrt, Matrix.nonsing_inv_nonsing_inv _
        ((M.isUnit_iff_isUnit_det).mp hM.isUnit)]
    have hinv_prod : hM.invSqrt⁻¹ * hM.invSqrt⁻¹ = M := by
      rw [hM_eq, Matrix.mul_inv_rev]
    have hinv_symm : (hM.invSqrt⁻¹)ᵀ = hM.invSqrt⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hinvSqrt_symm]
    calc z₀ ⬝ᵥ z₀
        = (hM.invSqrt⁻¹ *ᵥ q₀) ⬝ᵥ (hM.invSqrt⁻¹ *ᵥ q₀) := rfl
      _ = q₀ ⬝ᵥ ((hM.invSqrt⁻¹)ᵀ *ᵥ (hM.invSqrt⁻¹ *ᵥ q₀)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_comm]
      _ = m_val := by
          rw [hm_val, hinv_symm, Matrix.mulVec_mulVec, hinv_prod]
  have hS_z₀ : z₀ ⬝ᵥ ((hM.invSqrt * S * hM.invSqrt) *ᵥ z₀) = q₀ ⬝ᵥ (S *ᵥ q₀) := by
    calc z₀ ⬝ᵥ ((hM.invSqrt * S * hM.invSqrt) *ᵥ z₀)
        = (hM.invSqrtᵀ *ᵥ z₀) ⬝ᵥ (S *ᵥ (hM.invSqrt *ᵥ z₀)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = q₀ ⬝ᵥ (S *ᵥ q₀) := by rw [hinvSqrt_symm, hinvSqrt_z₀]
  have hmin_ray := (hM.isSymm_invSqrt_mul_mul_invSqrt hS).minEigenvalue_mul_dotProduct_le z₀
  rw [hz₀_dot, hS_z₀, ← precondSchurMinEig_def hM hS] at hmin_ray
  have hm_pos : 0 < m_val := hm_val ▸ hq₀_M
  have hstrict : precondSchurMinEig hM hS < c₀ ^ 2 * c_pos :=
    lt_of_mul_lt_mul_right (hmin_ray.trans_lt hS_lt) hm_pos.le
  rw [← hc_pos]
  exact ⟨hc₀_pos, precondSchurMinEig hM hS, isPrecondSchurEigenvalue_precondSchurMinEig hM hS,
    hstrict⟩

/-- **Joint intended-domain non-vacuity for the Section 3 Bingham--power-law bounds**: over
`unitDisk2D = B(0, 1) ⊆ ℝ²` (`d = 2`), the conforming pair `(diskVelSubmodule, diskPressSubmodule)`
with non-constant iterate `u_k = sobolevH10VecInclL diskVelWitness` (`strainLInftyNorm u_k > 0`)
and parameters `ν_min = 1`, `ν₀ = 2`, `ε = 1 / 2`, `p = 1` jointly satisfies every hypothesis of
equations (18)--(19) (`bingham_M_eigenvalue_bounds`, `bingham_Mnu_picard_eigenvalue_bounds`, and
`bingham_Mnu_newton_bingham_eigenvalue_bounds`), with `c₀ > 0`, `c_B > 0`, and eigenvalues inside
all three enclosures. -/
theorem exists_joint_bingham_witness_on_unitDisk2D :
    let u_k : SobolevH1Vec unitDisk2D :=
      sobolevH10VecInclL (diskVelWitness : SobolevH10Vec unitDisk2D)
    let c₀ := discreteLbbConst diskVelSubmodule diskPressSubmodule
    let c_B := discreteBinghamWeightedInfSupConst 1 2 (1 / 2) 1 u_k
      diskVelSubmodule diskPressSubmodule
    let M := pressureMassMatrix diskPressModes
    let M_B := binghamWeightedPressureMassMatrix 1 2 (1 / 2) 1 u_k diskPressModes
    let S_pic := binghamSchurMatrix 1 2 (1 / 2) 1 0 u_k diskVelModes diskPressModes
    let S_new := binghamSchurMatrix 1 2 (1 / 2) 1 1 u_k diskVelModes diskPressModes
    0 < strainLInftyNorm u_k ∧
      0 < c₀ ∧
      0 < c_B ∧
      (∃ lam_M : ℝ, IsPrecondSchurEigenvalue M S_new lam_M ∧
        c₀ ^ 2 / binghamNuMax 1 2 (1 / 2) 1 ≤ lam_M ∧ lam_M ≤ 1 / 1) ∧
      (∃ lam_pic : ℝ, IsPrecondSchurEigenvalue M_B S_pic lam_pic ∧
        c_B ^ 2 ≤ lam_pic ∧ lam_pic ≤ (2 : ℝ)) ∧
      (∃ lam_new : ℝ, IsPrecondSchurEigenvalue M_B S_new lam_new ∧
        c_B ^ 2 ≤ lam_new ∧ lam_new ≤ binghamNuMax 1 2 (1 / 2) 1 / 1) := by
  intro u_k c₀ c_B M M_B S_pic S_new
  have hB : (stokesDivMatrix diskVelModes diskPressModes).HasFullRowRank := by
    rw [stokesDivMatrix_diskModes_eq_diskCouplingMatrix]
    exact hasFullRowRank_diskCouplingMatrix
  have hM := posDef_pressureMassMatrix linearIndependent_diskPressModes
  have hMB := posDef_binghamWeightedPressureMassMatrix (d := 2) (Ω := unitDisk2D)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 2) u_k linearIndependent_diskPressModes
  have hSpic := isSymm_binghamSchurMatrix 1 2 (1 / 2) 1 0 u_k diskVelModes diskPressModes
  have hSnew := isSymm_binghamSchurMatrix 1 2 (1 / 2) 1 1 u_k diskVelModes diskPressModes
  have h18 := bingham_M_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 2) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 + (1 : ℝ) * (1 - 2))
    u_k linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  have h19p := bingham_Mnu_picard_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 2) u_k linearIndependent_diskVelModes
    linearIndependent_diskPressModes hB
  have h19n := bingham_Mnu_newton_bingham_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1 / 2)
    le_rfl (by norm_num : (1 : ℝ) ≤ 2) u_k
    linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  refine ⟨strainLInftyNorm_diskVelWitness_pos,
    discreteLbbConst_pos isBounded_unitDisk2D
      linearIndependent_diskVelModes linearIndependent_diskPressModes hB,
    discreteBinghamWeightedInfSupConst_pos isBounded_unitDisk2D
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) u_k
      linearIndependent_diskVelModes linearIndependent_diskPressModes hB,
    ⟨precondSchurMinEig hM hSnew, isPrecondSchurEigenvalue_precondSchurMinEig hM hSnew,
      h18.1 _ (isPrecondSchurEigenvalue_precondSchurMinEig hM hSnew)⟩,
    ⟨precondSchurMinEig hMB hSpic, isPrecondSchurEigenvalue_precondSchurMinEig hMB hSpic, ?_⟩,
    ⟨precondSchurMinEig hMB hSnew, isPrecondSchurEigenvalue_precondSchurMinEig hMB hSnew,
      h19n.1 _ (isPrecondSchurEigenvalue_precondSchurMinEig hMB hSnew)⟩⟩
  have hp_pic := h19p.1 _ (isPrecondSchurEigenvalue_precondSchurMinEig hMB hSpic)
  rw [← diskVelSubmodule_def, ← diskPressSubmodule_def] at hp_pic
  simpa only [Nat.cast_ofNat] using hp_pic

/-- **Compiling counterexample to the Figure 3 caption upper bound**
`(3 / ν₀)(ε² + ‖Du^k‖²)^{(p - 2) / 2}` (`arXiv:2307.14688v1`, `\label{fig:Mgraphs}`,
lines 631--635): at `u_k = 0`, `ν₀ = 1`, `γ = 1`, `p = 4 / 3`, and `ε = max 1 (8 / c₀³) > 0`
on `(diskVelSubmodule, diskPressSubmodule)` over `unitDisk2D = B(0, 1)`, the smallest eigenvalue
`lam` of `M⁻¹ S` satisfies
`(3 / 1) * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ (((4 / 3 : ℝ) - 2) / 2) < lam`. -/
theorem exists_counterexample_fig3_caption_exponent :
    let u_k : SobolevH1Vec unitDisk2D := 0
    let c₀ := discreteLbbConst diskVelSubmodule diskPressSubmodule
    let ε : ℝ := max 1 (8 / c₀ ^ 3)
    let M := pressureMassMatrix diskPressModes
    let S := stokesSchurMatrix 1 ε (4 / 3) 1 u_k diskVelModes diskPressModes
    0 < ε ∧ 0 < c₀ ∧
      ∃ lam : ℝ, IsPrecondSchurEigenvalue M S lam ∧
        (3 / 1 : ℝ) * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ (((4 / 3 : ℝ) - 2) / 2) < lam := by
  intro u_k c₀ ε M S
  have hB : (stokesDivMatrix diskVelModes diskPressModes).HasFullRowRank := by
    rw [stokesDivMatrix_diskModes_eq_diskCouplingMatrix]
    exact hasFullRowRank_diskCouplingMatrix
  have hc₀_pos : 0 < c₀ :=
    discreteLbbConst_pos isBounded_unitDisk2D
      linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  have hε_one : (1 : ℝ) ≤ ε := le_max_left _ _
  have hε_pos : 0 < ε := lt_of_lt_of_le zero_lt_one hε_one
  have hε_eight : 8 / c₀ ^ 3 ≤ ε := le_max_right _ _
  have hM := posDef_pressureMassMatrix linearIndependent_diskPressModes
  have hS := isSymm_stokesSchurMatrix 1 ε (4 / 3) 1 u_k diskVelModes diskPressModes
  have hp1 := prop1_M_eigenvalue_bounds (Ω := unitDisk2D) isBounded_unitDisk2D
    zero_lt_one hε_pos (by norm_num : (4 / 3 : ℝ) ≤ 2) zero_le_one
    (by norm_num : (0 : ℝ) < 1 + (1 : ℝ) * ((4 / 3 : ℝ) - 2))
    (HasBoundedStrain.zero (Ω := unitDisk2D))
    linearIndependent_diskVelModes linearIndependent_diskPressModes hB
  have hlam_eig : IsPrecondSchurEigenvalue M S (precondSchurMinEig hM hS) :=
    isPrecondSchurEigenvalue_precondSchurMinEig hM hS
  have hlam_lo : (c₀ ^ 2 / 1) * ε ^ (2 - (4 / 3 : ℝ)) ≤ precondSchurMinEig hM hS :=
    (hp1.1 _ hlam_eig).1
  have hcap_le :
      (3 / 1 : ℝ) * (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ (((4 / 3 : ℝ) - 2) / 2) ≤ 3 := by
    have hstrain0 : strainLInftyNorm u_k = 0 := strainLInftyNorm_zero
    have hbase : 1 ≤ ε ^ 2 + strainLInftyNorm u_k ^ 2 := by
      rw [hstrain0]
      nlinarith
    have hrpow :
        (ε ^ 2 + strainLInftyNorm u_k ^ 2) ^ (((4 / 3 : ℝ) - 2) / 2) ≤
          (1 : ℝ) ^ (((4 / 3 : ℝ) - 2) / 2) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one hbase (by norm_num)
    rw [Real.one_rpow] at hrpow
    linarith
  have hlow_ge : (4 : ℝ) ≤ (c₀ ^ 2 / 1) * ε ^ (2 - (4 / 3 : ℝ)) := by
    have hpow : (8 / c₀ ^ 3) ^ (2 - (4 / 3 : ℝ)) ≤ ε ^ (2 - (4 / 3 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hε_eight (by norm_num)
    have hid : (8 / c₀ ^ 3) ^ (2 - (4 / 3 : ℝ)) = 4 / c₀ ^ 2 := by
      have hcube : (8 : ℝ) / c₀ ^ 3 = (2 / c₀) ^ (3 : ℕ) := by ring
      rw [hcube, ← Real.rpow_natCast (2 / c₀) 3, ← Real.rpow_mul (by positivity)]
      have hexp : ((3 : ℕ) : ℝ) * (2 - (4 / 3 : ℝ)) = 2 := by norm_num
      rw [hexp, Real.rpow_two]
      ring
    rw [hid] at hpow
    have hmul : (c₀ ^ 2 / 1) * (4 / c₀ ^ 2) ≤ (c₀ ^ 2 / 1) * ε ^ (2 - (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h4 : (c₀ ^ 2 / 1) * (4 / c₀ ^ 2) = 4 := by field_simp [hc₀_pos.ne']
    linarith
  exact ⟨hε_pos, hc₀_pos, precondSchurMinEig hM hS, hlam_eig,
    lt_of_le_of_lt hcap_le (lt_of_lt_of_le (by norm_num : (3 : ℝ) < 4) (hlow_ge.trans hlam_lo))⟩

end NonVacuityAndErrataCounterexample

end Papers.arxiv_2307_14688
