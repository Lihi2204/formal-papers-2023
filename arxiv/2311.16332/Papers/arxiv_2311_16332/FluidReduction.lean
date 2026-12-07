module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dolgov, Dante Kalise, Luca Saluzzi,
   "Statistical Proper Orthogonal Decomposition for model reduction in feedback control",
   arXiv:2311.16332, https://arxiv.org/abs/2311.16332. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16332.Defs

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Model Order Reduction for Burgers' and Navier–Stokes Control

Formalization of Sections 5–6 of Dolgov–Kalise–Saluzzi (`arXiv:2311.16332`):
1. **2D Burgers' Neumann boundary control (Sect. 5)**: boundary partition of `frontier
   burgersDomain`, zero-mean expectation of `burgersInitCond`, `QuadBilinearSystem` embedding and
   Galerkin reduction to `burgersReducedRhs`, equivalence with `burgersSemilinearMat` and
   `finProdFinEquiv` linear indexing, and `errCost`/`errState`/`errTT` properties.
2. **2D Navier–Stokes backward-step Dirichlet control (Sect. 6)**: pairwise disjointness and
   `frontier nsDomain` partition, zero-mean inflow expectation, Stokes lifting superposition and
   `nsInflow` specialization, `(μ̃, u)`-separated semidiscrete splitting, Galerkin ROM projection
   (and pressure elimination under `data.D * U_l = 0`), and SDRE semilinear reduction.
3. **Vorticity cost splitting & reduced cross-term LQR feedback**: counterexample refuting
   `disc_cost_NS` (`main_arxiv.tex:1073–1075`), complete 6-term full/reduced cost splittings,
   finite-horizon and infinite-horizon cross-term LQR optimality via `Matrix.IsCrossCARE` /
   `Matrix.IsStabilizingCrossCARE`, and `Fin 2` witnesses for the factor-of-`2` discrepancy in
   `control_lqr` (`L1209`).

## Main declarations

- `burgersControlBdry_subset_frontier`, `burgersControlBdry_disjoint_homogBdry`,
  `burgers_frontier_eq_union`, `burgersInitCond_integral_eq`, `burgersQuadBilinearSystem`,
  `burgers_quadBilinear_reduction_eq`, `burgers_mass_ode_eq_quadBilinear`,
  `burgersReducedRhs_eq_semilinear`, `burgersSemilinearMat_submatrix_finProdFinEquiv`,
  `errCost_nonneg`, `errState_nonneg`, `errTT_nonneg`, `errCost_zero_of_eq`,
  `errState_zero_of_eq`, `errTT_zero_of_eq`, `errCost_triangle`.
- `ns_bdry_pairwise_disjoint`, `ns_bdry_frontier_eq_union`, `nsInflow_integral_eq_mean`,
  `stokes_lifting_superposition`, `stokes_lifting_nsInflow`, `ns_f0_lift_eq`,
  `ns_lifting_split_semidiscrete_equiv`, `ns_galerkin_rom_equiv`,
  `ns_galerkin_rom_dae_of_divFree`, `ns_sdre_rhs_eq`, `ns_sdre_omitting_quadratic_equiv`.
- `TaylorHoodNSData.isSymm_D_vort`, `TaylorHoodNSData.posSemidef_D_vort`,
  `TaylorHoodNSData.posDef_R_eff`, `errata_ns_cost_expansion_disproof`,
  `ns_fullStageCost_complete_splitting`, `ns_fullStageCost_reduced_splitting`,
  `ns_reduced_lqr_crossCARE_completion`, `ns_reduced_lqr_crossCARE_optimal`,
  `ns_reduced_lqr_crossCARE_infiniteHorizon_closedLoop`,
  `ns_reduced_lqr_crossCARE_infiniteHorizon_optimal`,
  `errata_ns_lqr_cross_factor_witness`, `errata_ns_lqr_cross_factor_ns_witness`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2311.16332`), Sects. 5–6: `fig:square`, `control_lqr`.

## Formalization Notes

Two Section 6 discrepancies are disproved and repaired:
1. Eq. `disc_cost_NS` (`main_arxiv.tex:1073–1075`) and `red_cost_NS` (`L1119`) omit
   `μ̃ᵀ Ỹᵀ D_vort Ỹ μ̃ + 2 μ̃ᵀ Ỹᵀ D_vort U u`.
2. Eq. `control_lqr` (`main_arxiv.tex:1209`) writes `2 U^ℓ_{vort}` instead of `U^ℓ_{vort}` inside
   `-R⁻¹ (ℬ(0)ᵀ P₀ + U^ℓ_{vort})`.
-/

public section

namespace Papers.arxiv_2311_16332

open MeasureTheory
open scoped Kronecker Matrix

/-! ### Section 5: 2D Burgers' Neumann Boundary Control -/

section Section5

private lemma burgersDomain_eq_prod :
    burgersDomain = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ξ; simp only [mem_burgersDomain_iff, Set.mem_prod]

private lemma frontier_burgersDomain_eq :
    frontier burgersDomain =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rw [frontier, burgersDomain_eq_prod, (isClosed_Icc.prod isClosed_Icc).closure_eq,
    interior_prod_eq, interior_Icc]

/-- The controlled boundary `{0} × [0, 1]` lies in `frontier burgersDomain`. -/
theorem burgersControlBdry_subset_frontier : burgersControlBdry ⊆ frontier burgersDomain := by
  intro ξ hξ
  rw [mem_burgersControlBdry_iff] at hξ
  rw [frontier_burgersDomain_eq, Set.mem_sdiff, Set.mem_prod, Set.mem_prod, Set.mem_Icc,
    Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioo]
  exact ⟨⟨⟨by linarith [hξ.1], by linarith [hξ.1]⟩, hξ.2⟩, fun h ↦ by linarith [hξ.1, h.1.1]⟩

/-- The controlled and homogeneous Neumann boundaries of `burgersDomain` are disjoint. -/
theorem burgersControlBdry_disjoint_homogBdry : Disjoint burgersControlBdry burgersHomogBdry := by
  rw [burgersHomogBdry_def]; exact disjoint_sdiff_self_right

/-- The controlled and homogeneous Neumann boundaries partition `frontier burgersDomain`. -/
theorem burgers_frontier_eq_union :
    burgersControlBdry ∪ burgersHomogBdry = frontier burgersDomain := by
  rw [burgersHomogBdry_def]; exact Set.union_sdiff_cancel burgersControlBdry_subset_frontier

private lemma burgersIdx_lt {M1 M2 : ℕ} (i : Fin M1) (j : Fin M2) :
    i.1 + j.1 * M1 < M1 * M2 := by
  have hi : i.1 < M1 := i.2
  have hj : j.1 + 1 ≤ M2 := j.2
  calc i.1 + j.1 * M1 < M1 + j.1 * M1 := Nat.add_lt_add_right hi _
    _ = (j.1 + 1) * M1 := by ring
    _ ≤ M2 * M1 := Nat.mul_le_mul_right M1 hj
    _ = M1 * M2 := by ring

/-- Taking expectations over zero-mean random Fourier coefficients recovers the mean initial state
`y0 ξ` for `burgersInitCond` (eq. `ic_stat`, L644–649). -/
theorem burgersInitCond_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M1 M2 : ℕ) (γ : ℝ)
    (y0 : (ℝ × ℝ) → ℝ) (μ : Ω → Fin (M1 * M2) → ℝ) (ξ : ℝ × ℝ)
    (hint : ∀ k : Fin (M1 * M2), Integrable (fun ω ↦ μ ω k) P)
    (hmean : ∀ k : Fin (M1 * M2), ∫ ω, μ ω k ∂P = 0) :
    ∫ ω, burgersInitCond M1 M2 γ y0 (μ ω) ξ ∂P = y0 ξ := by
  let coeff (i : Fin M1) (j : Fin M2) : ℝ := ((i.1 + j.1 + 2 : ℕ) : ℝ) ^ (-γ) *
    Real.cos ((i.1 + 1 : ℝ) * Real.pi * ξ.1) * Real.cos ((j.1 + 1 : ℝ) * Real.pi * ξ.2)
  let term (i : Fin M1) (j : Fin M2) (ω : Ω) : ℝ :=
    coeff i j * μ ω ⟨i.1 + j.1 * M1, burgersIdx_lt i j⟩
  have hterm : ∀ i j, Integrable (term i j) P := fun i j ↦ (hint _).const_mul _
  have hinner : ∀ i, Integrable (fun ω ↦ ∑ j : Fin M2, term i j ω) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  have houter : Integrable (fun ω ↦ ∑ i : Fin M1, ∑ j : Fin M2, term i j ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ hinner i
  have hrewrite : (fun ω ↦ burgersInitCond M1 M2 γ y0 (μ ω) ξ) =
      fun ω ↦ y0 ξ + ∑ i : Fin M1, ∑ j : Fin M2, term i j ω := by
    funext ω; rw [burgersInitCond_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [term, coeff]; ring
  rw [hrewrite, integral_add (integrable_const _) houter, integral_const, probReal_univ,
    one_smul, integral_finsetSum Finset.univ fun i _ ↦ hinner i]
  have hzero : ∀ i ∈ Finset.univ, ∫ ω, ∑ j : Fin M2, term i j ω ∂P = 0 := fun i _ ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
    exact Finset.sum_eq_zero fun j _ ↦ by simp only [term, integral_const_mul, hmean, mul_zero]
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Embedding of the semidiscrete 2D Burgers' dynamics into `QuadBilinearSystem` with
`N = 0`, `θ = 0`, and `θ₀ = 1`. -/
def burgersQuadBilinearSystem {d m : ℕ} {P : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin d × Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) : QuadBilinearSystem d m P where
  A := A; T := F; N := 0; B := B; θ := 0; θ₀ := fun _ ↦ 1

/-- Definitional expansion of `burgersQuadBilinearSystem`. -/
theorem burgersQuadBilinearSystem_def {d m : ℕ} {P : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin d × Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    (burgersQuadBilinearSystem A F B : QuadBilinearSystem d m P) =
      { A := A, T := F, N := 0, B := B, θ := 0, θ₀ := fun _ ↦ 1 } := by rfl

private lemma kronSelf_mulVec {d l : ℕ} (U_l : Matrix (Fin d) (Fin l) ℝ) (y_l : Fin l → ℝ) :
    kronSelf (U_l *ᵥ y_l) = (U_l ⊗ₖ U_l) *ᵥ kronSelf y_l := by
  ext ⟨i, j⟩
  simp only [kronSelf_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Galerkin projection of the semidiscrete Burgers `QuadBilinearSystem` onto `U_l` yields the
reduced Burgers ODE right-hand side `burgersReducedRhs` (eqs. `red_quad_bil`, `burg_red`). -/
theorem burgers_quadBilinear_reduction_eq {d l m : ℕ} {P : Type*}
    (A : Matrix (Fin d) (Fin d) ℝ) (F : Matrix (Fin d) (Fin d × Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (U_l : Matrix (Fin d) (Fin l) ℝ)
    (y_l : Fin l → ℝ) (u : Fin m → ℝ) (μ : P) :
    let S : QuadBilinearSystem d m P := burgersQuadBilinearSystem A F B
    reducedRhs U_l S.eval y_l u μ = (S.reduce U_l).eval y_l u μ ∧
      (S.reduce U_l).eval y_l u μ =
        burgersReducedRhs (U_lᵀ * A * U_l) (U_lᵀ * F * (U_l ⊗ₖ U_l)) (U_lᵀ * B) y_l u := by
  intro S
  have hS : S = { A := A, T := F, N := 0, B := B, θ := 0, θ₀ := fun _ ↦ 1 } :=
    burgersQuadBilinearSystem_def A F B
  refine ⟨?_, ?_⟩
  · rw [reducedRhs_apply, QuadBilinearSystem.eval_def, QuadBilinearSystem.eval_def]
    simp only [hS, QuadBilinearSystem.reduce_A, QuadBilinearSystem.reduce_T,
      QuadBilinearSystem.reduce_N, QuadBilinearSystem.reduce_B,
      QuadBilinearSystem.reduce_theta, QuadBilinearSystem.reduce_theta0,
      Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero, add_zero, one_smul,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, kronSelf_mulVec]
  · rw [QuadBilinearSystem.eval_def, burgersReducedRhs_apply]
    simp only [hS, QuadBilinearSystem.reduce_A, QuadBilinearSystem.reduce_T,
      QuadBilinearSystem.reduce_N, QuadBilinearSystem.reduce_B,
      QuadBilinearSystem.reduce_theta, QuadBilinearSystem.reduce_theta0,
      Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero, add_zero, one_smul]

/-- When the finite-element mass matrix `E` has unit determinant (`IsUnit E.det`), the mass-matrix
Burgers ODE (eq. `ode_burgers`, L663) is equivalent to evaluating `burgersQuadBilinearSystem`. -/
theorem burgers_mass_ode_eq_quadBilinear {d m : ℕ} {P : Type*}
    {E C : Matrix (Fin d) (Fin d) ℝ} (hE : IsUnit E.det) (α : ℝ)
    (F : Matrix (Fin d) (Fin d × Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (y_dot y : Fin d → ℝ) (u : Fin m → ℝ) (μ : P) :
    let S : QuadBilinearSystem d m P :=
      burgersQuadBilinearSystem (E⁻¹ * (C + α • E)) (E⁻¹ * F) (E⁻¹ * B)
    E *ᵥ y_dot = (C + α • E) *ᵥ y + F *ᵥ kronSelf y + B *ᵥ u ↔ y_dot = S.eval y u μ := by
  intro S
  have hSeval : S.eval y u μ = E⁻¹ *ᵥ ((C + α • E) *ᵥ y + F *ᵥ kronSelf y + B *ᵥ u) := by
    rw [QuadBilinearSystem.eval_def]
    dsimp only [S]
    rw [burgersQuadBilinearSystem_def]
    simp only [Pi.zero_apply, zero_mul, zero_smul, Finset.sum_const_zero, add_zero, one_smul,
      Matrix.mulVec_add, Matrix.mulVec_mulVec]
  rw [hSeval]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hE, Matrix.one_mulVec]
  · simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E hE, Matrix.one_mulVec] using
      congrArg (E *ᵥ ·) h

/-- Equivalence between the quadratic-bilinear reduced Burgers right-hand side (eq. `burg_red`)
and the semilinear form `burgersSemilinearMat A_l F_l y *ᵥ y + B_l *ᵥ u` (eq. `burg_red_semi`,
L676–686). -/
theorem burgersReducedRhs_eq_semilinear {l m : ℕ} (A_l : Matrix (Fin l) (Fin l) ℝ)
    (F_l : Matrix (Fin l) (Fin l × Fin l) ℝ) (B_l : Matrix (Fin l) (Fin m) ℝ)
    (y : Fin l → ℝ) (u : Fin m → ℝ) :
    burgersReducedRhs A_l F_l B_l y u = burgersSemilinearMat A_l F_l y *ᵥ y + B_l *ᵥ u := by
  rw [burgersReducedRhs_apply]
  congr 1
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, burgersSemilinearMat_apply, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    simp only [kronSelf_apply]; ring

/-- Reindexing the product column `(j, k) : Fin l × Fin l` of `F_l` by `finProdFinEquiv` yields
the 0-based linear column index `j.1 * l + k.1` (corresponding to `(j - 1) ℓ + k` in 1-indexing,
L686). -/
theorem burgersSemilinearMat_submatrix_finProdFinEquiv {l : ℕ}
    (A_l : Matrix (Fin l) (Fin l) ℝ) (F_lin : Matrix (Fin l) (Fin (l * l)) ℝ)
    (y : Fin l → ℝ) (i j : Fin l) :
    burgersSemilinearMat A_l (F_lin.submatrix id finProdFinEquiv) y i j =
      A_l i j + ∑ k : Fin l, F_lin i (finProdFinEquiv (j, k)) * y k ∧
      ∀ k : Fin l, (finProdFinEquiv (j, k)).1 = j.1 * l + k.1 := by
  refine ⟨by simp [burgersSemilinearMat_apply], fun k ↦ ?_⟩
  change k.1 + l * j.1 = j.1 * l + k.1
  ring

/-- Nonnegativity of the cost error indicator `errCost` (eq. `eq:err-model`). -/
theorem errCost_nonneg (J_full J_red : ℝ) : 0 ≤ errCost J_full J_red := by
  rw [errCost_def]; exact abs_nonneg _

/-- Nonnegativity of the trajectory error indicator `errState` under monotone time nodes
`t k.castSucc ≤ t k.succ` (eq. `eq:err-model`). -/
theorem errState_nonneg {d : ℕ} (n_t : ℕ) (t : Fin (n_t + 1) → ℝ)
    (ht : ∀ k : Fin n_t, t k.castSucc ≤ t k.succ) (y_opt y_red : Fin n_t → Fin d → ℝ) :
    0 ≤ errState n_t t y_opt y_red := by
  rw [errState_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.mpr (ht k)) (norm_nonneg _)

/-- Nonnegativity of the TT control error indicator `errTT` (eq. `eq:err-tt`). -/
theorem errTT_nonneg (J_tt J_red : ℝ) : 0 ≤ errTT J_tt J_red := by
  rw [errTT_def]; exact abs_nonneg _

/-- Vanishing of `errCost` when `J_full = J_red`. -/
theorem errCost_zero_of_eq {J_full J_red : ℝ} (h : J_full = J_red) :
    errCost J_full J_red = 0 := by simp [errCost_def, h]

/-- Vanishing of `errState` when `y_opt = y_red`. -/
theorem errState_zero_of_eq {d n_t : ℕ} {t : Fin (n_t + 1) → ℝ}
    {y_opt y_red : Fin n_t → Fin d → ℝ} (h : y_opt = y_red) :
    errState n_t t y_opt y_red = 0 := by simp [errState_def, h]

/-- Vanishing of `errTT` when `J_tt = J_red`. -/
theorem errTT_zero_of_eq {J_tt J_red : ℝ} (h : J_tt = J_red) :
    errTT J_tt J_red = 0 := by simp [errTT_def, h]

/-- Triangle inequality for `errCost`. -/
theorem errCost_triangle (J₁ J₂ J₃ : ℝ) :
    errCost J₁ J₃ ≤ errCost J₁ J₂ + errCost J₂ J₃ := by
  rw [errCost_def, errCost_def, errCost_def]; exact abs_sub_le J₁ J₂ J₃

end Section5

/-! ### Section 6: 2D Navier–Stokes Backward-Step Dirichlet Control -/

section Section6

private lemma nsDomain_eq_union :
    nsDomain =
      (Set.Ioo (-1 : ℝ) 5 ×ˢ Set.Ioo (0 : ℝ) 1) ∪
        (Set.Ioo (0 : ℝ) 5 ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  ext ξ; simp only [nsDomain_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
  tauto

private lemma frontier_nsDomain_eq :
    frontier nsDomain =
      ((Set.Icc (-1 : ℝ) 5 ×ˢ Set.Icc (0 : ℝ) 1) ∪
        (Set.Icc (0 : ℝ) 5 ×ˢ Set.Icc (-1 : ℝ) 1)) \ nsDomain := by
  have hopen : IsOpen nsDomain := by
    rw [nsDomain_eq_union]; exact (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)
  rw [frontier, hopen.interior_eq]; congr 1
  rw [nsDomain_eq_union, closure_union, closure_prod_eq, closure_prod_eq,
    closure_Ioo (by norm_num), closure_Ioo (by norm_num),
    closure_Ioo (by norm_num), closure_Ioo (by norm_num)]

/-- The four boundary components `nsBdryInflow`, `nsBdryControl`, `nsBdryOutflow`, and
`nsBdryWall` of the backward-facing step domain (Fig. `fig:backstep`) are pairwise disjoint. -/
theorem ns_bdry_pairwise_disjoint :
    Disjoint nsBdryInflow nsBdryControl ∧ Disjoint nsBdryInflow nsBdryOutflow ∧
      Disjoint nsBdryInflow nsBdryWall ∧ Disjoint nsBdryControl nsBdryOutflow ∧
      Disjoint nsBdryControl nsBdryWall ∧ Disjoint nsBdryOutflow nsBdryWall := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro ξ h1 h2
  · simp only [mem_nsBdryInflow_iff, mem_nsBdryControl_iff] at h1 h2; linarith
  · simp only [mem_nsBdryInflow_iff, mem_nsBdryOutflow_iff] at h1 h2; linarith
  · simp only [mem_nsBdryInflow_iff, mem_nsBdryWall_iff] at h1 h2
    rcases h2 with h2 | h2 | h2 <;> linarith
  · simp only [mem_nsBdryControl_iff, mem_nsBdryOutflow_iff] at h1 h2; linarith
  · simp only [mem_nsBdryControl_iff, mem_nsBdryWall_iff] at h1 h2
    rcases h2 with h2 | h2 | h2 <;> linarith
  · simp only [mem_nsBdryOutflow_iff, mem_nsBdryWall_iff] at h1 h2
    rcases h2 with h2 | h2 | h2 <;> linarith

/-- The union of `nsBdryInflow`, `nsBdryControl`, `nsBdryOutflow`, and `nsBdryWall` equals the
exact topological boundary `frontier nsDomain` (Fig. `fig:backstep`). -/
theorem ns_bdry_frontier_eq_union :
    nsBdryInflow ∪ nsBdryControl ∪ nsBdryOutflow ∪ nsBdryWall = frontier nsDomain := by
  ext ⟨x, y⟩
  rw [frontier_nsDomain_eq]
  simp only [Set.mem_union, mem_nsBdryInflow_iff, mem_nsBdryControl_iff, mem_nsBdryOutflow_iff,
    mem_nsBdryWall_iff, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, nsDomain_def, Set.mem_ofPred_eq]
  constructor
  · rintro (((⟨hx, hy0, hy1⟩ | ⟨hx, hy0, hy1⟩) | ⟨hx, hy0, hy1⟩) |
      (⟨hy, hx0, hx1⟩ | ⟨hy, hx0, hx1⟩ | ⟨hy, hx0, hx1⟩))
    · exact ⟨Or.inl ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
    · exact ⟨Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
    · exact ⟨Or.inr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
    · exact ⟨Or.inl ⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
    · exact ⟨Or.inl ⟨⟨hx0, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
    · exact ⟨Or.inr ⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩,
        by push Not; exact ⟨by intros; linarith, by intros; linarith⟩⟩
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    · push Not at hnot
      rcases eq_or_lt_of_le hy1 with rfl | hy1lt
      · right; left; exact ⟨rfl, hx0, hx1⟩
      · rcases eq_or_lt_of_le hy0 with rfl | hy0lt
        · rcases le_or_gt x 0 with hxle | hxgt
          · right; right; left; exact ⟨rfl, hx0, hxle⟩
          · rcases eq_or_lt_of_le hx1 with rfl | hx1lt
            · left; right; exact ⟨rfl, by norm_num, by norm_num⟩
            · exfalso; linarith [hnot.2 hxgt hx1lt (by norm_num)]
        · rcases eq_or_lt_of_le hx0 with rfl | hx0lt
          · left; left; left; exact ⟨rfl, hy0lt, hy1lt⟩
          · rcases eq_or_lt_of_le hx1 with rfl | hx1lt
            · left; right; exact ⟨rfl, by linarith, by linarith⟩
            · exfalso; linarith [hnot.1 hx0lt hx1lt hy0lt]
    · push Not at hnot
      rcases eq_or_lt_of_le hy1 with rfl | hy1lt
      · right; left; exact ⟨rfl, by linarith, hx1⟩
      · rcases eq_or_lt_of_le hy0 with rfl | hy0lt
        · right; right; right; exact ⟨rfl, hx0, hx1⟩
        · rcases eq_or_lt_of_le hx0 with rfl | hx0lt
          · rcases lt_trichotomy y 0 with hylt | rfl | hygt
            · left; left; right; exact ⟨rfl, hy0lt, hylt⟩
            · right; right; left; exact ⟨rfl, by norm_num, le_rfl⟩
            · exfalso; linarith [hnot.1 (by norm_num) (by norm_num) hygt]
          · rcases eq_or_lt_of_le hx1 with rfl | hx1lt
            · left; right; exact ⟨rfl, hy0lt, hy1lt⟩
            · exfalso; linarith [hnot.2 hx0lt hx1lt hy0lt]

/-- Taking expectations over zero-mean inflow fluctuations `μ` recovers the parabolic mean inflow
profile `nsMeanInflow ξ₂` (eqs. `g_stat`–`mean_inflow`, L926–933). -/
theorem nsInflow_integral_eq_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ) (γ : ℝ)
    (μ : Ω → Fin M → ℝ) (ξ₂ : ℝ)
    (hint : ∀ k : Fin M, Integrable (fun ω ↦ μ ω k) P)
    (hmean : ∀ k : Fin M, ∫ ω, μ ω k ∂P = 0) :
    ∫ ω, nsInflow M γ (μ ω) ξ₂ ∂P = nsMeanInflow ξ₂ := by
  have hterm : ∀ k : Fin M, Integrable (fun ω ↦
      ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂) * μ ω k) P :=
    fun k ↦ (hint k).const_mul _
  have hsum : Integrable (fun ω ↦ ∑ k : Fin M,
      ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂) * μ ω k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm k
  simp_rw [nsInflow_def]
  rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hterm k]
  have hzero : ∀ k ∈ Finset.univ, ∫ ω, ((k.1 + 1 : ℝ) ^ (-γ)) *
      Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂) * μ ω k ∂P = 0 := fun k _ ↦ by
    rw [integral_const_mul, hmean k, mul_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero, add_zero]

/-- Abstract Stokes lifting superposition (eqs. `Sequation`–`eq:ytildemap`, L996–1019): if `Ỹ_0`
solves the mean-inflow problem, `Ỹ_1, ..., Ỹ_M` solve the unit-mode inflow problems, and
`U_1, U_2` solve the unit-control problems, then `∑ j, μ̃_j • Ỹ_j + ∑ k, u_k • U_k` solves the
stationary Stokes BVP for any `(μ, u)`. -/
theorem stokes_lifting_superposition {V RHS G_in : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup RHS] [Module ℝ RHS]
    [AddCommGroup G_in] [Module ℝ G_in]
    {M : ℕ} (L_stokes : V →ₗ[ℝ] RHS) (B_in : V →ₗ[ℝ] G_in)
    (B_u : V →ₗ[ℝ] (Fin 2 → ℝ)) (g_in : Fin (M + 1) → G_in)
    (Y_tilde : Fin (M + 1) → V) (U_ctrl : Fin 2 → V)
    (hY_L : ∀ j : Fin (M + 1), L_stokes (Y_tilde j) = 0)
    (hY_in : ∀ j : Fin (M + 1), B_in (Y_tilde j) = g_in j)
    (hY_u : ∀ j : Fin (M + 1), B_u (Y_tilde j) = 0)
    (hU_L : ∀ k : Fin 2, L_stokes (U_ctrl k) = 0)
    (hU_in : ∀ k : Fin 2, B_in (U_ctrl k) = 0)
    (hU_u : ∀ k : Fin 2, B_u (U_ctrl k) = Pi.single k 1)
    (μ : Fin M → ℝ) (u : Fin 2 → ℝ) :
    let y_tilde : V :=
      ∑ j : Fin (M + 1), augParam μ j • Y_tilde j + ∑ k : Fin 2, u k • U_ctrl k
    L_stokes y_tilde = 0 ∧
      B_in y_tilde = g_in 0 + ∑ k : Fin M, μ k • g_in k.succ ∧ B_u y_tilde = u := by
  intro y_tilde
  refine ⟨?_, ?_, ?_⟩
  · simp [y_tilde, map_add, map_sum, map_smul, hY_L, hU_L]
  · simp only [y_tilde, map_add, map_sum, map_smul, hY_in, hU_in, smul_zero,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_succ, augParam_zero, one_smul, augParam_succ]
  · simp only [y_tilde, map_add, map_sum, map_smul, hY_u, hU_u, smul_zero,
      Finset.sum_const_zero, zero_add]
    ext i; simp [Finset.sum_apply, Pi.single_apply]

/-- Specialization of `stokes_lifting_superposition` to `nsInflow M γ μ`. -/
theorem stokes_lifting_nsInflow {V RHS : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup RHS] [Module ℝ RHS] {M : ℕ} (γ : ℝ)
    (L_stokes : V →ₗ[ℝ] RHS) (B_in : V →ₗ[ℝ] (ℝ → ℝ)) (B_u : V →ₗ[ℝ] (Fin 2 → ℝ))
    (Y_tilde : Fin (M + 1) → V) (U_ctrl : Fin 2 → V)
    (hY_L : ∀ j : Fin (M + 1), L_stokes (Y_tilde j) = 0)
    (hY_in0 : B_in (Y_tilde 0) = nsMeanInflow)
    (hY_in : ∀ k : Fin M, B_in (Y_tilde k.succ) = fun ξ₂ ↦
      (1 / 2 : ℝ) * ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂))
    (hY_u : ∀ j : Fin (M + 1), B_u (Y_tilde j) = 0)
    (hU_L : ∀ k : Fin 2, L_stokes (U_ctrl k) = 0)
    (hU_in : ∀ k : Fin 2, B_in (U_ctrl k) = 0)
    (hU_u : ∀ k : Fin 2, B_u (U_ctrl k) = Pi.single k 1)
    (μ : Fin M → ℝ) (u : Fin 2 → ℝ) :
    let y_tilde : V :=
      ∑ j : Fin (M + 1), augParam μ j • Y_tilde j + ∑ k : Fin 2, u k • U_ctrl k
    L_stokes y_tilde = 0 ∧ B_in y_tilde = nsInflow M γ μ ∧ B_u y_tilde = u := by
  let g_in : Fin (M + 1) → (ℝ → ℝ) := Fin.cons nsMeanInflow fun k ξ₂ ↦
    (1 / 2 : ℝ) * ((k.1 + 1 : ℝ) ^ (-γ)) * Real.sin (2 * Real.pi * (k.1 + 1 : ℝ) * ξ₂)
  obtain ⟨hL, hin, hu⟩ := stokes_lifting_superposition L_stokes B_in B_u g_in Y_tilde U_ctrl
    hY_L (Fin.cases hY_in0 hY_in) hY_u hU_L hU_in hU_u μ u
  refine ⟨hL, ?_, hu⟩
  rw [hin]; ext ξ₂; rw [nsInflow_def]
  simp only [g_in, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mulVec_eq_sum_transpose {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ) (v : Fin n → ℝ) :
    M *ᵥ v = ∑ j : Fin n, v j • Mᵀ j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    Matrix.transpose_apply, smul_eq_mul, mul_comm]

private lemma sum_smul_mulVec {d n : ℕ} (c : Fin n → ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    (∑ j : Fin n, c j • A j) *ᵥ v = ∑ j : Fin n, c j • (A j *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma map_mulVec_sum {d_v n : ℕ} (L : (Fin d_v → ℝ) →ₗ[ℝ] Matrix (Fin d_v) (Fin d_v) ℝ)
    (M : Matrix (Fin d_v) (Fin n) ℝ) (v : Fin n → ℝ) :
    L (M *ᵥ v) = ∑ j : Fin n, v j • L (Mᵀ j) := by
  rw [mulVec_eq_sum_transpose, map_sum]; simp_rw [map_smul]

/-- Exact separation of the Stokes-lifting forcing `f_0(μ̃, u)` into
`f(μ̃) - B(μ̃) u - F_{uu}(u ⊗ u)` (eqs. `semiDiscreteNS`, L1049 and `eq:NS-mu-u`, L1066–1068). -/
theorem ns_f0_lift_eq {d_v d_p M : ℕ} (data : TaylorHoodNSData d_v d_p M)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    data.f0Lift μ_tilde u = data.fMu μ_tilde - data.BMu μ_tilde *ᵥ u - data.FUuApply u := by
  rw [data.f0_lift_def, data.f_mu_def, data.B_mu_def, data.F_uu_apply_def]
  dsimp only
  have hA : data.A *ᵥ stokesLift data.YTilde data.UCtrl μ_tilde u =
      data.A *ᵥ (data.YTilde *ᵥ μ_tilde) + (data.A * data.UCtrl) *ᵥ u := by
    rw [stokesLift_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hFY : data.F (data.YTilde *ᵥ μ_tilde) *ᵥ (data.YTilde *ᵥ μ_tilde) =
      ∑ j : Fin (M + 1), μ_tilde j • (data.F (data.YTildeᵀ j) *ᵥ (data.YTilde *ᵥ μ_tilde)) := by
    rw [map_mulVec_sum, sum_smul_mulVec]
  have hFYU : (Matrix.of fun i k ↦ ∑ j : Fin (M + 1), μ_tilde j *
        ((data.F (data.YTildeᵀ j) *ᵥ data.UCtrlᵀ k +
          data.F (data.UCtrlᵀ k) *ᵥ data.YTildeᵀ j) i)) *ᵥ u =
      data.F (data.YTilde *ᵥ μ_tilde) *ᵥ (data.UCtrl *ᵥ u) +
        data.F (data.UCtrl *ᵥ u) *ᵥ (data.YTilde *ᵥ μ_tilde) := by
    rw [map_mulVec_sum data.F data.YTilde, map_mulVec_sum data.F data.UCtrl,
      sum_smul_mulVec, sum_smul_mulVec,
      mulVec_eq_sum_transpose data.UCtrl u, mulVec_eq_sum_transpose data.YTilde μ_tilde]
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
    ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_add]
    simp only [Finset.sum_add_distrib, add_mul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun r _ ↦ by ring
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun r _ ↦ by ring
  have hFUU : data.F (data.UCtrl *ᵥ u) *ᵥ (data.UCtrl *ᵥ u) =
      ∑ j : Fin 2, ∑ k : Fin 2, (u j * u k) • (data.F (data.UCtrlᵀ j) *ᵥ data.UCtrlᵀ k) := by
    rw [map_mulVec_sum data.F data.UCtrl u, sum_smul_mulVec]
    conv_lhs => rw [mulVec_eq_sum_transpose data.UCtrl u]
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul]
  have hFtot : data.F (stokesLift data.YTilde data.UCtrl μ_tilde u) *ᵥ
        stokesLift data.YTilde data.UCtrl μ_tilde u =
      data.F (data.YTilde *ᵥ μ_tilde) *ᵥ (data.YTilde *ᵥ μ_tilde) +
        (data.F (data.YTilde *ᵥ μ_tilde) *ᵥ (data.UCtrl *ᵥ u) +
          data.F (data.UCtrl *ᵥ u) *ᵥ (data.YTilde *ᵥ μ_tilde)) +
        data.F (data.UCtrl *ᵥ u) *ᵥ (data.UCtrl *ᵥ u) := by
    rw [stokesLift_def, map_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  rw [hA, hFtot, hFY, ← hFYU, hFUU, Matrix.add_mulVec]
  abel

/-- Exact algebraic equivalence converting eq. `semiDiscreteNS` (L1035–1050) to the
`(μ̃, u)`-separated form eq. `eq:NS-mu-u` (L1054–1068) under `y_tilde = stokesLift ...`. -/
theorem ns_lifting_split_semidiscrete_equiv {d_v d_p M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (y_ : Fin d_v → ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    let y_tilde := stokesLift data.YTilde data.UCtrl μ_tilde u
    data.A *ᵥ y_ + (data.F y_tilde + data.Fstar y_tilde) *ᵥ y_ + data.F y_ *ᵥ y_ -
        (-(data.A *ᵥ y_tilde) - data.F y_tilde *ᵥ y_tilde) =
      data.A *ᵥ y_ + data.CMu μ_tilde *ᵥ y_ + data.FYuApply y_ u + data.F y_ *ᵥ y_ -
        (data.fMu μ_tilde - data.BMu μ_tilde *ᵥ u - data.FUuApply u) := by
  intro y_tilde
  have hlin : (data.F y_tilde + data.Fstar y_tilde) *ᵥ y_ =
      data.CMu μ_tilde *ᵥ y_ + data.FYuApply y_ u := by
    rw [data.C_mu_def, data.F_yu_apply_def]
    dsimp only [y_tilde]
    rw [stokesLift_def, map_add, map_add, map_mulVec_sum data.F, map_mulVec_sum data.F,
      map_mulVec_sum data.Fstar, map_mulVec_sum data.Fstar]
    have hsplit : (∑ j : Fin (M + 1), μ_tilde j • data.F (data.YTildeᵀ j) +
          ∑ k : Fin 2, u k • data.F (data.UCtrlᵀ k)) +
        (∑ j : Fin (M + 1), μ_tilde j • data.Fstar (data.YTildeᵀ j) +
          ∑ k : Fin 2, u k • data.Fstar (data.UCtrlᵀ k)) =
        (∑ j : Fin (M + 1), μ_tilde j • (data.F (data.YTildeᵀ j) + data.Fstar (data.YTildeᵀ j))) +
          ∑ k : Fin 2, u k • (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) := by
      simp_rw [smul_add, Finset.sum_add_distrib]; abel
    rw [hsplit, Matrix.add_mulVec, sum_smul_mulVec, sum_smul_mulVec]
  have hf0 : -(data.A *ᵥ y_tilde) - data.F y_tilde *ᵥ y_tilde =
      data.fMu μ_tilde - data.BMu μ_tilde *ᵥ u - data.FUuApply u := by
    rw [← data.f0_lift_def, ns_f0_lift_eq]
  rw [hlin, hf0]
  abel

/-- Galerkin projection of eq. `eq:NS-mu-u` at `y_ = U_l *ᵥ y_l` by `U_lᵀ *ᵥ ·` yields exact
equality with the reduced-order operators `ERed, ARed, CRed, FYuRedApply, FRed, fRed,
BRed, FUuRedApply` of eq. `red_semiDiscreteNS` (L1099–1115). -/
theorem ns_galerkin_rom_equiv {d_v d_p l M : ℕ} (data : TaylorHoodNSData d_v d_p M)
    (U_l : Matrix (Fin d_v) (Fin l) ℝ) (y_l_dot y_l : Fin l → ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    U_lᵀ *ᵥ (data.E *ᵥ (U_l *ᵥ y_l_dot) + data.A *ᵥ (U_l *ᵥ y_l) +
        data.CMu μ_tilde *ᵥ (U_l *ᵥ y_l) + data.FYuApply (U_l *ᵥ y_l) u +
        data.F (U_l *ᵥ y_l) *ᵥ (U_l *ᵥ y_l)) =
      data.ERed U_l *ᵥ y_l_dot + data.ARed U_l *ᵥ y_l + data.CRed U_l μ_tilde *ᵥ y_l +
        data.FYuRedApply U_l y_l u + data.FRed U_l y_l *ᵥ y_l ∧
    U_lᵀ *ᵥ (data.fMu μ_tilde - data.BMu μ_tilde *ᵥ u - data.FUuApply u) =
      data.fRed U_l μ_tilde - data.BRed U_l μ_tilde *ᵥ u - data.FUuRedApply U_l u := by
  refine ⟨?_, ?_⟩
  · have hFyu : U_lᵀ *ᵥ data.FYuApply (U_l *ᵥ y_l) u = data.FYuRedApply U_l y_l u := by
      rw [data.F_yu_apply_def, data.F_yu_red_apply_def, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hFnl : U_lᵀ *ᵥ (data.F (U_l *ᵥ y_l) *ᵥ (U_l *ᵥ y_l)) = data.FRed U_l y_l *ᵥ y_l := by
      rw [map_mulVec_sum data.F U_l y_l, sum_smul_mulVec, Matrix.mulVec_sum, data.F_red_def,
        sum_smul_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hFyu, hFnl]
    simp only [Matrix.mulVec_mulVec, data.E_red_def, data.A_red_def, data.C_red_def,
      Matrix.mul_assoc]
  · simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, data.f_red_def, data.B_red_def,
      data.F_uu_red_apply_def]

/-- When `U_l` spans divergence-free modes (`data.D * U_l = 0`), projecting the full-order DAE
eq. `eq:NS-mu-u` at `y_ = U_l *ᵥ y_l` eliminates `Dᵀ p`, yields eq. `red_semiDiscreteNS`
(L1099–1104), and guarantees `data.D *ᵥ (U_l *ᵥ y_l) = 0`. -/
theorem ns_galerkin_rom_dae_of_divFree {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) {U_l : Matrix (Fin d_v) (Fin l) ℝ}
    (hdiv : data.D * U_l = 0) (y_l_dot y_l : Fin l → ℝ) (p : Fin d_p → ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ)
    (hdae : data.E *ᵥ (U_l *ᵥ y_l_dot) + data.A *ᵥ (U_l *ᵥ y_l) +
        data.CMu μ_tilde *ᵥ (U_l *ᵥ y_l) + data.FYuApply (U_l *ᵥ y_l) u +
        data.F (U_l *ᵥ y_l) *ᵥ (U_l *ᵥ y_l) + data.Dᵀ *ᵥ p =
      data.fMu μ_tilde - data.BMu μ_tilde *ᵥ u - data.FUuApply u) :
    data.ERed U_l *ᵥ y_l_dot + data.ARed U_l *ᵥ y_l + data.CRed U_l μ_tilde *ᵥ y_l +
        data.FYuRedApply U_l y_l u + data.FRed U_l y_l *ᵥ y_l =
      data.fRed U_l μ_tilde - data.BRed U_l μ_tilde *ᵥ u - data.FUuRedApply U_l u ∧
      data.D *ᵥ (U_l *ᵥ y_l) = 0 := by
  have hp : U_lᵀ *ᵥ (data.Dᵀ *ᵥ p) = 0 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hdiv, Matrix.transpose_zero,
      Matrix.zero_mulVec]
  obtain ⟨hlhs, hrhs⟩ := ns_galerkin_rom_equiv data U_l y_l_dot y_l μ_tilde u
  have hproj := congrArg (U_lᵀ *ᵥ ·) hdae
  rw [Matrix.mulVec_add, hp, add_zero, hlhs, hrhs] at hproj
  exact ⟨hproj, by rw [Matrix.mulVec_mulVec, hdiv, Matrix.zero_mulVec]⟩

/-- Algebraic identity equating `-(E^ℓ)⁻¹ (A^ℓ y^ℓ + C^ℓ(μ̃) y^ℓ + F^ℓ(y^ℓ) y^ℓ +
F_{yu}^ℓ(y^ℓ ⊗ u) + B^ℓ(μ̃) u)` to `sdreARed *ᵥ y_l + sdreBRed *ᵥ u` (eq. `eq_NS_sdre`). -/
theorem ns_sdre_rhs_eq {d_v d_p l M : ℕ} (data : TaylorHoodNSData d_v d_p M)
    (U_l : Matrix (Fin d_v) (Fin l) ℝ) (μ_tilde : Fin (M + 1) → ℝ)
    (y_l : Fin l → ℝ) (u : Fin 2 → ℝ) :
    -(data.ERed U_l)⁻¹ *ᵥ (data.ARed U_l *ᵥ y_l + data.CRed U_l μ_tilde *ᵥ y_l +
        data.FRed U_l y_l *ᵥ y_l + data.FYuRedApply U_l y_l u +
        data.BRed U_l μ_tilde *ᵥ u) =
      data.sdreARed U_l μ_tilde y_l *ᵥ y_l + data.sdreBRed U_l μ_tilde y_l *ᵥ u := by
  have hFyu_mat : (Matrix.of fun i k ↦
        ((U_lᵀ * (data.F (data.UCtrlᵀ k) + data.Fstar (data.UCtrlᵀ k)) * U_l) *ᵥ y_l) i) *ᵥ u =
      data.FYuRedApply U_l y_l u := by
    rw [data.F_yu_red_apply_def]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [data.sdreA_red_def, data.sdreB_red_def, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec]
  rw [← Matrix.mulVec_mulVec y_l (data.ERed U_l)⁻¹, ← Matrix.mulVec_mulVec u (data.ERed U_l)⁻¹]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hFyu_mat, ← neg_add,
    ← Matrix.mulVec_add]
  congr 2; abel

/-- Equivalence between the reduced ODE eq. `red_semiDiscreteNS` (after omitting `f_red` and
`F_uu_red`) and the SDRE semilinear system `y_l_dot = sdreARed y_l + sdreBRed u` (eq.
`eq_NS_sdre`, L1193–1203) when `IsUnit (data.ERed U_l).det`. -/
theorem ns_sdre_omitting_quadratic_equiv {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (hE : IsUnit (data.ERed U_l).det) (y_l_dot y_l : Fin l → ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    data.ERed U_l *ᵥ y_l_dot + data.ARed U_l *ᵥ y_l + data.CRed U_l μ_tilde *ᵥ y_l +
        data.FYuRedApply U_l y_l u + data.FRed U_l y_l *ᵥ y_l =
      -(data.BRed U_l μ_tilde *ᵥ u) ↔
      y_l_dot = data.sdreARed U_l μ_tilde y_l *ᵥ y_l + data.sdreBRed U_l μ_tilde y_l *ᵥ u := by
  rw [← ns_sdre_rhs_eq]
  constructor
  · intro h
    rw [← sub_eq_zero, sub_neg_eq_add] at h
    have hneg : data.ERed U_l *ᵥ y_l_dot = -(data.ARed U_l *ᵥ y_l +
        data.CRed U_l μ_tilde *ᵥ y_l + data.FRed U_l y_l *ᵥ y_l +
        data.FYuRedApply U_l y_l u + data.BRed U_l μ_tilde *ᵥ u) := by
      rw [eq_neg_iff_add_eq_zero, ← h]; abel
    have hmul := congrArg ((data.ERed U_l)⁻¹ *ᵥ ·) hneg
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hE, Matrix.one_mulVec,
      Matrix.mulVec_neg, ← Matrix.neg_mulVec] at hmul
    exact hmul
  · intro h
    have hmul := congrArg (data.ERed U_l *ᵥ ·) h
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hE, Matrix.one_mulVec] at hmul
    have h0 := eq_neg_iff_add_eq_zero.mp hmul
    rw [← sub_eq_zero, sub_neg_eq_add, ← h0]
    abel

end Section6

/-! ### Erratum #3, Complete Vorticity Cost Splitting, and Cross-Term LQR Feedback -/

section VorticityAndLQR

/-- Symmetry of the discrete vorticity matrix `D_vort = (D₂ - D₁)ᵀ * (D₂ - D₁)`. -/
theorem TaylorHoodNSData.isSymm_D_vort {d_v d_p M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) : data.DVort.IsSymm := by
  rw [data.D_vort_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive semidefiniteness of the discrete vorticity matrix `D_vort`. -/
theorem TaylorHoodNSData.posSemidef_D_vort {d_v d_p M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) : data.DVort.PosSemidef := by
  rw [data.D_vort_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Positive definiteness of the effective control weight `R_eff = δ I₂ + Uᵀ D_vort U` whenever
`0 < data.δ`. -/
theorem TaylorHoodNSData.posDef_R_eff {d_v d_p M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (hδ : 0 < data.δ) : data.REff.PosDef := by
  rw [data.R_eff_def]
  have h1 : (data.δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  have h2 : (data.UCtrlᵀ * data.DVort * data.UCtrl).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact data.posSemidef_D_vort.conjTranspose_mul_mul_same _
  exact h1.add_posSemidef h2

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hM.eq, Matrix.vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_transpose_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : m → ℝ) (y : n → ℝ) : x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]

/-- Complete 6-term algebraic splitting of the full vorticity + control stage cost under the
Stokes lifting `y = y_ + Ỹ μ̃ + U u`, retaining both `μ̃ᵀ Ỹᵀ D_vort Ỹ μ̃` and
`2 μ̃ᵀ Ỹᵀ D_vort U u` omitted from `disc_cost_NS` (`main_arxiv.tex:1073–1075`). -/
theorem ns_fullStageCost_complete_splitting {d_v d_p M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (y_ : Fin d_v → ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u =
      y_ ⬝ᵥ (data.DVort *ᵥ y_) + u ⬝ᵥ (data.REff *ᵥ u) +
        2 * (μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort) *ᵥ y_)) +
        2 * (u ⬝ᵥ ((data.UCtrlᵀ * data.DVort) *ᵥ y_)) +
        μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.YTilde) *ᵥ μ_tilde) +
        2 * (μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.UCtrl) *ᵥ u)) := by
  have hsymm := data.isSymm_D_vort
  set y_mu := data.YTilde *ᵥ μ_tilde
  set y_u := data.UCtrl *ᵥ u
  have hReff : u ⬝ᵥ (data.REff *ᵥ u) = data.δ * (u ⬝ᵥ u) + y_u ⬝ᵥ (data.DVort *ᵥ y_u) := by
    rw [data.R_eff_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort) *ᵥ y_) = y_mu ⬝ᵥ (data.DVort *ᵥ y_) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  have h2 : u ⬝ᵥ ((data.UCtrlᵀ * data.DVort) *ᵥ y_) = y_u ⬝ᵥ (data.DVort *ᵥ y_) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
  have h3 : μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.YTilde) *ᵥ μ_tilde) =
      y_mu ⬝ᵥ (data.DVort *ᵥ y_mu) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
  have h4 : μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.UCtrl) *ᵥ u) =
      y_mu ⬝ᵥ (data.DVort *ᵥ y_u) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
  rw [data.fullStageCost_def, stokesLift_def, hReff, h1, h2, h3, h4]
  change (y_ + (y_mu + y_u)) ⬝ᵥ (data.DVort *ᵥ (y_ + (y_mu + y_u))) + data.δ * (u ⬝ᵥ u) = _
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_symm hsymm y_ y_mu, dotProduct_mulVec_symm hsymm y_ y_u,
    dotProduct_mulVec_symm hsymm y_mu y_u]
  ring

/-- Complete reduced vorticity stage-cost splitting under `y_ = U_l *ᵥ y_l`, extending
`reducedShiftedStageCost` (eq. `red_cost_NS`, L1119) by the exact `μ̃ᵀ Ỹᵀ D_vort Ỹ μ̃` and
`2 μ̃ᵀ Ỹᵀ D_vort U u` terms. -/
theorem ns_fullStageCost_reduced_splitting {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (y_l : Fin l → ℝ) (μ_tilde : Fin (M + 1) → ℝ) (u : Fin 2 → ℝ) :
    data.fullStageCost (U_l *ᵥ y_l + stokesLift data.YTilde data.UCtrl μ_tilde u) u =
      data.reducedShiftedStageCost U_l μ_tilde y_l u +
        μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.YTilde) *ᵥ μ_tilde) +
        2 * (μ_tilde ⬝ᵥ ((data.YTildeᵀ * data.DVort * data.UCtrl) *ᵥ u)) := by
  rw [ns_fullStageCost_complete_splitting, data.reducedShiftedStageCost_def,
    data.D_vort_red_def, data.Y_vort_red_def, data.U_vort_red_def]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]

/-- **Erratum #3 Disproof (`disc_cost_NS`, `main_arxiv.tex:1073–1075`)**: concrete Taylor–Hood
counterexample (`d_v = 2, d_p = 1, M = 0, D₁ = 0, D₂ = [1, 0], Ỹ = [1, 0]ᵀ, U = 1, δ = 1`) with
`fullStageCost = 5 ≠ 2 = reducedShiftedStageCost`, also showing no constant offset `c` reconciles
them across all `u`. -/
theorem errata_ns_cost_expansion_disproof :
    let D₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Y_tilde : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let data : TaylorHoodNSData 2 1 0 :=
      { E := 1, A := 1, F := 0, Fstar := 0, D₁ := 0, D₂ := D₂,
        YTilde := Y_tilde, UCtrl := 1, δ := 1 }
    let μ_tilde : Fin 1 → ℝ := augParam Fin.elim0
    let y_ : Fin 2 → ℝ := 0
    let u : Fin 2 → ℝ := ![1, 0]
    0 < data.δ ∧ data.E.PosDef ∧ data.A.PosDef ∧
      data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u = 5 ∧
      data.reducedShiftedStageCost 1 μ_tilde y_ u = 2 ∧
      data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u ≠
        data.reducedShiftedStageCost 1 μ_tilde y_ u ∧
      (∫ _t in (0 : ℝ)..1,
          data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u) ≠
        (∫ _t in (0 : ℝ)..1, data.reducedShiftedStageCost 1 μ_tilde y_ u) ∧
      ¬ ∃ c : ℝ, ∀ w : Fin 2 → ℝ,
        data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde w) w =
          data.reducedShiftedStageCost 1 μ_tilde y_ w + c := by
  intro D₂ Y_tilde data μ_tilde y_ u
  have hLift : ∀ w : Fin 2 → ℝ,
      y_ + stokesLift data.YTilde data.UCtrl μ_tilde w = ![1 + w 0, w 1] := fun w ↦ by
    ext i; fin_cases i <;>
      simp [y_, data, Y_tilde, μ_tilde, stokesLift_def, Matrix.mulVec, dotProduct]
  have hDvort : data.DVort = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [data, D₂, TaylorHoodNSData.D_vort_def, Matrix.mul_apply]
  have hfull_w : ∀ w : Fin 2 → ℝ,
      data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde w) w =
        (1 + w 0) ^ 2 + w 0 ^ 2 + w 1 ^ 2 := fun w ↦ by
    rw [data.fullStageCost_def, hLift w, hDvort]
    simp [data, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hred_w : ∀ w : Fin 2 → ℝ,
      data.reducedShiftedStageCost 1 μ_tilde y_ w = 2 * w 0 ^ 2 + w 1 ^ 2 := fun w ↦ by
    rw [data.reducedShiftedStageCost_def, data.R_eff_def, hDvort]
    simp [data, y_, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hfull : data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u = 5 := by
    rw [hfull_w]; norm_num [u]
  have hred : data.reducedShiftedStageCost 1 μ_tilde y_ u = 2 := by
    rw [hred_w]; norm_num [u]
  have hint_ne : (∫ _t in (0 : ℝ)..1,
        data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde u) u) ≠
      (∫ _t in (0 : ℝ)..1, data.reducedShiftedStageCost 1 μ_tilde y_ u) := by
    rw [hfull, hred]; norm_num
  have hno_const : ¬ ∃ c : ℝ, ∀ w : Fin 2 → ℝ,
      data.fullStageCost (y_ + stokesLift data.YTilde data.UCtrl μ_tilde w) w =
        data.reducedShiftedStageCost 1 μ_tilde y_ w + c := by
    rintro ⟨c, hc⟩
    have h1 := hc ![1, 0]; have h2 := hc ![-1, 0]
    rw [hfull_w, hred_w] at h1 h2; norm_num at h1 h2; linarith
  exact ⟨by norm_num, Matrix.PosDef.one, Matrix.PosDef.one, hfull, hred,
    by rw [hfull, hred]; norm_num, hint_ne, hno_const⟩

private lemma crossTerm_stageCost_eq_shifted {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {R : Matrix m m ℝ} (hR : R.PosDef) (Q : Matrix n n ℝ)
    (S : Matrix m n ℝ) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + 2 * (u ⬝ᵥ (S *ᵥ x)) =
      x ⬝ᵥ ((Q - Sᵀ * R⁻¹ * S) *ᵥ x) +
        (u + R⁻¹ *ᵥ (S *ᵥ x)) ⬝ᵥ (R *ᵥ (u + R⁻¹ *ᵥ (S *ᵥ x))) := by
  have hRunit : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRRinv : R *ᵥ (R⁻¹ *ᵥ (S *ᵥ x)) = S *ᵥ x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hRunit, Matrix.one_mulVec]
  have hcross : (R⁻¹ *ᵥ (S *ᵥ x)) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (S *ᵥ x) := by
    rw [dotProduct_mulVec_symm hR.isHermitian.isSymm _ u, hRRinv, dotProduct_comm]
  have hquad : (R⁻¹ *ᵥ (S *ᵥ x)) ⬝ᵥ (S *ᵥ x) = x ⬝ᵥ ((Sᵀ * R⁻¹ * S) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_add, hRRinv, add_dotProduct,
    dotProduct_add, dotProduct_add, hcross, hquad]
  ring

private lemma crossTerm_drift_eq_shifted {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    A *ᵥ x + B *ᵥ u = (A - B * R⁻¹ * S) *ᵥ x + B *ᵥ (u + R⁻¹ *ᵥ (S *ᵥ x)) := by
  rw [Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

private lemma crossTerm_gain_shift_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ) (P : Matrix n n ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    (u + R⁻¹ *ᵥ (S *ᵥ x)) + Matrix.careGain B R P *ᵥ x =
      u + Matrix.crossCAREGain B R S P *ᵥ x := by
  rw [Matrix.careGain_def, Matrix.crossCAREGain_def, Matrix.mul_add, Matrix.add_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Finite-horizon integral completion of squares for the reduced Navier–Stokes quadratic
cross-term stage cost (`Q = DVortRed U_l`, `R = REff`, `S = UVortRed U_l`) around a solution
`P₀` of `Matrix.IsCrossCARE` (applied to the linearization `(A₀, B₀)` at `0`). -/
theorem ns_reduced_lqr_crossCARE_completion {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) {P₀ : Matrix (Fin l) (Fin l) ℝ}
    (hR : data.REff.PosDef)
    (hcare : Matrix.IsCrossCARE (data.sdreARed U_l μ_tilde 0)
      (data.sdreBRed U_l μ_tilde 0) data.REff (data.UVortRed U_l)
      (data.DVortRed U_l) P₀)
    {y_l : ℝ → Fin l → ℝ} {u : ℝ → Fin 2 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt y_l (data.sdreARed U_l μ_tilde 0 *ᵥ y_l t +
        data.sdreBRed U_l μ_tilde 0 *ᵥ u t) t)
    (hint_cost : IntervalIntegrable (fun t ↦
      y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
        2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) volume 0 T)
    (hint_res : IntervalIntegrable (fun t ↦
      (u t + Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0) data.REff
          (data.UVortRed U_l) P₀ *ᵥ y_l t) ⬝ᵥ
        (data.REff *ᵥ (u t + Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0)
          data.REff (data.UVortRed U_l) P₀ *ᵥ y_l t))) volume 0 T) :
    (∫ t in (0 : ℝ)..T,
        y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
          2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) =
      y_l 0 ⬝ᵥ (P₀ *ᵥ y_l 0) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T) +
        ∫ t in (0 : ℝ)..T,
          (u t + Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0) data.REff
              (data.UVortRed U_l) P₀ *ᵥ y_l t) ⬝ᵥ
            (data.REff *ᵥ (u t + Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0)
              data.REff (data.UVortRed U_l) P₀ *ᵥ y_l t)) := by
  set A₀ := data.sdreARed U_l μ_tilde 0; set B₀ := data.sdreBRed U_l μ_tilde 0
  set R := data.REff; set S := data.UVortRed U_l; set Q := data.DVortRed U_l
  let u_s : ℝ → Fin 2 → ℝ := fun t ↦ u t + R⁻¹ *ᵥ (S *ᵥ y_l t)
  have hcare_shift := (Matrix.isCrossCARE_iff_isContinuousARE hR.isHermitian.isSymm).mp hcare
  have hx_shift : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt y_l ((A₀ - B₀ * R⁻¹ * S) *ᵥ y_l t + B₀ *ᵥ u_s t) t := fun t ht ↦ by
    simpa only [u_s, ← crossTerm_drift_eq_shifted] using hx t ht
  have hint_stage := hint_cost.congr fun t _ ↦ crossTerm_stageCost_eq_shifted hR Q S (y_l t) (u t)
  have hint_res_shift : IntervalIntegrable (fun t ↦
      (u_s t + Matrix.careGain B₀ R P₀ *ᵥ y_l t) ⬝ᵥ
        (R *ᵥ (u_s t + Matrix.careGain B₀ R P₀ *ᵥ y_l t))) volume 0 T :=
    hint_res.congr fun t _ ↦ by simp only [u_s, crossTerm_gain_shift_eq]
  have hid := Matrix.integral_stageCost_eq_of_isContinuousARE
    hcare_shift hR hx_shift hint_stage hint_res_shift
  have hcost_eq : (fun t ↦ y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) +
        2 * (u t ⬝ᵥ (S *ᵥ y_l t))) =
      fun t ↦ y_l t ⬝ᵥ ((Q - Sᵀ * R⁻¹ * S) *ᵥ y_l t) + u_s t ⬝ᵥ (R *ᵥ u_s t) :=
    funext fun t ↦ crossTerm_stageCost_eq_shifted hR Q S (y_l t) (u t)
  have hres_eq : (fun t ↦ (u_s t + Matrix.careGain B₀ R P₀ *ᵥ y_l t) ⬝ᵥ
        (R *ᵥ (u_s t + Matrix.careGain B₀ R P₀ *ᵥ y_l t))) =
      fun t ↦ (u t + Matrix.crossCAREGain B₀ R S P₀ *ᵥ y_l t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.crossCAREGain B₀ R S P₀ *ᵥ y_l t)) :=
    funext fun t ↦ by simp only [u_s, crossTerm_gain_shift_eq]
  rw [hcost_eq, hid, hres_eq]

/-- Finite-horizon optimality and uniqueness of the reduced cross-term LQR feedback
`u(t) = -Matrix.crossCAREGain B₀ R S P₀ *ᵥ y_l t = -R⁻¹ *ᵥ ((B₀ᵀ * P₀ + UVortRed) *ᵥ y_l t)`
(repairing the factor of `2` in `control_lqr`, `main_arxiv.tex:1207–1211`). -/
theorem ns_reduced_lqr_crossCARE_optimal {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) {P₀ : Matrix (Fin l) (Fin l) ℝ}
    (hR : data.REff.PosDef)
    (hcare : Matrix.IsCrossCARE (data.sdreARed U_l μ_tilde 0)
      (data.sdreBRed U_l μ_tilde 0) data.REff (data.UVortRed U_l)
      (data.DVortRed U_l) P₀)
    {y_l : ℝ → Fin l → ℝ} {u : ℝ → Fin 2 → ℝ} {T : ℝ} (hT : 0 < T)
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt y_l (data.sdreARed U_l μ_tilde 0 *ᵥ y_l t +
        data.sdreBRed U_l μ_tilde 0 *ᵥ u t) t)
    (huc : ContinuousOn u (Set.Icc 0 T)) :
    (y_l 0 ⬝ᵥ (P₀ *ᵥ y_l 0) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T) ≤
        ∫ t in (0 : ℝ)..T,
          y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
            2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) ∧
      (((∫ t in (0 : ℝ)..T,
          y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
            2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) =
          y_l 0 ⬝ᵥ (P₀ *ᵥ y_l 0) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T)) ↔
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          u t = -(Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0) data.REff
            (data.UVortRed U_l) P₀ *ᵥ y_l t)) ∧
      (∀ x : Fin l → ℝ,
        -(Matrix.crossCAREGain (data.sdreBRed U_l μ_tilde 0) data.REff
            (data.UVortRed U_l) P₀ *ᵥ x) =
          -(data.REff⁻¹ *ᵥ
            (((data.sdreBRed U_l μ_tilde 0)ᵀ * P₀ + data.UVortRed U_l) *ᵥ x))) := by
  set B₀ := data.sdreBRed U_l μ_tilde 0
  set R := data.REff; set S := data.UVortRed U_l; set Q := data.DVortRed U_l
  set K := Matrix.crossCAREGain B₀ R S P₀
  let res : ℝ → ℝ := fun t ↦ (u t + K *ᵥ y_l t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ y_l t))
  have hy_cont : ContinuousOn y_l (Set.Icc 0 T) := fun t ht ↦
    (hx t (by rwa [Set.uIcc_of_le hT.le])).continuousAt.continuousWithinAt
  have hmv : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) {f : ℝ → Fin b → ℝ},
      ContinuousOn f (Set.Icc 0 T) → ContinuousOn (fun t ↦ M *ᵥ f t) (Set.Icc 0 T) :=
    fun M _ hf ↦ continuousOn_pi.mpr fun _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul (continuousOn_pi.mp hf j)
  have hdot : ∀ {a : ℕ} {f g : ℝ → Fin a → ℝ}, ContinuousOn f (Set.Icc 0 T) →
      ContinuousOn g (Set.Icc 0 T) → ContinuousOn (fun t ↦ f t ⬝ᵥ g t) (Set.Icc 0 T) :=
    fun hf hg ↦ continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuousOn_pi.mp hf i).mul (continuousOn_pi.mp hg i)
  have hcost_cont : ContinuousOn (fun t ↦
      y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t))) (Set.Icc 0 T) :=
    ((hdot hy_cont (hmv Q hy_cont)).add (hdot huc (hmv R huc))).add
      (continuousOn_const.mul (hdot huc (hmv S hy_cont)))
  have hres_cont : ContinuousOn res (Set.Icc 0 T) :=
    hdot (huc.add (hmv K hy_cont)) (hmv R (huc.add (hmv K hy_cont)))
  have hcomp := ns_reduced_lqr_crossCARE_completion data U_l μ_tilde hR hcare hx
    (hcost_cont.intervalIntegrable_of_Icc hT.le) (hres_cont.intervalIntegrable_of_Icc hT.le)
  have hres_nonneg : ∀ t : ℝ, 0 ≤ res t := fun t ↦ by
    simpa only [res, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t + K *ᵥ y_l t)
  have hint_res_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, res t :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ hres_nonneg t
  refine ⟨by linarith [hcomp, hint_res_nonneg], ?_, fun x ↦ ?_⟩
  · constructor
    · intro heq t ht
      have hint0 : ∫ τ in (0 : ℝ)..T, res τ = 0 := by linarith [hcomp, heq]
      have hae : res =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
          (Filter.Eventually.of_forall hres_nonneg)
          (hres_cont.intervalIntegrable_of_Icc hT.le)).mp hint0
      have hIoo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
      have heq_Icc : Set.EqOn res 0 (Set.Icc 0 T) :=
        (Measure.eqOn_open_of_ae_eq hIoo isOpen_Ioo (hres_cont.mono Set.Ioo_subset_Icc_self)
          continuousOn_const).of_subset_closure hres_cont continuousOn_const
          Set.Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
      have hvec0 : u t + K *ᵥ y_l t = 0 := hR.mulVec_injective (by
        simpa only [Matrix.mulVec_zero] using
          hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [res] using heq_Icc ht))
      exact eq_neg_of_add_eq_zero_left hvec0
    · intro hu
      have hint0 : ∫ t in (0 : ℝ)..T, res t = 0 :=
        (intervalIntegral.integral_congr fun t ht ↦ by
          have htIcc : t ∈ Set.Icc 0 T := by rwa [Set.uIcc_of_le hT.le] at ht
          simp [res, hu t htIcc]).trans intervalIntegral.integral_zero
      linarith [hcomp, hint0]
  · dsimp only [K]; rw [Matrix.crossCAREGain_def, Matrix.mulVec_mulVec]

open scoped Matrix.Norms.L2Operator in
private lemma ns_hasDerivAt_exp_smul_mulVec {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ)
    (x₀ : Fin l → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
  let : NormedAlgebra ℚ (Matrix (Fin l) (Fin l) ℝ) := .restrictScalars ℚ ℝ _
  have h : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := hasDerivAt_exp_smul_const' A t
  let evalCLM : Matrix (Fin l) (Fin l) ℝ →L[ℝ] (Fin l → ℝ) :=
    { toFun := fun M ↦ M *ᵥ x₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec]
      cont := continuous_id.matrix_mulVec continuous_const }
  simpa only [evalCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def, Matrix.mulVec_mulVec] using (evalCLM.hasFDerivAt.comp_hasDerivAt t h)

private lemma ns_tendsto_exp_smul_mulVec_zero {l : ℕ} {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : A.IsHurwitzStable) (x₀ : Fin l → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ x₀) Filter.atTop (nhds 0) := by
  have hcont : Continuous (fun M : Matrix (Fin l) (Fin l) ℝ ↦ M *ᵥ x₀) :=
    continuous_id.matrix_mulVec continuous_const
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    (hcont.continuousAt.tendsto.comp hA.tendsto_exp_smul_atTop_zero)

open scoped Matrix.Norms.L2Operator in
private lemma ns_integrableOn_exp_smul_quadForm {l : ℕ} {CL : Matrix (Fin l) (Fin l) ℝ}
    (hCL : CL.IsHurwitzStable) (M : Matrix (Fin l) (Fin l) ℝ) (x₀ : Fin l → ℝ) :
    IntegrableOn (fun t : ℝ ↦
      (NormedSpace.exp (t • CL) *ᵥ x₀) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • CL) *ᵥ x₀)))
      (Set.Ici (0 : ℝ)) := by
  have hint := hCL.transpose.integrableOn_exp_smul_mul_exp_smul_transpose M
  let qCLM : Matrix (Fin l) (Fin l) ℝ →L[ℝ] ℝ :=
    { toFun := fun X ↦ x₀ ⬝ᵥ (X *ᵥ x₀)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c X ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := Continuous.dotProduct continuous_const
        (continuous_id.matrix_mulVec continuous_const) }
  refine IntegrableOn.congr_fun (qCLM.integrable_comp hint) (fun t _ ↦ ?_) measurableSet_Ici
  dsimp only [Function.comp_def, qCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk]
  have hrhs :
      x₀ ⬝ᵥ ((NormedSpace.exp (t • CLᵀ) * M * NormedSpace.exp (t • CLᵀᵀ)) *ᵥ x₀) =
        (NormedSpace.exp (t • CL) *ᵥ x₀) ⬝ᵥ (M *ᵥ (NormedSpace.exp (t • CL) *ᵥ x₀)) := by
    rw [Matrix.transpose_transpose, ← Matrix.transpose_smul, Matrix.exp_transpose,
      ← Matrix.mulVec_mulVec x₀ ((NormedSpace.exp (t • CL))ᵀ * M) (NormedSpace.exp (t • CL)),
      ← Matrix.mulVec_mulVec (NormedSpace.exp (t • CL) *ᵥ x₀) (NormedSpace.exp (t • CL))ᵀ M,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact hrhs

private lemma ns_tendsto_intervalIntegral_of_integrableOn_Ici {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ici (0 : ℝ))) :
    Filter.Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) Filter.atTop
      (nhds (∫ t in Set.Ici (0 : ℝ), f t)) := by
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hf) Filter.tendsto_id

/-- Infinite-horizon closed-loop trajectory and exact cost for the reduced linearized
Navier–Stokes cross-term LQR feedback `-R⁻¹ (B₀ᵀ P₀ + UVortRed) y_l` around a stabilizing
solution `P₀` of `Matrix.IsStabilizingCrossCARE` (`main_arxiv.tex:1207–1211`). -/
theorem ns_reduced_lqr_crossCARE_infiniteHorizon_closedLoop {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) {P₀ : Matrix (Fin l) (Fin l) ℝ}
    (hR : data.REff.PosDef)
    (hcare : Matrix.IsStabilizingCrossCARE (data.sdreARed U_l μ_tilde 0)
      (data.sdreBRed U_l μ_tilde 0) data.REff (data.UVortRed U_l)
      (data.DVortRed U_l) P₀) (x₀ : Fin l → ℝ) :
    let A₀ := data.sdreARed U_l μ_tilde 0
    let B₀ := data.sdreBRed U_l μ_tilde 0
    let R := data.REff
    let S := data.UVortRed U_l
    let Q := data.DVortRed U_l
    let K := Matrix.crossCAREGain B₀ R S P₀
    let CL₀ := Matrix.crossCAREClosedLoop A₀ B₀ R S P₀
    let y_star : ℝ → Fin l → ℝ := fun t ↦ NormedSpace.exp (t • CL₀) *ᵥ x₀
    let u_star : ℝ → Fin 2 → ℝ := fun t ↦ -(K *ᵥ y_star t)
    y_star 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt y_star (A₀ *ᵥ y_star t + B₀ *ᵥ u_star t) t) ∧
      Filter.Tendsto y_star Filter.atTop (nhds 0) ∧
      IntegrableOn (fun t ↦
        y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
          2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) (Set.Ici (0 : ℝ)) ∧
      (∫ t in Set.Ici (0 : ℝ),
        y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
          2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) = x₀ ⬝ᵥ (P₀ *ᵥ x₀) ∧
      (∀ t : ℝ, u_star t = -(R⁻¹ *ᵥ ((B₀ᵀ * P₀ + S) *ᵥ y_star t))) := by
  intro A₀ B₀ R S Q K CL₀ y_star u_star
  have hy0 : y_star 0 = x₀ := by simp [y_star]
  have hderiv : ∀ t : ℝ, HasDerivAt y_star (A₀ *ᵥ y_star t + B₀ *ᵥ u_star t) t := fun t ↦ by
    refine (ns_hasDerivAt_exp_smul_mulVec CL₀ x₀ t).congr_deriv ?_
    change CL₀ *ᵥ y_star t = A₀ *ᵥ y_star t + B₀ *ᵥ (-(K *ᵥ y_star t))
    dsimp only [CL₀]
    rw [Matrix.crossCAREClosedLoop_def, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec (y_star t) B₀ (B₀.crossCAREGain R S P₀), Matrix.mulVec_neg,
      sub_eq_add_neg]
  have hlim : Filter.Tendsto y_star Filter.atTop (nhds 0) :=
    ns_tendsto_exp_smul_mulVec_zero hcare.2 x₀
  have hcost_quad : ∀ t : ℝ,
      y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
          2 * (u_star t ⬝ᵥ (S *ᵥ y_star t)) =
        y_star t ⬝ᵥ ((Q + Kᵀ * R * K - Kᵀ * S - Sᵀ * K) *ᵥ y_star t) := fun t ↦ by
    have h1 : u_star t ⬝ᵥ (R *ᵥ u_star t) = y_star t ⬝ᵥ ((Kᵀ * R * K) *ᵥ y_star t) := by
      have hrhs : y_star t ⬝ᵥ ((Kᵀ * R * K) *ᵥ y_star t) =
          (K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (K *ᵥ y_star t)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (y_star t) Kᵀ (R * K),
          ← Matrix.mulVec_mulVec (y_star t) R K, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      dsimp only [u_star]
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hrhs]
    have h2 : u_star t ⬝ᵥ (S *ᵥ y_star t) = -(y_star t ⬝ᵥ ((Kᵀ * S) *ᵥ y_star t)) := by
      dsimp only [u_star]
      rw [neg_dotProduct, ← Matrix.mulVec_mulVec (y_star t) Kᵀ S,
        dotProduct_transpose_mulVec K (y_star t) (S *ᵥ y_star t)]
    have h3 : y_star t ⬝ᵥ ((Kᵀ * S) *ᵥ y_star t) = y_star t ⬝ᵥ ((Sᵀ * K) *ᵥ y_star t) := by
      rw [← Matrix.mulVec_mulVec (y_star t) Kᵀ S, ← Matrix.mulVec_mulVec (y_star t) Sᵀ K,
        dotProduct_transpose_mulVec, dotProduct_comm, dotProduct_transpose_mulVec]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
    linarith
  have hint : IntegrableOn (fun t ↦
      y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
        2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) (Set.Ici (0 : ℝ)) :=
    (ns_integrableOn_exp_smul_quadForm hcare.2 (Q + Kᵀ * R * K - Kᵀ * S - Sᵀ * K) x₀).congr_fun
      (fun t _ ↦ (hcost_quad t).symm) measurableSet_Ici
  have hT_lim := ns_tendsto_intervalIntegral_of_integrableOn_Ici hint
  have hT_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T,
        y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
          2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) =
        x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_star T ⬝ᵥ (P₀ *ᵥ y_star T) := fun T hT ↦ by
    have hIcc : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hT]; exact fun _ ht ↦ ht.1
    have hint_cost : IntervalIntegrable (fun t ↦
        y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
          2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) volume 0 T :=
      (hint.mono_set hIcc).intervalIntegrable
    have hres0 : ∀ t, (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t)) = 0 :=
      fun t ↦ by simp [u_star]
    have hint_res : IntervalIntegrable (fun t ↦
        (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t))) volume 0 T := by
      simpa only [hres0] using (intervalIntegrable_const (c := (0 : ℝ)))
    have hcomp := ns_reduced_lqr_crossCARE_completion data U_l μ_tilde hR hcare.1
      (fun t _ ↦ hderiv t) hint_cost hint_res
    have hres_int : ∫ t in (0 : ℝ)..T,
        (u_star t + K *ᵥ y_star t) ⬝ᵥ (R *ᵥ (u_star t + K *ᵥ y_star t)) = 0 := by
      simp [hres0]
    rw [hy0, hres_int, add_zero] at hcomp
    exact hcomp
  have h_quad_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_star T ⬝ᵥ (P₀ *ᵥ y_star T)) Filter.atTop
        (nhds (x₀ ⬝ᵥ (P₀ *ᵥ x₀))) := by
    have hcont : Continuous (fun z : Fin l → ℝ ↦ z ⬝ᵥ (P₀ *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hq : Filter.Tendsto (fun T : ℝ ↦ y_star T ⬝ᵥ (P₀ *ᵥ y_star T)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
        (hcont.continuousAt.tendsto.comp hlim)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have hcost : (∫ t in Set.Ici (0 : ℝ),
      y_star t ⬝ᵥ (Q *ᵥ y_star t) + u_star t ⬝ᵥ (R *ᵥ u_star t) +
        2 * (u_star t ⬝ᵥ (S *ᵥ y_star t))) = x₀ ⬝ᵥ (P₀ *ᵥ x₀) :=
    tendsto_nhds_unique (hT_lim.congr' (Filter.eventually_atTop.mpr ⟨0, hT_eq⟩)) h_quad_lim
  refine ⟨hy0, hderiv, hlim, hint, hcost, fun t ↦ ?_⟩
  dsimp only [u_star, K]
  rw [Matrix.crossCAREGain_def, ← Matrix.mulVec_mulVec (y_star t) R⁻¹ (B₀ᵀ * P₀ + S)]

/-- Infinite-horizon optimality and uniqueness of the reduced cross-term LQR feedback
`u(t) = -Matrix.crossCAREGain B₀ R S P₀ *ᵥ y_l t = -R⁻¹ *ᵥ ((B₀ᵀ * P₀ + UVortRed) *ᵥ y_l t)`
for the linearized Navier–Stokes system (`main_arxiv.tex:1207–1211`). -/
theorem ns_reduced_lqr_crossCARE_infiniteHorizon_optimal {d_v d_p l M : ℕ}
    (data : TaylorHoodNSData d_v d_p M) (U_l : Matrix (Fin d_v) (Fin l) ℝ)
    (μ_tilde : Fin (M + 1) → ℝ) {P₀ : Matrix (Fin l) (Fin l) ℝ}
    (hR : data.REff.PosDef)
    (hcare : Matrix.IsStabilizingCrossCARE (data.sdreARed U_l μ_tilde 0)
      (data.sdreBRed U_l μ_tilde 0) data.REff (data.UVortRed U_l)
      (data.DVortRed U_l) P₀) {x₀ : Fin l → ℝ}
    {y_l : ℝ → Fin l → ℝ} {u : ℝ → Fin 2 → ℝ}
    (hx₀ : y_l 0 = x₀)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt y_l (data.sdreARed U_l μ_tilde 0 *ᵥ y_l t +
        data.sdreBRed U_l μ_tilde 0 *ᵥ u t) t)
    (hy_lim : Filter.Tendsto y_l Filter.atTop (nhds 0))
    (huc : ContinuousOn u (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn (fun t ↦
      y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
        2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) (Set.Ici (0 : ℝ))) :
    (x₀ ⬝ᵥ (P₀ *ᵥ x₀) ≤ ∫ t in Set.Ici (0 : ℝ),
        y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
          2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) ∧
      (((∫ t in Set.Ici (0 : ℝ),
          y_l t ⬝ᵥ (data.DVortRed U_l *ᵥ y_l t) + u t ⬝ᵥ (data.REff *ᵥ u t) +
            2 * (u t ⬝ᵥ (data.UVortRed U_l *ᵥ y_l t))) = x₀ ⬝ᵥ (P₀ *ᵥ x₀)) ↔
        ∀ t ∈ Set.Ici (0 : ℝ),
          u t = -(data.REff⁻¹ *ᵥ
            (((data.sdreBRed U_l μ_tilde 0)ᵀ * P₀ + data.UVortRed U_l) *ᵥ y_l t))) := by
  set B₀ := data.sdreBRed U_l μ_tilde 0
  set R := data.REff; set S := data.UVortRed U_l; set Q := data.DVortRed U_l
  set K := Matrix.crossCAREGain B₀ R S P₀
  let res : ℝ → ℝ := fun t ↦ (u t + K *ᵥ y_l t) ⬝ᵥ (R *ᵥ (u t + K *ᵥ y_l t))
  have hy_cont : ContinuousOn y_l (Set.Ici (0 : ℝ)) := fun t ht ↦
    (hx t ht).continuousAt.continuousWithinAt
  have hres_cont_Ici : ContinuousOn res (Set.Ici (0 : ℝ)) := by
    have hsum : ContinuousOn (fun t ↦ u t + K *ᵥ y_l t) (Set.Ici (0 : ℝ)) :=
      huc.add ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hy_cont)
    have hRsum : ContinuousOn (fun t ↦ R *ᵥ (u t + K *ᵥ y_l t)) (Set.Ici (0 : ℝ)) :=
      (continuous_const.matrix_mulVec continuous_id).comp_continuousOn hsum
    exact (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hsum.prodMk hRsum)
  have hres_nonneg : ∀ t : ℝ, 0 ≤ res t := fun t ↦ by
    simpa only [res, star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t + K *ᵥ y_l t)
  have hT_eq : ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0 : ℝ)..T,
        y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t))) =
        x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T) + ∫ t in (0 : ℝ)..T, res t := fun T hT ↦ by
    have hIcc : Set.uIcc (0 : ℝ) T ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le hT]; exact fun _ ht ↦ ht.1
    have hint_cost : IntervalIntegrable (fun t ↦
        y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t))) volume 0 T :=
      (hint.mono_set hIcc).intervalIntegrable
    have hint_res : IntervalIntegrable res volume 0 T :=
      (hres_cont_Ici.mono hIcc).intervalIntegrable
    have hcomp := ns_reduced_lqr_crossCARE_completion data U_l μ_tilde hR hcare.1
      (fun t ht ↦ hx t (hIcc ht)) hint_cost hint_res
    rwa [hx₀] at hcomp
  have h_rhs_lim := ns_tendsto_intervalIntegral_of_integrableOn_Ici hint
  have h_quad_lim :
      Filter.Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T)) Filter.atTop
        (nhds (x₀ ⬝ᵥ (P₀ *ᵥ x₀))) := by
    have hcont : Continuous (fun z : Fin l → ℝ ↦ z ⬝ᵥ (P₀ *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hq : Filter.Tendsto (fun T : ℝ ↦ y_l T ⬝ᵥ (P₀ *ᵥ y_l T)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Matrix.mulVec_zero, dotProduct_zero] using
        (hcont.continuousAt.tendsto.comp hy_lim)
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have hle : x₀ ⬝ᵥ (P₀ *ᵥ x₀) ≤ ∫ t in Set.Ici (0 : ℝ),
      y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t)) := by
    refine le_of_tendsto_of_tendsto h_quad_lim h_rhs_lim
      (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
    have hres_int : 0 ≤ ∫ t in (0 : ℝ)..T, res t :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ hres_nonneg t
    linarith [hT_eq T hT]
  refine ⟨hle, ?_⟩
  have hfb_eq : ∀ z : Fin l → ℝ, -(K *ᵥ z) = -(R⁻¹ *ᵥ ((B₀ᵀ * P₀ + S) *ᵥ z)) := fun z ↦ by
    dsimp only [K]; rw [Matrix.crossCAREGain_def, Matrix.mulVec_mulVec]
  constructor
  · intro heq t ht
    have hI_lim : Filter.Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, res t) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun T : ℝ ↦
          (∫ t in (0 : ℝ)..T,
            y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t))) -
          (x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T))) Filter.atTop (nhds 0) := by
        simpa only [heq, sub_self] using h_rhs_lim.sub h_quad_lim
      refine hsub.congr' (Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
      linarith [hT_eq T hT]
    have hI_zero : ∀ T : ℝ, 0 < T → ∫ t in (0 : ℝ)..T, res t = 0 := fun T hT ↦ by
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, res t :=
        intervalIntegral.integral_nonneg hT.le fun t _ ↦ hres_nonneg t
      have hle0 : ∫ t in (0 : ℝ)..T, res t ≤ 0 := by
        refine ge_of_tendsto hI_lim (Filter.eventually_atTop.mpr ⟨T, fun T' hTT' ↦ ?_⟩)
        have hI0T : IntervalIntegrable res volume 0 T :=
          (hres_cont_Ici.mono (by
            rw [Set.uIcc_of_le hT.le]; exact fun _ ht ↦ ht.1)).intervalIntegrable
        have hITT' : IntervalIntegrable res volume T T' :=
          (hres_cont_Ici.mono (by
            rw [Set.uIcc_of_le hTT']; exact fun _ ht ↦ le_trans hT.le ht.1)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hI0T hITT'
        have hnonneg_tail : 0 ≤ ∫ t in T..T', res t :=
          intervalIntegral.integral_nonneg hTT' fun t _ ↦ hres_nonneg t
        linarith
      linarith
    set T := max (t + 1) 1
    have hTpos : 0 < T := by positivity
    have hIcc_sub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ h ↦ h.1
    have hres_cont_T : ContinuousOn res (Set.Icc 0 T) := hres_cont_Ici.mono hIcc_sub
    have hae : res =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hTpos.le
        (Filter.Eventually.of_forall hres_nonneg)
        (hres_cont_T.intervalIntegrable_of_Icc hTpos.le)).mp (hI_zero T hTpos)
    have hIoo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
    have heq_Icc : Set.EqOn res 0 (Set.Icc 0 T) :=
      (Measure.eqOn_open_of_ae_eq hIoo isOpen_Ioo (hres_cont_T.mono Set.Ioo_subset_Icc_self)
        continuousOn_const).of_subset_closure hres_cont_T continuousOn_const
        Set.Ioo_subset_Icc_self (by rw [closure_Ioo hTpos.ne])
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht, le_trans (by linarith) (le_max_left _ _)⟩
    have hvec0 : u t + K *ᵥ y_l t = 0 := hR.mulVec_injective (by
      simpa only [Matrix.mulVec_zero] using
        hR.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa [res] using heq_Icc ht_Icc))
    rw [← hfb_eq]
    exact eq_neg_of_add_eq_zero_left hvec0
  · intro hu
    have hev : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
        y_l t ⬝ᵥ (Q *ᵥ y_l t) + u t ⬝ᵥ (R *ᵥ u t) + 2 * (u t ⬝ᵥ (S *ᵥ y_l t))) =ᶠ[Filter.atTop]
        (fun T : ℝ ↦ x₀ ⬝ᵥ (P₀ *ᵥ x₀) - y_l T ⬝ᵥ (P₀ *ᵥ y_l T)) := by
      refine Filter.eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩
      have hres_int : ∫ t in (0 : ℝ)..T, res t = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..T, res t = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            have ht0 : t ∈ Set.Ici (0 : ℝ) := by rw [Set.uIcc_of_le hT] at ht; exact ht.1
            have hut : u t = -(K *ᵥ y_l t) := by rw [hfb_eq]; exact hu t ht0
            simp [res, hut]
        rw [hcongr, intervalIntegral.integral_zero]
      linarith [hT_eq T hT, hres_int]
    exact tendsto_nhds_unique (h_rhs_lim.congr' hev) h_quad_lim

/-- Concrete `Fin 2` witness verifying that `P₀ = 0` solves `Matrix.IsStabilizingCrossCARE` for
`A₀ = -1, B₀ = 0, R = 1, S = 1, Q = 1` with optimal cross-term feedback
`-Matrix.crossCAREGain B₀ R S P₀ *ᵥ x = -x` giving stage cost `0`, whereas the factor-of-`2`
formula `-R⁻¹ (B₀ᵀ P₀ + 2 S) x = -2 x` (`control_lqr`, L1209) yields strictly higher cost
`‖WithLp.toLp 2 x‖^2 > 0` for `x ≠ 0`. -/
theorem errata_ns_lqr_cross_factor_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let cost : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + 2 * (u ⬝ᵥ (S *ᵥ x))
    Matrix.IsStabilizingCrossCARE A₀ B₀ R S Q P₀ ∧
      (∀ x : Fin 2 → ℝ,
        -(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x) = -x ∧
          cost x (-(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x)) = 0) ∧
      (∀ x : Fin 2 → ℝ,
        let u_typo : Fin 2 → ℝ := -(R⁻¹ *ᵥ ((B₀ᵀ * P₀ + (2 : ℝ) • S) *ᵥ x))
        u_typo = -((2 : ℝ) • x) ∧
          cost x u_typo = ‖WithLp.toLp 2 x‖ ^ 2 ∧
          (x ≠ 0 → cost x (-(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x)) < cost x u_typo)) := by
  intro A₀ B₀ R S Q P₀ cost
  have hcare : Matrix.IsCrossCARE A₀ B₀ R S Q P₀ := by
    rw [Matrix.isCrossCARE_iff]
    exact ⟨Matrix.isSymm_zero, by simp [A₀, B₀, R, S, Q, P₀, Matrix.crossCAREResidual_def]⟩
  have hcl : (Matrix.crossCAREClosedLoop A₀ B₀ R S P₀).IsHurwitzStable := by
    have hlyap : -((Matrix.crossCAREClosedLoop A₀ B₀ R S P₀)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.crossCAREClosedLoop A₀ B₀ R S P₀) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.crossCAREClosedLoop_def, Matrix.crossCAREGain_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, B₀, R, S, P₀] <;> norm_num
    exact Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one
      (hlyap ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2))
  have hopt : ∀ x : Fin 2 → ℝ, -(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x) = -x ∧
      cost x (-(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x)) = 0 := fun x ↦ by
    have hg : -(Matrix.crossCAREGain B₀ R S P₀ *ᵥ x) = -x := by
      simp [B₀, R, S, P₀, Matrix.crossCAREGain_def]
    refine ⟨hg, ?_⟩
    rw [hg]; simp only [cost, Q, R, S, Matrix.one_mulVec, dotProduct_neg, neg_dotProduct, neg_neg]
    ring
  refine ⟨⟨hcare, hcl⟩, hopt, fun x ↦ ?_⟩
  intro u_typo
  have hutypo : u_typo = -((2 : ℝ) • x) := by simp [u_typo, B₀, R, S, P₀, Matrix.smul_mulVec]
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, Real.norm_eq_abs, Fin.sum_univ_two, sq, abs_mul_abs_self]
  have hcost_typo : cost x u_typo = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [hutypo, hnorm]
    simp only [cost, Q, R, S, Matrix.one_mulVec, dotProduct_neg, neg_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨hutypo, hcost_typo, fun hx ↦ ?_⟩
  rw [(hopt x).2, hcost_typo]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))

/-- Genuine `TaylorHoodNSData` witness (`d_v = 2, d_p = 2, M = 0, δ = 1/2 > 0`) verifying that
`P₀ = 1` solves `Matrix.IsStabilizingCrossCARE` with strictly lower stage cost `2/3` and Hurwitz
closed-loop drift `-(1/3) I₂`, whereas the factor-of-`2` formula in `control_lqr` (L1209) yields
stage cost `22/9 > 2/3`. -/
theorem errata_ns_lqr_cross_factor_ns_witness :
    let data : TaylorHoodNSData 2 2 0 :=
      { E := 1, A := 1, F := 0, Fstar := 0, D₁ := -1, D₂ := 1,
        YTilde := 0, UCtrl := 1, δ := (1 / 2 : ℝ) }
    let μ_tilde : Fin 1 → ℝ := augParam Fin.elim0
    let A₀ := data.sdreARed 1 μ_tilde 0
    let B₀ := data.sdreBRed 1 μ_tilde 0
    let R := data.REff; let S := data.UVortRed 1; let Q := data.DVortRed 1
    let x : Fin 2 → ℝ := ![1, 0]
    let u_opt := -(Matrix.crossCAREGain B₀ R S 1 *ᵥ x)
    let u_typo := -(R⁻¹ *ᵥ ((B₀ᵀ * 1 + (2 : ℝ) • S) *ᵥ x))
    0 < data.δ ∧ R.PosDef ∧ Matrix.IsStabilizingCrossCARE A₀ B₀ R S Q 1 ∧
      u_opt = ![-(2 / 3 : ℝ), 0] ∧ u_typo = ![-(14 / 9 : ℝ), 0] ∧
      x ⬝ᵥ (Q *ᵥ x) + u_opt ⬝ᵥ (R *ᵥ u_opt) + 2 * (u_opt ⬝ᵥ (S *ᵥ x)) = (2 / 3 : ℝ) ∧
      x ⬝ᵥ (Q *ᵥ x) + u_typo ⬝ᵥ (R *ᵥ u_typo) + 2 * (u_typo ⬝ᵥ (S *ᵥ x)) = (22 / 9 : ℝ) := by
  intro data μ_tilde A₀ B₀ R S Q x u_opt u_typo
  have hδ : 0 < data.δ := by norm_num [data]
  have hR : R.PosDef := data.posDef_R_eff hδ
  have hA₀ : A₀ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, data, TaylorHoodNSData.sdreA_red_def, TaylorHoodNSData.E_red_def,
        TaylorHoodNSData.A_red_def, TaylorHoodNSData.C_red_def, TaylorHoodNSData.C_mu_def,
        TaylorHoodNSData.F_red_def]
  have hB₀ : B₀ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₀, data, TaylorHoodNSData.sdreB_red_def, TaylorHoodNSData.E_red_def,
        TaylorHoodNSData.B_red_def, TaylorHoodNSData.B_mu_def]
  have hQ : Q = (4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, data, TaylorHoodNSData.D_vort_red_def, TaylorHoodNSData.D_vort_def,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS : S = (4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, data, TaylorHoodNSData.U_vort_red_def, TaylorHoodNSData.D_vort_def,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_eq : R = (9 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, data, TaylorHoodNSData.R_eff_def, TaylorHoodNSData.D_vort_def,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_inv : R⁻¹ = (2 / 9 : ℝ) • 1 := by
    rw [hR_eq]
    have hsm : ((9 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ((2 / 9 : ℝ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num
    exact Matrix.inv_eq_right_inv hsm
  have hres0 : Matrix.crossCAREResidual A₀ B₀ R⁻¹ S Q 1 = 0 := by
    rw [Matrix.crossCAREResidual_def, hA₀, hB₀, hQ, hS, hR_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hcl_eq : Matrix.crossCAREClosedLoop A₀ B₀ R S 1 = -(1 / 3 : ℝ) • 1 := by
    rw [Matrix.crossCAREClosedLoop_def, Matrix.crossCAREGain_def, hA₀, hB₀, hS, hR_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hcl : (Matrix.crossCAREClosedLoop A₀ B₀ R S 1).IsHurwitzStable := by
    have hlyap : -((Matrix.crossCAREClosedLoop A₀ B₀ R S 1)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.crossCAREClosedLoop A₀ B₀ R S 1) =
        (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hcl_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    exact Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one
      (hlyap ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2 / 3))
  have huopt : u_opt = ![-(2 / 3 : ℝ), 0] := by
    dsimp only [u_opt]; rw [Matrix.crossCAREGain_def, hB₀, hS, hR_inv]
    ext i; fin_cases i <;> simp [x, Matrix.mulVec, dotProduct]; norm_num
  have hutypo : u_typo = ![-(14 / 9 : ℝ), 0] := by
    dsimp only [u_typo]; rw [hB₀, hS, hR_inv]
    ext i; fin_cases i <;> simp [x, Matrix.mulVec, dotProduct]; norm_num
  have hc_opt : x ⬝ᵥ (Q *ᵥ x) + u_opt ⬝ᵥ (R *ᵥ u_opt) + 2 * (u_opt ⬝ᵥ (S *ᵥ x)) = (2 / 3 : ℝ) := by
    rw [huopt, hQ, hR_eq, hS]; simp [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  have hc_typo :
      x ⬝ᵥ (Q *ᵥ x) + u_typo ⬝ᵥ (R *ᵥ u_typo) + 2 * (u_typo ⬝ᵥ (S *ᵥ x)) = (22 / 9 : ℝ) := by
    rw [hutypo, hQ, hR_eq, hS]; simp [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  exact ⟨hδ, hR, ⟨⟨Matrix.isSymm_one, hres0⟩, hcl⟩, huopt, hutypo, hc_opt, hc_typo⟩

end VorticityAndLQR

end Papers.arxiv_2311_16332
