module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14074.DiscreteCahnHilliard
public import Papers.arxiv_2304_14074.NonlinearPararealDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete `H⁻¹` Energy Bounds and First-Order LTE Analysis for `NPA-I` and `NPA-II`

Formalization of uniform-in-`(ΔT, J)` energy stability of the nonlinear Eyre fine solver,
first-order displacement bounds for the linearized coarse propagators, and repaired first-order
local truncation error (LTE) difference estimates for `NPA-I` and `NPA-II` from Section 3 of
Gobinda Garai and Bankim C. Mandal, "Linear and Nonlinear Parareal Methods for the Cahn-Hilliard
Equation" (`arXiv:2304.14074v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.nonlinApprox1Step_zero`,
  `Papers.arxiv_2304_14074.nonlinApprox1FineOp_zero`,
  `Papers.arxiv_2304_14074.npaIFineOp_norm_le`,
  `Papers.arxiv_2304_14074.npaIFineOp_sub_npaICoarseOp_norm_le`,
  `Papers.arxiv_2304_14074.npaIIFineOp_sub_npaIICoarseOp_norm_le`,
  `Papers.arxiv_2304_14074.npaIIFineOp_sub_npaIICoarseOpLit_norm_le`: origin fixed point and
  fixed-`ΔT` linear growth bounds.
* `Papers.arxiv_2304_14074.nonlinApprox1FineOp_energy_bound`: uniform-in-`(ΔT, J)` `L²` growth
  bound via the discrete `H⁻¹` energy inequality when `0 < ΔT ≤ h² / 8`.
* `Papers.arxiv_2304_14074.npaICoarseOp_sub_self_le`,
  `Papers.arxiv_2304_14074.npaIICoarseOp_sub_self_le`,
  `Papers.arxiv_2304_14074.npaI_lte_order_one`,
  `Papers.arxiv_2304_14074.npaII_lte_order_one`: repaired uniform `O(ΔT)` LTE difference
  bounds (Lemma 3.14, `Parareal_for_CH.tex:430–446`; Lemma 3.19, `Parareal_for_CH.tex:533–540`).

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, Section 3, `Parareal_for_CH.tex:430–540`):
  * Lemma 3.14 (`Parareal_for_CH.tex:430–446`): `npaI_lte_order_one`
  * Lemma 3.19 (`Parareal_for_CH.tex:533–540`): `npaII_lte_order_one`

## Formalization Notes

* Lemma 3.14 (`Parareal_for_CH.tex:430–435`) and Lemma 3.19 (`Parareal_for_CH.tex:533–538`)
  assert an `O(ΔT²)` local truncation error difference for `F - G` with the linearized coarse
  propagators `P_1` and `P_3^m`; this module proves the corrected uniform `O(ΔT)` bounds
  (`npaI_lte_order_one`, `npaII_lte_order_one`), while the quadratic refutations appear in
  `Papers.arxiv_2304_14074.NonlinearPararealCounterexamples`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2304_14074

section EnergyAndLTE

/-- Fixed point at the origin: `nonlinApprox1Step Nx h Δt ε 0 = 0`. -/
theorem nonlinApprox1Step_zero (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt) (hε : 0 < ε) :
    nonlinApprox1Step Nx h Δt ε 0 = 0 := by
  symm; refine eq_nonlinApprox1Step_of_eq Nx hh hΔt hε ?_
  have hcube : entryCube (0 : EuclideanSpace ℝ (Fin (Nx - 2))) = 0 := by
    apply WithLp.ofLp_injective 2; ext j; simp [entryCube_apply]
  simp [hcube]

/-- Fixed point at the origin for the multi-step fine propagator `nonlinApprox1FineOp`
(`1 ≤ J`). -/
theorem nonlinApprox1FineOp_zero (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) : nonlinApprox1FineOp Nx h ΔT ε J 0 = 0 := by
  rw [nonlinApprox1FineOp_def]
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hstep0 : nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε 0 = 0 :=
    nonlinApprox1Step_zero Nx hh (div_pos hΔT hJpos) hε
  suffices ∀ r : ℕ, (nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε)^[r] 0 = 0 from this J
  intro r
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, hstep0]

/-- Global fixed-`ΔT` linear growth bound `‖npaIFineOp u‖ ≤ K * ‖u‖` (`1 ≤ J`). -/
theorem npaIFineOp_norm_le (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ K ≥ 0, ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)), ‖npaIFineOp Nx h ΔT ε J u‖ ≤ K * ‖u‖ := by
  obtain ⟨K, hK_nn, hK⟩ := nonlinApprox1FineOp_lipschitz Nx hh hΔT hε hJ
  exact ⟨K, hK_nn, fun u ↦ by
    rw [npaIFineOp_def]; simpa [nonlinApprox1FineOp_zero Nx hh hΔT hε hJ] using hK u 0⟩

/-- Global fixed-`ΔT` relative growth bound `‖npaIFineOp u - npaICoarseOp u‖ ≤ γ * ‖u‖`
(`1 ≤ J`). -/
theorem npaIFineOp_sub_npaICoarseOp_norm_le (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ γ ≥ 0, ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIFineOp Nx h ΔT ε J u - npaICoarseOp Nx h ΔT ε u‖ ≤ γ * ‖u‖ := by
  obtain ⟨K, _, hK⟩ := npaIFineOp_norm_le Nx hh hΔT hε hJ
  refine ⟨K + 1, by positivity, fun u ↦ ?_⟩
  linarith [norm_sub_le (npaIFineOp Nx h ΔT ε J u) (npaICoarseOp Nx h ΔT ε u),
    hK u, npaIGrowth Nx hh hΔT hε u]

/-- Global fixed-`ΔT` relative growth bound `‖npaIIFineOp u - npaIICoarseOp u‖ ≤ γ * ‖u‖`
(`1 ≤ J`). -/
theorem npaIIFineOp_sub_npaIICoarseOp_norm_le (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ∃ γ ≥ 0, ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIIFineOp Nx h ΔT ε J u - npaIICoarseOp Nx h ΔT ε m u‖ ≤ γ * ‖u‖ := by
  obtain ⟨K, _, hK⟩ := npaIFineOp_norm_le Nx hh hΔT hε hJ
  refine ⟨K + 1, by positivity, fun u ↦ ?_⟩
  have hFu : ‖npaIIFineOp Nx h ΔT ε J u‖ ≤ K * ‖u‖ := by
    simpa [npaIIFineOp_def, npaIFineOp_def] using hK u
  linarith [norm_sub_le (npaIIFineOp Nx h ΔT ε J u) (npaIICoarseOp Nx h ΔT ε m u),
    hFu, npaIIGrowth Nx hh hΔT hε m u]

/-- Global fixed-`ΔT` relative growth bound for the literal `NPA-II` coarse operator
(`1 ≤ J`). -/
theorem npaIIFineOp_sub_npaIICoarseOpLit_norm_le (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0)
    (hΔT : 0 < ΔT) (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (m : ℕ) :
    ∃ γ ≥ 0, ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIIFineOp Nx h ΔT ε J u - npaIICoarseOpLit Nx h ΔT m u‖ ≤ γ * ‖u‖ := by
  obtain ⟨K, _, hK⟩ := npaIFineOp_norm_le Nx hh hΔT hε hJ
  refine ⟨K + 1, by positivity, fun u ↦ ?_⟩
  have hFu : ‖npaIIFineOp Nx h ΔT ε J u‖ ≤ K * ‖u‖ := by
    simpa [npaIIFineOp_def, npaIFineOp_def] using hK u
  linarith [norm_sub_le (npaIIFineOp Nx h ΔT ε J u) (npaIICoarseOpLit Nx h ΔT m u),
    hFu, npaIIGrowthLit Nx hh hΔT m u]

/-- Cubic norm bound `‖entryCube w‖ ≤ ‖w‖ ^ 3` in Euclidean space. -/
theorem norm_entryCube_le {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖entryCube w‖ ≤ ‖w‖ ^ 3 := by
  have hsq : ‖entryCube w‖ ^ 2 ≤ (‖w‖ ^ 3) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum :
        ∑ j : Fin m, ‖entryCube w j‖ ^ 2 ≤ ∑ j : Fin m, (w j) ^ 2 * (‖w‖ ^ 2) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [entryCube_apply, Real.norm_eq_abs, sq_abs]
      have hj_le : (w j) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ j)
      calc ((w j) ^ 3) ^ 2 = (w j) ^ 2 * ((w j) ^ 2) ^ 2 := by ring
        _ ≤ (w j) ^ 2 * (‖w‖ ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hj_le 2) (sq_nonneg _)
    calc ∑ j : Fin m, ‖entryCube w j‖ ^ 2 ≤ ∑ j : Fin m, (w j) ^ 2 * (‖w‖ ^ 2) ^ 2 := hsum
      _ = (∑ j : Fin m, (w j) ^ 2) * (‖w‖ ^ 2) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ‖w‖ ^ 2 * (‖w‖ ^ 2) ^ 2 := by
          congr 1; rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
      _ = (‖w‖ ^ 3) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (w : EuclideanSpace ℝ (Fin m)) : 0 ≤ ⟪A.toEuclideanLin w, w⟫ := by
  have hdot : ⟪A.toEuclideanLin w, w⟫ = star w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply', conj_trivial,
      star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hdot]; exact hA.dotProduct_mulVec_nonneg w.ofLp

private lemma hinv_energy_lower (Nx : ℕ) {h : ℝ} (hh : h ≠ 0)
    (w : EuclideanSpace ℝ (Fin (Nx - 2))) :
    (h ^ 2 / 4) * ‖w‖ ^ 2 ≤ ⟪(Matrix.dirichletLaplacian1D (Nx - 2) h)⁻¹.toEuclideanLin w, w⟫ := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let Q := Matrix.dstOneMatrix (Nx - 2)
  let μ : Fin (Nx - 2) → ℝ := fun p ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) p
  have hμ_ne : ∀ p, μ p ≠ 0 := fun p ↦
    mul_ne_zero (by positivity) (Matrix.poissonTridiagEig_pos (Nx - 2) p).ne'
  have hLinv_diag : L⁻¹ = Q * Matrix.diagonal (fun p ↦ (μ p)⁻¹) * Q := by
    apply Matrix.inv_eq_right_inv
    change Matrix.dirichletLaplacian1D (Nx - 2) h * (Q * Matrix.diagonal (fun p ↦ (μ p)⁻¹) * Q) = 1
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal (Nx - 2) h]
    calc (Q * Matrix.diagonal μ * Q) * (Q * Matrix.diagonal (fun p ↦ (μ p)⁻¹) * Q)
        = Q * (Matrix.diagonal μ * ((Q * Q) * Matrix.diagonal (fun p ↦ (μ p)⁻¹))) * Q := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal μ * Matrix.diagonal (fun p ↦ (μ p)⁻¹)) * Q := by
          rw [Matrix.dstOneMatrix_mul_self, Matrix.one_mul]
      _ = Q * (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) * Q := by
          rw [Matrix.diagonal_mul_diagonal]; congr 2; ext p q
          by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq, hμ_ne]
      _ = 1 := by rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
  have hQs : Qᴴ = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_dstOneMatrix _).eq]
  let z := Q.toEuclideanLin w
  have h_inner : ⟪L⁻¹.toEuclideanLin w, w⟫ = ∑ p : Fin (Nx - 2), ‖z p‖ ^ 2 * (μ p)⁻¹ := by
    rw [show L⁻¹ = Qᴴ * Matrix.diagonal (fun p ↦ (μ p)⁻¹) * Q by rw [hQs, hLinv_diag],
      real_inner_comm, ← Matrix.inner_toEuclideanLin_toEuclideanLin, real_inner_comm]
    simpa [z, RCLike.re_to_real] using
      (Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (fun p ↦ (μ p)⁻¹) z)
  have hz_norm : ∑ p : Fin (Nx - 2), ‖z p‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Q 1 w
    rw [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      show Qᴴ * Q = (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) by
        rw [hQs, Matrix.dstOneMatrix_mul_self],
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at h1
    simpa [z] using h1
  have hinv_ge : ∀ p : Fin (Nx - 2), h ^ 2 / 4 ≤ (μ p)⁻¹ := fun p ↦ by
    have hμp : 0 < μ p := mul_pos (by positivity) (Matrix.poissonTridiagEig_pos (Nx - 2) p)
    have hμ_le : μ p ≤ 4 / h ^ 2 := by
      rw [show μ p = (1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) p from rfl,
        Matrix.poissonTridiagEig_def]
      calc (1 / h ^ 2) * (4 * Real.sin (((p.1 + 1 : ℝ) * Real.pi) /
            (2 * ((Nx - 2 : ℕ) + 1))) ^ 2)
          ≤ (1 / h ^ 2) * 4 := mul_le_mul_of_nonneg_left
            (by linarith [Real.sin_sq_le_one (((p.1 + 1 : ℝ) * Real.pi) /
              (2 * ((Nx - 2 : ℕ) + 1)))]) (by positivity)
        _ = 4 / h ^ 2 := by ring
    rw [show h ^ 2 / 4 = (4 / h ^ 2)⁻¹ by field_simp]
    exact (inv_le_inv₀ (by positivity) hμp).mpr hμ_le
  rw [h_inner, ← hz_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hinv_ge p) (sq_nonneg _))

private lemma nonlinApprox1Step_hinv_step (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (hdt_le : Δt ≤ h ^ 2 / 8) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let v := nonlinApprox1Step Nx h Δt ε u
    ⟪L⁻¹.toEuclideanLin v, v⟫ ≤ Real.exp ((16 / h ^ 2) * Δt) * ⟪L⁻¹.toEuclideanLin u, u⟫ := by
  intro L v
  have hL_pd : L.PosDef := Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL_pd.isUnit
  have hLinv_mul : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L hL_det
  have hspec := nonlinApprox1Step_spec Nx hh hΔt hε u
  change v - u = Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
    Δt • (discreteLaplacian Nx h).toEuclideanLin u -
    (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v at hspec
  have hLinv_D : L⁻¹ * discreteLaplacian Nx h = -1 := by
    rw [discreteLaplacian_def, Matrix.mul_neg, hLinv_mul]
  have hLinv_D2 : L⁻¹ * (discreteLaplacian Nx h ^ 2) = L := by
    rw [discreteLaplacian_def, neg_sq, sq, ← Matrix.mul_assoc, hLinv_mul, Matrix.one_mul]
  have h_lhs : L⁻¹.toEuclideanLin (v - u) =
      -(Δt • entryCube v) + Δt • u - (ε ^ 2 * Δt) • L.toEuclideanLin v := by
    rw [congr_arg L⁻¹.toEuclideanLin hspec]
    apply WithLp.ofLp_injective 2
    simp only [map_sub, map_smul, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
      WithLp.ofLp_neg, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hLinv_D, hLinv_D2,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h_inner_eq : ⟪L⁻¹.toEuclideanLin (v - u), v⟫ =
      -Δt * ⟪entryCube v, v⟫ + Δt * ⟪u, v⟫ - (ε ^ 2 * Δt) * ⟪L.toEuclideanLin v, v⟫ := by
    simp [h_lhs, inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left]
  have hcube_nn : 0 ≤ ⟪entryCube v, v⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, entryCube_apply]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [show (v j) ^ 3 * v j = ((v j) ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hLv_nn := inner_toEuclideanLin_nonneg_of_posSemidef hL_pd.posSemidef v
  have h_diff_le : ⟪L⁻¹.toEuclideanLin (v - u), v⟫ ≤ Δt * ⟪u, v⟫ := by
    rw [h_inner_eq]
    linarith [mul_nonneg hΔt.le hcube_nn, mul_nonneg (by positivity : 0 ≤ ε ^ 2 * Δt) hLv_nn]
  have hLinv_adj : ⟪L⁻¹.toEuclideanLin u, v⟫ = ⟪L⁻¹.toEuclideanLin v, u⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isSymm_dirichletLaplacian1D (Nx - 2) h).inv.eq, real_inner_comm]
  have h_id : 2 * ⟪L⁻¹.toEuclideanLin (v - u), v⟫ =
      ⟪L⁻¹.toEuclideanLin v, v⟫ - ⟪L⁻¹.toEuclideanLin u, u⟫ +
        ⟪L⁻¹.toEuclideanLin (v - u), v - u⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hLinv_adj]; ring
  have h_diff_nn := inner_toEuclideanLin_nonneg_of_posSemidef hL_pd.inv.posSemidef (v - u)
  have h_cs : 2 * ⟪u, v⟫ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [real_inner_le_norm u v, sq_nonneg (‖u‖ - ‖v‖)]
  let c : ℝ := 4 / h ^ 2
  have hc_mul : c * (h ^ 2 / 4) = 1 := by dsimp [c]; field_simp
  have hnorm_u : ‖u‖ ^ 2 ≤ c * ⟪L⁻¹.toEuclideanLin u, u⟫ := by
    calc ‖u‖ ^ 2 = c * ((h ^ 2 / 4) * ‖u‖ ^ 2) := by rw [← mul_assoc, hc_mul, one_mul]
      _ ≤ c * ⟪L⁻¹.toEuclideanLin u, u⟫ :=
          mul_le_mul_of_nonneg_left (hinv_energy_lower Nx hh u) (by positivity)
  have hnorm_v : ‖v‖ ^ 2 ≤ c * ⟪L⁻¹.toEuclideanLin v, v⟫ := by
    calc ‖v‖ ^ 2 = c * ((h ^ 2 / 4) * ‖v‖ ^ 2) := by rw [← mul_assoc, hc_mul, one_mul]
      _ ≤ c * ⟪L⁻¹.toEuclideanLin v, v⟫ :=
          mul_le_mul_of_nonneg_left (hinv_energy_lower Nx hh v) (by positivity)
  have hE_step :
      (1 - c * Δt) * ⟪L⁻¹.toEuclideanLin v, v⟫ ≤ (1 + c * Δt) * ⟪L⁻¹.toEuclideanLin u, u⟫ := by
    have h1 := mul_le_mul_of_nonneg_left h_cs hΔt.le
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hnorm_u hnorm_v) hΔt.le
    linarith [show Δt * (c * ⟪L⁻¹.toEuclideanLin u, u⟫ + c * ⟪L⁻¹.toEuclideanLin v, v⟫) =
      c * Δt * ⟪L⁻¹.toEuclideanLin u, u⟫ + c * Δt * ⟪L⁻¹.toEuclideanLin v, v⟫ by ring]
  have hcΔt_le : c * Δt ≤ 1 / 2 := by
    dsimp [c]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  have h1m_pos : 0 < 1 - c * Δt := by linarith
  have hfrac : (1 + c * Δt) / (1 - c * Δt) ≤ 1 + 4 * c * Δt := by
    rw [div_le_iff₀ h1m_pos]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * c * Δt) (by linarith : 0 ≤ 1 / 2 - c * Δt)]
  have hEu_nn := inner_toEuclideanLin_nonneg_of_posSemidef hL_pd.inv.posSemidef u
  have hexp : 1 + 4 * c * Δt ≤ Real.exp ((16 / h ^ 2) * Δt) := by
    rw [show 4 * c * Δt = (16 / h ^ 2) * Δt by dsimp [c]; ring, add_comm]
    exact Real.add_one_le_exp _
  calc ⟪L⁻¹.toEuclideanLin v, v⟫
      ≤ ((1 + c * Δt) / (1 - c * Δt)) * ⟪L⁻¹.toEuclideanLin u, u⟫ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h1m_pos, mul_comm]; exact hE_step
    _ ≤ (1 + 4 * c * Δt) * ⟪L⁻¹.toEuclideanLin u, u⟫ := mul_le_mul_of_nonneg_right hfrac hEu_nn
    _ ≤ Real.exp ((16 / h ^ 2) * Δt) * ⟪L⁻¹.toEuclideanLin u, u⟫ :=
        mul_le_mul_of_nonneg_right hexp hEu_nn

/-- Uniform-in-`(ΔT, J)` `L²` growth bound for intermediate steps of `nonlinApprox1FineOp`
when `0 < ΔT ≤ h² / 8`. -/
theorem nonlinApprox1FineOp_energy_bound (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) :
    ∃ K ≥ 1, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J → ∀ r ≤ J,
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖(nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε)^[r] u‖ ≤ K * ‖u‖ := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let K₀ : ℝ := Real.sqrt ((4 / h ^ 2) * Real.exp 2 * ‖L⁻¹‖)
  refine ⟨max K₀ 1, le_max_right _ _, fun {ΔT} hΔT hΔT_le {J} hJ r hr u ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  let dt : ℝ := ΔT / (J : ℝ)
  have hdt_pos : 0 < dt := div_pos hΔT hJ_pos
  have hdt_le : dt ≤ h ^ 2 / 8 := by
    have h1J : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    exact (div_le_div_of_nonneg_left hΔT.le one_pos h1J).trans_eq (div_one ΔT) |>.trans hΔT_le
  have hiter : ∀ s : ℕ, ⟪L⁻¹.toEuclideanLin ((nonlinApprox1Step Nx h dt ε)^[s] u),
        (nonlinApprox1Step Nx h dt ε)^[s] u⟫ ≤
      Real.exp ((16 / h ^ 2) * ((s : ℝ) * dt)) * ⟪L⁻¹.toEuclideanLin u, u⟫ := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      have hstep := nonlinApprox1Step_hinv_step Nx hh hdt_pos hε hdt_le
        ((nonlinApprox1Step Nx h dt ε)^[s] u)
      dsimp only [L] at hstep
      have hexp_eq : Real.exp ((16 / h ^ 2) * dt) * Real.exp ((16 / h ^ 2) * ((s : ℝ) * dt)) =
          Real.exp ((16 / h ^ 2) * (((s + 1 : ℕ) : ℝ) * dt)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
        (le_of_eq (by rw [← mul_assoc, hexp_eq])))
  have hr_exp : (16 / h ^ 2) * ((r : ℝ) * dt) ≤ 2 := by
    have hrJ : (r : ℝ) ≤ (J : ℝ) := by exact_mod_cast hr
    have hr_dt : (r : ℝ) * dt ≤ ΔT :=
      (mul_le_mul_of_nonneg_right hrJ hdt_pos.le).trans_eq (mul_div_cancel₀ ΔT hJ_pos.ne')
    calc (16 / h ^ 2) * ((r : ℝ) * dt) ≤ (16 / h ^ 2) * ΔT :=
          mul_le_mul_of_nonneg_left hr_dt (by positivity)
      _ ≤ (16 / h ^ 2) * (h ^ 2 / 8) := mul_le_mul_of_nonneg_left hΔT_le (by positivity)
      _ = 2 := by field_simp; norm_num
  have hEu_ub : ⟪L⁻¹.toEuclideanLin u, u⟫ ≤ ‖L⁻¹‖ * ‖u‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mulVec L⁻¹ u) (norm_nonneg u)).trans_eq
        (by ring)
  have hEu_nn := inner_toEuclideanLin_nonneg_of_posSemidef
    (Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh).inv.posSemidef u
  have hlow := hinv_energy_lower Nx hh ((nonlinApprox1Step Nx h dt ε)^[r] u)
  have hsq : ‖(nonlinApprox1Step Nx h dt ε)^[r] u‖ ^ 2 ≤ (K₀ * ‖u‖) ^ 2 := by
    have hc_mul : (4 / h ^ 2) * (h ^ 2 / 4) = 1 := by field_simp
    calc ‖(nonlinApprox1Step Nx h dt ε)^[r] u‖ ^ 2
        = (4 / h ^ 2) * ((h ^ 2 / 4) * ‖(nonlinApprox1Step Nx h dt ε)^[r] u‖ ^ 2) := by
          rw [← mul_assoc, hc_mul, one_mul]
      _ ≤ (4 / h ^ 2) * ⟪L⁻¹.toEuclideanLin ((nonlinApprox1Step Nx h dt ε)^[r] u),
            (nonlinApprox1Step Nx h dt ε)^[r] u⟫ := mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ (4 / h ^ 2) * (Real.exp ((16 / h ^ 2) * ((r : ℝ) * dt)) * ⟪L⁻¹.toEuclideanLin u, u⟫) :=
          mul_le_mul_of_nonneg_left (hiter r) (by positivity)
      _ ≤ (4 / h ^ 2) * (Real.exp 2 * (‖L⁻¹‖ * ‖u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.exp_le_exp.mpr hr_exp) hEu_ub hEu_nn (Real.exp_pos 2).le)
            (by positivity)
      _ = (K₀ * ‖u‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))

private lemma neg_laplacianEig_le (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) :
    -laplacianEig Nx h p ≤ 4 / h ^ 2 := by
  rw [laplacianEig_def]
  have hcos := Real.neg_one_le_cos (((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1))
  calc -((2 / h ^ 2) * (Real.cos (((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) - 1))
      = (2 / h ^ 2) * (1 - Real.cos (((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1))) := by ring
    _ ≤ (2 / h ^ 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 4 / h ^ 2 := by ring

private lemma coarseAmplification_pow_sub_self_le (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0)
    (hΔT : 0 ≤ ΔT) (i m : ℕ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖((coarseAmplification Nx h ΔT ε i) ^ m).toEuclideanLin u - u‖ ≤
      (m : ℝ) * ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) * ‖u‖ := by
  let Q := Matrix.dstOneMatrix (Nx - 2)
  have hpow : (coarseAmplification Nx h ΔT ε i) ^ m - 1 =
      Q * Matrix.diagonal (fun p ↦ (gFun ΔT ε i (-laplacianEig Nx h p)) ^ m - 1) * Q := by
    have hP := coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT ε i
    have hpow_diag : ∀ r : ℕ, (coarseAmplification Nx h ΔT ε i) ^ r =
        Q * Matrix.diagonal (fun p ↦ (gFun ΔT ε i (-laplacianEig Nx h p)) ^ r) * Q := fun r ↦ by
      induction r with
      | zero =>
        simp only [pow_zero]; rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
      | succ r ih =>
        rw [pow_succ, ih, hP]
        have hQQ := Matrix.dstOneMatrix_mul_self (Nx - 2)
        have hassoc : ∀ D₁ D₂ : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ,
            (Q * D₁ * Q) * (Q * D₂ * Q) = Q * (D₁ * D₂) * Q := fun D₁ D₂ ↦ by
          calc (Q * D₁ * Q) * (Q * D₂ * Q) = Q * (D₁ * ((Q * Q) * D₂)) * Q := by
                simp only [Matrix.mul_assoc]
            _ = Q * (D₁ * D₂) * Q := by rw [hQQ, Matrix.one_mul]
        rw [hassoc, Matrix.diagonal_mul_diagonal]
        congr 3
    rw [hpow_diag m]
    conv_lhs =>
      rhs
      rw [show (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) =
        Q * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Q by
        rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hnorm_mat : ‖(coarseAmplification Nx h ΔT ε i) ^ m - 1‖ ≤
      (m : ℝ) * ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) := by
    rw [hpow, l2_opNorm_dstOneMatrix_mul_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
    intro p
    let y : ℝ := -laplacianEig Nx h p
    let g : ℝ := gFun ΔT ε i y
    have hy0 : 0 < y := neg_pos.mpr (laplacianEig_neg Nx hh p)
    have hy_le : y ≤ 4 / h ^ 2 := neg_laplacianEig_le Nx h p
    have hg0 : 0 < g := gFun_pos hΔT ε i hy0.le
    have hden_ge : 1 ≤ 1 + (i : ℝ) * ΔT * y + ΔT * y ^ 2 * ε ^ 2 := by
      have : 0 ≤ (i : ℝ) * ΔT * y := by positivity
      have : 0 ≤ ΔT * y ^ 2 * ε ^ 2 := by positivity
      linarith
    have hg1 : g ≤ 1 := by
      dsimp [g]; rw [gFun_def, div_le_one (by positivity)]
      linarith [show 0 ≤ ΔT * y ^ 2 * ε ^ 2 by positivity]
    have h1mg : 1 - g ≤ ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) := by
      rw [show 1 - g = (ΔT * y ^ 2 * ε ^ 2) / (1 + (i : ℝ) * ΔT * y + ΔT * y ^ 2 * ε ^ 2) by
        dsimp [g]; rw [gFun_def, one_sub_div (by linarith)]; ring]
      calc (ΔT * y ^ 2 * ε ^ 2) / (1 + (i : ℝ) * ΔT * y + ΔT * y ^ 2 * ε ^ 2)
          ≤ ΔT * y ^ 2 * ε ^ 2 := div_le_self (by positivity) hden_ge
        _ ≤ ΔT * (4 / h ^ 2) ^ 2 * ε ^ 2 := by gcongr
        _ = ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) := by ring
    have hpow_diff : ∀ r : ℕ, 1 - g ^ r ≤ (r : ℝ) * (1 - g) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', show 1 - g * g ^ r = (1 - g) + g * (1 - g ^ r) by ring]
        have hmul := mul_le_mul hg1 ih (sub_nonneg.mpr (pow_le_one₀ hg0.le hg1)) zero_le_one
        push_cast; linarith
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hg0.le hg1)), neg_sub]
    exact (hpow_diff m).trans
      ((mul_le_mul_of_nonneg_left h1mg (Nat.cast_nonneg m)).trans_eq (by ring))
  rw [show ((coarseAmplification Nx h ΔT ε i) ^ m).toEuclideanLin u - u =
    ((coarseAmplification Nx h ΔT ε i) ^ m - 1).toEuclideanLin u by simp]
  exact (Matrix.l2_opNorm_mulVec ((coarseAmplification Nx h ΔT ε i) ^ m - 1) u).trans
    (mul_le_mul_of_nonneg_right hnorm_mat (norm_nonneg u))

/-- First-order displacement bound `‖npaICoarseOp u - u‖ ≤ ΔT * (ε² (4 / h²)²) * ‖u‖`. -/
theorem npaICoarseOp_sub_self_le (Nx : ℕ) {h ΔT : ℝ} (hh : h ≠ 0) (hΔT : 0 ≤ ΔT) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖npaICoarseOp Nx h ΔT ε u - u‖ ≤ ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) * ‖u‖ := by
  rw [npaICoarseOp_def]; simpa using coarseAmplification_pow_sub_self_le Nx hh hΔT 1 1 u

/-- First-order displacement bound for `npaIICoarseOp`. -/
theorem npaIICoarseOp_sub_self_le (Nx : ℕ) {h ΔT : ℝ} (hh : h ≠ 0) (hΔT : 0 ≤ ΔT) (ε : ℝ)
    (m : ℕ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖npaIICoarseOp Nx h ΔT ε m u - u‖ ≤ (m : ℝ) * ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) * ‖u‖ := by
  rw [npaIICoarseOp_def, coOpNpa2_def]; exact coarseAmplification_pow_sub_self_le Nx hh hΔT 3 m u

/-- Single-step displacement bound `‖nonlinApprox1Step Nx h dt ε w - w‖` under uniform
step bounds `‖w‖, ‖v‖ ≤ K * ‖u‖`. -/
theorem nonlinApprox1Step_sub_self_le (Nx : ℕ) {h dt ε : ℝ} (hh : h ≠ 0) (hdt : 0 < dt)
    (hε : 0 < ε) {K : ℝ} {u w : EuclideanSpace ℝ (Fin (Nx - 2))}
    (hw : ‖w‖ ≤ K * ‖u‖) (hv : ‖nonlinApprox1Step Nx h dt ε w‖ ≤ K * ‖u‖)
    (Dh : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) (hDh : Dh = discreteLaplacian Nx h) :
    ‖nonlinApprox1Step Nx h dt ε w - w‖ ≤
      dt * ((‖Dh‖ * K ^ 3) * ‖u‖ ^ 3 + ((‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K) * ‖u‖) := by
  let v := nonlinApprox1Step Nx h dt ε w
  have hspec := nonlinApprox1Step_spec Nx hh hdt hε w
  rw [← hDh] at hspec
  change v - w = dt • Dh.toEuclideanLin (entryCube v) - dt • Dh.toEuclideanLin w -
    (ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v at hspec
  change ‖v - w‖ ≤ _; rw [hspec]
  have h1 : ‖dt • Dh.toEuclideanLin (entryCube v)‖ ≤ dt * (‖Dh‖ * K ^ 3 * ‖u‖ ^ 3) := by
    rw [norm_smul, Real.norm_of_nonneg hdt.le]
    refine mul_le_mul_of_nonneg_left ?_ hdt.le
    calc ‖Dh.toEuclideanLin (entryCube v)‖ ≤ ‖Dh‖ * ‖entryCube v‖ :=
          Matrix.l2_opNorm_mulVec Dh (entryCube v)
      _ ≤ ‖Dh‖ * ‖v‖ ^ 3 := mul_le_mul_of_nonneg_left (norm_entryCube_le v) (norm_nonneg _)
      _ ≤ ‖Dh‖ * (K * ‖u‖) ^ 3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hv 3) (norm_nonneg _)
      _ = ‖Dh‖ * K ^ 3 * ‖u‖ ^ 3 := by ring
  have h2 : ‖dt • Dh.toEuclideanLin w‖ ≤ dt * (‖Dh‖ * K * ‖u‖) := by
    rw [norm_smul, Real.norm_of_nonneg hdt.le]
    exact mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mulVec Dh w).trans
        (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) |>.trans_eq (by ring)) hdt.le
  have h3 : ‖(ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v‖ ≤ dt * (ε ^ 2 * ‖Dh ^ 2‖ * K * ‖u‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3' := (Matrix.l2_opNorm_mulVec (Dh ^ 2) v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left h3' (by positivity)).trans_eq (by ring)
  have htri : ‖dt • Dh.toEuclideanLin (entryCube v) - dt • Dh.toEuclideanLin w -
      (ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v‖ ≤
      ‖dt • Dh.toEuclideanLin (entryCube v)‖ + ‖dt • Dh.toEuclideanLin w‖ +
        ‖(ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v‖ := by
    calc _ ≤ ‖dt • Dh.toEuclideanLin (entryCube v) - dt • Dh.toEuclideanLin w‖ +
            ‖(ε ^ 2 * dt) • (Dh ^ 2).toEuclideanLin v‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  linarith

private lemma nonlinApprox1FineOp_sub_self_le (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) :
    ∃ C₃ ≥ 0, ∃ C₁ ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖nonlinApprox1FineOp Nx h ΔT ε J u - u‖ ≤ ΔT * (C₃ * ‖u‖ ^ 3 + C₁ * ‖u‖) := by
  obtain ⟨K, _, hK⟩ := nonlinApprox1FineOp_energy_bound Nx hh hε
  let Dh := discreteLaplacian Nx h
  let C₃ : ℝ := ‖Dh‖ * K ^ 3
  let C₁ : ℝ := (‖Dh‖ + ε ^ 2 * ‖Dh ^ 2‖) * K
  refine ⟨C₃, by positivity, C₁, by positivity, fun {ΔT} hΔT hΔT_le {J} hJ u ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  let dt : ℝ := ΔT / (J : ℝ)
  have hdt_pos : 0 < dt := div_pos hΔT hJ_pos
  let f := nonlinApprox1Step Nx h dt ε
  have htel : ∀ s : ℕ, f^[s] u - u = ∑ r ∈ Finset.range s, (f^[r + 1] u - f^[r] u) := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply']; abel
  rw [nonlinApprox1FineOp_def]
  change ‖f^[J] u - u‖ ≤ _; rw [htel J]
  calc ‖∑ r ∈ Finset.range J, (f^[r + 1] u - f^[r] u)‖
      ≤ ∑ r ∈ Finset.range J, ‖f^[r + 1] u - f^[r] u‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range J, dt * (C₃ * ‖u‖ ^ 3 + C₁ * ‖u‖) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hlt := Finset.mem_range.mp hr
        have hv : ‖f (f^[r] u)‖ ≤ K * ‖u‖ := by
          have h1 := hK hΔT hΔT_le hJ (r + 1) hlt u
          rwa [Function.iterate_succ_apply'] at h1
        rw [Function.iterate_succ_apply']
        exact nonlinApprox1Step_sub_self_le Nx hh hdt_pos hε
          (hK hΔT hΔT_le hJ r hlt.le u) hv Dh rfl
    _ = ((J : ℝ) * dt) * (C₃ * ‖u‖ ^ 3 + C₁ * ‖u‖) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = ΔT * (C₃ * ‖u‖ ^ 3 + C₁ * ‖u‖) := by
        dsimp [dt]; rw [mul_div_cancel₀ _ hJ_pos.ne']

private lemma lte_order_one_of_coarse (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) (Cg : ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2)))
    (hG : ∀ {ΔT : ℝ}, 0 ≤ ΔT → ∀ u, ‖G ΔT u - u‖ ≤ Cg * ΔT * ‖u‖) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖nonlinApprox1FineOp Nx h ΔT ε J u - G ΔT u‖ ≤ C * ΔT * (‖u‖ ^ 3 + ‖u‖) := by
  obtain ⟨C₃, hC3_nn, C₁, _, hF⟩ := nonlinApprox1FineOp_sub_self_le Nx hh hε
  let C := max C₃ (C₁ + Cg)
  refine ⟨C, le_trans hC3_nn (le_max_left _ _), fun {ΔT} hΔT hΔT_le {J} hJ u ↦ ?_⟩
  have h1 := hF hΔT hΔT_le hJ u
  have h2 := hG hΔT.le u
  have htri : ‖nonlinApprox1FineOp Nx h ΔT ε J u - G ΔT u‖ ≤
      ‖nonlinApprox1FineOp Nx h ΔT ε J u - u‖ + ‖G ΔT u - u‖ := by
    calc ‖nonlinApprox1FineOp Nx h ΔT ε J u - G ΔT u‖
        = ‖(nonlinApprox1FineOp Nx h ΔT ε J u - u) - (G ΔT u - u)‖ := by congr 1; abel
      _ ≤ ‖nonlinApprox1FineOp Nx h ΔT ε J u - u‖ + ‖G ΔT u - u‖ := norm_sub_le _ _
  calc ‖nonlinApprox1FineOp Nx h ΔT ε J u - G ΔT u‖
      ≤ ΔT * (C₃ * ‖u‖ ^ 3 + (C₁ + Cg) * ‖u‖) := by linarith
    _ ≤ ΔT * (C * ‖u‖ ^ 3 + C * ‖u‖) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg u) 3))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))) hΔT.le
    _ = C * ΔT * (‖u‖ ^ 3 + ‖u‖) := by ring

/-- Repaired first-order LTE difference bound for `NPA-I`: for `0 < ΔT ≤ h² / 8` and `1 ≤ J`,
`‖npaIFineOp u - npaICoarseOp u‖ ≤ C * ΔT * (‖u‖³ + ‖u‖)`, with `C` independent of `ΔT`
and `J`. -/
theorem npaI_lte_order_one (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖npaIFineOp Nx h ΔT ε J u - npaICoarseOp Nx h ΔT ε u‖ ≤ C * ΔT * (‖u‖ ^ 3 + ‖u‖) := by
  simp_rw [npaIFineOp_def]
  refine lte_order_one_of_coarse Nx hh hε (ε ^ 2 * (4 / h ^ 2) ^ 2)
    (fun ΔT u ↦ npaICoarseOp Nx h ΔT ε u) fun {ΔT} hΔT u ↦ ?_
  calc ‖npaICoarseOp Nx h ΔT ε u - u‖ ≤ ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) * ‖u‖ :=
        npaICoarseOp_sub_self_le Nx hh hΔT ε u
    _ = (ε ^ 2 * (4 / h ^ 2) ^ 2) * ΔT * ‖u‖ := by ring

/-- Repaired first-order LTE difference bound for `NPA-II` against `npaIICoarseOp`. -/
theorem npaII_lte_order_one (Nx : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : 0 < ε) (m : ℕ) :
    ∃ C ≥ 0, ∀ {ΔT : ℝ}, 0 < ΔT → ΔT ≤ h ^ 2 / 8 → ∀ {J : ℕ}, 1 ≤ J →
      ∀ u : EuclideanSpace ℝ (Fin (Nx - 2)),
        ‖npaIIFineOp Nx h ΔT ε J u - npaIICoarseOp Nx h ΔT ε m u‖ ≤ C * ΔT * (‖u‖ ^ 3 + ‖u‖) := by
  simp_rw [npaIIFineOp_def]
  refine lte_order_one_of_coarse Nx hh hε ((m : ℝ) * (ε ^ 2 * (4 / h ^ 2) ^ 2))
    (fun ΔT u ↦ npaIICoarseOp Nx h ΔT ε m u) fun {ΔT} hΔT u ↦ ?_
  calc ‖npaIICoarseOp Nx h ΔT ε m u - u‖ ≤ (m : ℝ) * ΔT * (ε ^ 2 * (4 / h ^ 2) ^ 2) * ‖u‖ :=
        npaIICoarseOp_sub_self_le Nx hh hΔT ε m u
    _ = ((m : ℝ) * (ε ^ 2 * (4 / h ^ 2) ^ 2)) * ΔT * ‖u‖ := by ring

end EnergyAndLTE

end Papers.arxiv_2304_14074
