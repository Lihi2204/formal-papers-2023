module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.GenericChaining.GaussianChaosTail
import PaperLib.Probability.GenericChaining.MajorizingMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Gaussian Approximate Matrix Multiplication

High-probability spectral-norm Gaussian approximate matrix multiplication bound for a
positive-semidefinite contraction (`0 ≤ D ≤ 1`) via Krahmer–Mendelson–Rauhut Gaussian chaos and
Talagrand's majorizing measures theorem, formalized from `arXiv:2309.02014` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_02014.gaussianApproxMatMulConst`,
  `Papers.arxiv_2309_02014.gaussianApproxMatMulConst_pos`
* `Papers.arxiv_2309_02014.probReal_gaussianApproxMatMul_le`

## Source correspondence

* `proofs_appendix.tex` (`\ifpreprint`-only in Appendix A, disabled
  under `\preprintfalse`): `\label{proposition:appx_mat_mu_sr}` (item 1, Gaussian test matrix) —
  `Papers.arxiv_2309_02014.probReal_gaussianApproxMatMul_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2309_02014

section GaussianApproxMatMul

private lemma isSymm_cfcSqrt {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt A).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private def blockRowMat {p r : ℕ} (w : Fin p → ℝ) : Matrix (Fin r) (Fin r × Fin p) ℝ :=
  Matrix.of fun j q ↦ if j = q.1 then (Real.sqrt r)⁻¹ * w q.2 else 0

private lemma blockRowMat_sub {p r : ℕ} (u v : Fin p → ℝ) :
    blockRowMat (r := r) u - blockRowMat (r := r) v = blockRowMat (r := r) (u - v) := by
  ext j ⟨j', k⟩; simp only [blockRowMat, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> ring

private lemma blockRowMat_mulVec {p r : ℕ} (w : Fin p → ℝ) (ξ : Fin r × Fin p → ℝ) (j : Fin r) :
    (blockRowMat (r := r) w).mulVec ξ j =
      (Real.sqrt r)⁻¹ * ∑ k : Fin p, w k * ξ (j, k) := by
  simp only [blockRowMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ j' : Fin r, ∑ k : Fin p, (if j = j' then (Real.sqrt r)⁻¹ * w k else 0) * ξ (j', k)
      = ∑ j' : Fin r, if j = j' then ∑ k : Fin p, ((Real.sqrt r)⁻¹ * w k) * ξ (j', k) else 0 :=
        Finset.sum_congr rfl fun j' _ ↦ by split_ifs <;> simp
    _ = ∑ k : Fin p, ((Real.sqrt r)⁻¹ * w k) * ξ (j, k) := by simp
    _ = (Real.sqrt r)⁻¹ * ∑ k : Fin p, w k * ξ (j, k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

private lemma matrixFrobNorm_blockRowMat_sq {p r : ℕ} (hr : 0 < r) (w : Fin p → ℝ) :
    Matrix.matrixFrobNorm (blockRowMat (r := r) w) ^ 2 = ∑ k : Fin p, (w k) ^ 2 := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Matrix.matrixFrobNorm_sq]
  calc ∑ j : Fin r, ∑ q : Fin r × Fin p, ‖blockRowMat (r := r) w j q‖ ^ 2
      = ∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin p,
          (if j = j' then ((Real.sqrt r)⁻¹ * w k) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [blockRowMat, Matrix.of_apply, Real.norm_eq_abs, sq_abs]; split_ifs <;> simp
    _ = ∑ _j : Fin r, ∑ k : Fin p, ((Real.sqrt r)⁻¹ * w k) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc ∑ j' : Fin r, ∑ k : Fin p, (if j = j' then ((Real.sqrt r)⁻¹ * w k) ^ 2 else 0)
            = ∑ j' : Fin r, if j = j' then ∑ k : Fin p, ((Real.sqrt r)⁻¹ * w k) ^ 2 else 0 :=
              Finset.sum_congr rfl fun j' _ ↦ by split_ifs <;> simp
          _ = ∑ k : Fin p, ((Real.sqrt r)⁻¹ * w k) ^ 2 := by simp
    _ = (r : ℝ) * ((r : ℝ)⁻¹ * ∑ k : Fin p, (w k) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp_rw [mul_pow, inv_pow, Real.sq_sqrt hr_pos.le, ← Finset.mul_sum]
    _ = ∑ k : Fin p, (w k) ^ 2 := mul_inv_cancel_left₀ hr_pos.ne' _

private lemma l2_opNorm_blockRowMat_le {p r : ℕ} (w : Fin p → ℝ) :
    ‖blockRowMat (r := r) w‖ ≤ (Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 w‖ := by
  have hnn : 0 ≤ (Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 w‖ := by positivity
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x ↦ ?_
  have hsq : ‖(blockRowMat (r := r) w).toEuclideanLin x‖ ^ 2 ≤
      ((Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 w‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (j : Fin r) :
        ‖((blockRowMat (r := r) w).toEuclideanLin x).ofLp j‖ ^ 2 ≤
          ((Real.sqrt r)⁻¹) ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 *
            ∑ k : Fin p, (x.ofLp (j, k)) ^ 2 := by
      change |(blockRowMat (r := r) w).mulVec x.ofLp j| ^ 2 ≤ _
      rw [sq_abs, blockRowMat_mulVec, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      let xj : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun k ↦ x.ofLp (j, k))
      have hcs : |⟪WithLp.toLp 2 w, xj⟫| ≤ ‖WithLp.toLp 2 w‖ * ‖xj‖ := abs_real_inner_le_norm _ _
      have hsq_cs : ⟪WithLp.toLp 2 w, xj⟫ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 * ‖xj‖ ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hinner : ⟪WithLp.toLp 2 w, xj⟫ = ∑ k : Fin p, w k * x.ofLp (j, k) := by
        simp [xj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      have hnorm_xj : ‖xj‖ ^ 2 = ∑ k : Fin p, (x.ofLp (j, k)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [xj, Real.norm_eq_abs, sq_abs]
      rwa [hinner, hnorm_xj] at hsq_cs
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin r, ∑ k : Fin p, (x.ofLp (j, k)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    calc ∑ j : Fin r, ‖((blockRowMat (r := r) w).toEuclideanLin x).ofLp j‖ ^ 2
        ≤ ∑ j : Fin r, ((Real.sqrt r)⁻¹) ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 *
            ∑ k : Fin p, (x.ofLp (j, k)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hrow j
      _ = ((Real.sqrt r)⁻¹) ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 *
            ∑ j : Fin r, ∑ k : Fin p, (x.ofLp (j, k)) ^ 2 := by rw [Finset.mul_sum]
      _ = ((Real.sqrt r)⁻¹ * ‖WithLp.toLp 2 w‖ * ‖x‖) ^ 2 := by rw [← hx_sq]; ring
  change ‖(blockRowMat (r := r) w).toEuclideanLin x‖ ≤ _
  exact le_of_sq_le_sq hsq (mul_nonneg hnn (norm_nonneg x))

private lemma norm_symm_eq_csSup_quadForm {p : ℕ} [NeZero p]
    {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) :
    let T : Set (Fin p → ℝ) := {u | ‖WithLp.toLp 2 u‖ ≤ 1}
    ‖X‖ = sSup ((fun u : Fin p → ℝ ↦ |u ⬝ᵥ X *ᵥ u|) '' T) := by
  intro T
  have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (NeZero.pos p)
  have hXH : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  have hT_ne : T.Nonempty := ⟨0, by simp [T]⟩
  have hquad_le (u : Fin p → ℝ) (hu : u ∈ T) : |u ⬝ᵥ X *ᵥ u| ≤ ‖X‖ := by
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 u) (X.toEuclideanLin (WithLp.toLp 2 u))
    have hinner : |u ⬝ᵥ X *ᵥ u| ≤ ‖WithLp.toLp 2 u‖ * ‖X.toEuclideanLin (WithLp.toLp 2 u)‖ := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, dotProduct_comm (X *ᵥ u) u] using h1
    have hop : ‖X.toEuclideanLin (WithLp.toLp 2 u)‖ ≤ ‖X‖ * ‖WithLp.toLp 2 u‖ := by
      have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).trans
        LinearMap.toContinuousLinearMap X).le_opNorm (WithLp.toLp 2 u)
      rwa [← Matrix.l2_opNorm_def] at h
    have hu1 : ‖WithLp.toLp 2 u‖ ≤ 1 := hu
    calc |u ⬝ᵥ X *ᵥ u| ≤ ‖WithLp.toLp 2 u‖ * (‖X‖ * ‖WithLp.toLp 2 u‖) :=
          hinner.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
      _ ≤ 1 * (‖X‖ * 1) := mul_le_mul hu1 (mul_le_mul_of_nonneg_left hu1 (norm_nonneg X))
          (by positivity) zero_le_one
      _ = ‖X‖ := by ring
  have hbdd : BddAbove ((fun u : Fin p → ℝ ↦ |u ⬝ᵥ X *ᵥ u|) '' T) :=
    ⟨‖X‖, fun _ ⟨u, hu, h⟩ ↦ h ▸ hquad_le u hu⟩
  refine le_antisymm ?_ (csSup_le (hT_ne.image _) fun _ ⟨u, hu, h⟩ ↦ h ▸ hquad_le u hu)
  rw [hXH.l2_opNorm_eq_norm_eigenvalues]
  have hs_nn : 0 ≤ sSup ((fun u : Fin p → ℝ ↦ |u ⬝ᵥ X *ᵥ u|) '' T) := by
    refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg hs_nn).mpr fun i ↦ ?_
  let v := hXH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hXH.eigenvectorBasis.norm_eq_one i
  have hv_eig : X *ᵥ v.ofLp = hXH.eigenvalues i • v.ofLp := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hXH.mulVec_eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv_norm] at hi; simpa using hi
  rw [← show |v.ofLp ⬝ᵥ X *ᵥ v.ofLp| = ‖hXH.eigenvalues i‖ by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, Real.norm_eq_abs]]
  exact le_csSup hbdd ⟨v.ofLp, hv_norm.le, rfl⟩

/-- Universal sample-complexity constant $C_{\mathrm{cnw}} > 0$ for Gaussian approximate matrix
multiplication (`proposition:appx_mat_mu_sr` item 1). -/
def gaussianApproxMatMulConst : ℝ := (400000000000000 : ℝ) ^ 2

/-- Positivity of `gaussianApproxMatMulConst`. -/
lemma gaussianApproxMatMulConst_pos : 0 < gaussianApproxMatMulConst := by
  rw [gaussianApproxMatMulConst]; positivity

/-- **Gaussian Approximate Matrix Multiplication (`proposition:appx_mat_mu_sr`, item 1)**:
for any positive-semidefinite contraction `D : Matrix (Fin p) (Fin p) ℝ` (`0 ≤ D ≤ 1`) with
effective dimension `d_eff = D.trace`, accuracy `0 < η < 1`, and failure probability `0 < δ < 1`,
if `gaussianApproxMatMulConst * (d_eff + Real.log (2 / δ)) / η ^ 2 ≤ r` (`0 < r`), then under
`Ω ~ TauCeti.Probability.stdGaussianMatrix p r`, with probability at least `1 - δ`,
`‖CFC.sqrt D * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * CFC.sqrt D - D‖ ≤ η`. -/
theorem probReal_gaussianApproxMatMul_le {p r : ℕ} (hr : 0 < r)
    {D : Matrix (Fin p) (Fin p) ℝ} (hD_psd : D.PosSemidef) (hD_le1 : D ≤ 1)
    {η δ : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1) (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hr_size : gaussianApproxMatMulConst * (D.trace + Real.log (2 / δ)) / η ^ 2 ≤ (r : ℝ)) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix p r).real {Ω |
      ‖CFC.sqrt D * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * CFC.sqrt D - D‖ ≤
        η} := by
  let μG := TauCeti.Probability.stdGaussianMatrix p r
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have htr : {Ω : Matrix (Fin 0) (Fin r) ℝ |
        ‖CFC.sqrt D * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * CFC.sqrt D - D‖ ≤ η} =
        Set.univ := by
      ext Ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [Subsingleton.elim (CFC.sqrt D * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ *
        CFC.sqrt D - D) 0, norm_zero]
      exact hη_pos.le
    rw [htr, probReal_univ]; linarith
  have _ : NeZero p := ⟨hp.ne'⟩
  have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsqrt_r_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  let R := CFC.sqrt D
  have hR_symm : R.IsSymm := isSymm_cfcSqrt D
  have hR_sq : R * R = D := CFC.sqrt_mul_sqrt_self D hD_psd.nonneg
  have hR_norm_le1 : ‖R‖ ≤ 1 := by
    have hD_norm : ‖D‖ ≤ 1 := by
      rw [norm_symm_eq_csSup_quadForm (Matrix.isHermitian_iff_isSymm.mp hD_psd.isHermitian)]
      refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hnn : 0 ≤ u ⬝ᵥ D *ᵥ u := by
        simpa only [star_trivial] using hD_psd.dotProduct_mulVec_nonneg u
      have h1D : (1 - D).PosSemidef := Matrix.le_iff.mp hD_le1
      have hle : u ⬝ᵥ D *ᵥ u ≤ 1 := by
        have hsub : 0 ≤ u ⬝ᵥ (1 - D) *ᵥ u := by
          simpa only [star_trivial] using h1D.dotProduct_mulVec_nonneg u
        have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := hu
        have hu_dot : u ⬝ᵥ u ≤ 1 := by
          have hsq : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [dotProduct, Real.norm_eq_abs, sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 u), hu_norm]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hsub
        linarith
      change |u ⬝ᵥ D *ᵥ u| ≤ 1
      rwa [abs_of_nonneg hnn]
    have hsq : ‖R‖ ^ 2 = ‖D‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self R,
        Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm.eq, hR_sq]
    nlinarith [norm_nonneg R]
  have hd_eff_nn : 0 ≤ D.trace := by
    rw [hD_psd.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ hD_psd.eigenvalues_nonneg i
  by_cases hD0 : D = 0
  · have hR0 : R = 0 := by simp [R, hD0]
    have htriv : {Ω : Matrix (Fin p) (Fin r) ℝ |
        ‖R * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * R - D‖ ≤ η} = Set.univ := by
      ext Ω; simp [hR0, hD0, hη_pos.le]
    change 1 - δ ≤ μG.real {Ω |
      ‖R * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * R - D‖ ≤ η}
    rw [htriv, probReal_univ]; linarith
  let T : Set (Fin p → ℝ) := {u | ‖WithLp.toLp 2 u‖ ≤ 1}
  have hT_ne : T.Nonempty := ⟨0, by simp [T]⟩
  let φ : (Fin p → ℝ) → Matrix (Fin r) (Fin r × Fin p) ℝ := fun u ↦ blockRowMat (r := r) (R *ᵥ u)
  let 𝒜 : Set (Matrix (Fin r) (Fin r × Fin p) ℝ) := φ '' T
  have h𝒜_ne : 𝒜.Nonempty := hT_ne.image φ
  have hRu_norm_le1 (u : Fin p → ℝ) (hu : u ∈ T) : ‖WithLp.toLp 2 (R *ᵥ u)‖ ≤ 1 := by
    have h := ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin p) (n := Fin p)).trans
      LinearMap.toContinuousLinearMap R).le_opNorm (WithLp.toLp 2 u)
    rw [← Matrix.l2_opNorm_def] at h
    have h1 : ‖WithLp.toLp 2 (R *ᵥ u)‖ ≤ ‖R‖ * ‖WithLp.toLp 2 u‖ := h
    exact h1.trans (mul_le_mul hR_norm_le1 hu (norm_nonneg _) zero_le_one |>.trans_eq (mul_one 1))
  have h𝒜_op_le (A : Matrix (Fin r) (Fin r × Fin p) ℝ) (hA : A ∈ 𝒜) :
      ‖A‖ ≤ (Real.sqrt r)⁻¹ := by
    obtain ⟨u, hu, rfl⟩ := hA
    exact (l2_opNorm_blockRowMat_le (R *ᵥ u)).trans
      (mul_le_of_le_one_right (by positivity) (hRu_norm_le1 u hu))
  have h𝒜_bdd : Bornology.IsBounded 𝒜 := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin r) (Fin r × Fin p) ℝ)]
    exact ⟨(Real.sqrt r)⁻¹, fun A hA ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using h𝒜_op_le A hA⟩
  have hd₂_le : matrixOpRadius 𝒜 ≤ (Real.sqrt r)⁻¹ :=
    (matrixOpRadius_le_iff h𝒜_ne h𝒜_bdd).mpr h𝒜_op_le
  have hdF_le : matrixFrobRadius 𝒜 ≤ 1 := by
    refine (matrixFrobRadius_le_iff h𝒜_ne h𝒜_bdd).mpr fun A ⟨u, hu, hA⟩ ↦ ?_
    subst hA
    have hsq : Matrix.matrixFrobNorm (blockRowMat (r := r) (R *ᵥ u)) ^ 2 ≤ 1 := by
      rw [matrixFrobNorm_blockRowMat_sq hr]
      have hn : ‖WithLp.toLp 2 (R *ᵥ u)‖ ^ 2 = ∑ k : Fin p, (R *ᵥ u) k ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [← hn]; nlinarith [norm_nonneg (WithLp.toLp 2 (R *ᵥ u)), hRu_norm_le1 u hu]
    nlinarith [Matrix.matrixFrobNorm_nonneg (blockRowMat (r := r) (R *ᵥ u))]
  let W : Set (Fin p → ℝ) := (fun u ↦ R *ᵥ u) '' T
  have hW_ne : W.Nonempty := hT_ne.image _
  have hW_bdd : Bornology.IsBounded W := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin p → ℝ)]
    refine ⟨1, fun w ⟨u, hu, hw⟩ ↦ ?_⟩
    subst hw; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun k ↦ (PiLp.norm_apply_le (WithLp.toLp 2 (R *ᵥ u)) k).trans (hRu_norm_le1 u hu)
  have hμ_one : ∀ _ : Fin p, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hγ₂_step1 : gammaFunctional 2 𝒜 matrixOpDist ≤
      (Real.sqrt r)⁻¹ * gammaFunctional 2 W (weightedEuclideanDist (fun _ : Fin p ↦ (1 : ℝ))) := by
    have h𝒜_eq_W : 𝒜 = (blockRowMat (r := r)) '' W := by ext A; simp [𝒜, W, φ]
    rw [h𝒜_eq_W]
    refine gammaFunctional_two_matrixOpDist_image_le (by positivity) (fun x _ y _ ↦ ?_)
      (ennrealGamma_two_weighted_ne_top_of_isBounded hμ_one hW_bdd)
    rw [blockRowMat_sub, weightedEuclideanDist_one, euclideanDist_eq_norm_toLp_sub]
    simpa only [WithLp.toLp_sub] using l2_opNorm_blockRowMat_le (x - y)
  have hsSup_W_le (g : Fin p → ℝ) :
      sSup ((fun w : Fin p → ℝ ↦ ∑ i : Fin p, g i * w i) '' W) ≤
        ‖WithLp.toLp 2 (R *ᵥ g)‖ := by
    refine csSup_le (hW_ne.image _) ?_; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hsym : ∑ i : Fin p, g i * (R *ᵥ u) i = ⟪WithLp.toLp 2 (R *ᵥ g), WithLp.toLp 2 u⟫ := by
      have hd : g ⬝ᵥ (R *ᵥ u) = (R *ᵥ g) ⬝ᵥ u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm.eq]
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        mul_comm ((R *ᵥ g) _)] using hd
    change ∑ i : Fin p, g i * (R *ᵥ u) i ≤ _; rw [hsym]
    exact (le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hu))
  let μp : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ gaussianReal 0 1
  have hint_W_le :
      ∫ g : Fin p → ℝ, sSup ((fun w : Fin p → ℝ ↦ ∑ i : Fin p, g i * w i) '' W)
        ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 (Real.toNNReal 1)) ≤ Real.sqrt D.trace := by
    have hmeas_one : (Measure.pi fun _ : Fin p ↦ gaussianReal 0 (Real.toNNReal 1)) = μp := by
      congr 1; funext _; simp
    have hint_sup := integrable_sSup_weighted_gaussian (fun _ : Fin p ↦ (1 : ℝ)) hW_ne hW_bdd
    rw [hmeas_one] at hint_sup ⊢
    have hint1 : Integrable (fun g : Fin p → ℝ ↦ ‖WithLp.toLp 2 (R *ᵥ g)‖) μp := by
      simpa [Real.rpow_one] using integrable_norm_mulVec_rpow_pi_gaussianReal R (q := 1) le_rfl
    have hint2 : Integrable (fun g : Fin p → ℝ ↦ ‖WithLp.toLp 2 (R *ᵥ g)‖ ^ 2) μp := by
      simpa [Real.rpow_two] using
        integrable_norm_mulVec_rpow_pi_gaussianReal R (q := 2) (by norm_num)
    have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun _ ↦ norm_nonneg _) hint1 hint2
    have htrR : Matrix.matrixFrobNorm R ^ 2 = D.trace := by
      rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hR_symm.eq, hR_sq, RCLike.re_to_real]
    rw [integral_norm_sq_mulVec_pi_gaussianReal, htrR] at hj
    exact (integral_mono hint_sup hint1 hsSup_W_le).trans (Real.le_sqrt_of_sq_le hj)
  have hγ₂_le : gammaFunctional 2 𝒜 matrixOpDist ≤
      200000000 * Real.sqrt D.trace / Real.sqrt r := by
    have hγW := (gammaFunctional_two_le_integral_sSup_weighted hμ_one hW_ne hW_bdd).trans
      (mul_le_mul_of_nonneg_left hint_W_le (by norm_num))
    calc gammaFunctional 2 𝒜 matrixOpDist
        ≤ (Real.sqrt r)⁻¹ * (200000000 * Real.sqrt D.trace) :=
          hγ₂_step1.trans (mul_le_mul_of_nonneg_left hγW (by positivity))
      _ = 200000000 * Real.sqrt D.trace / Real.sqrt r := by ring
  let ξOf : Matrix (Fin p) (Fin r) ℝ → (Fin r × Fin p → ℝ) := fun Ω q ↦ Ω q.2 q.1
  have hmp_ξ : MeasurePreserving ξOf μG
      (Measure.pi fun _ : Fin r × Fin p ↦ gaussianReal 0 1) :=
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix r p).comp
      ⟨(Continuous.matrix_transpose continuous_id).measurable,
        TauCeti.Probability.map_transpose_stdGaussianMatrix p r⟩
  have hchaos_eq (Ω : Matrix (Fin p) (Fin r) ℝ) :
      matrixChaosSup 𝒜 (ξOf Ω) =
        ‖R * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * R - D‖ := by
    let SΩ := (Real.sqrt r)⁻¹ • Ω
    let XΩ := R * SΩ * SΩᵀ * R - D
    have hXΩ_symm : XΩ.IsSymm := by
      have h1 : (R * SΩ * SΩᵀ * R).IsSymm := by
        rw [Matrix.IsSymm]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm.eq, Matrix.mul_assoc]
      exact h1.sub (Matrix.isHermitian_iff_isSymm.mp hD_psd.isHermitian)
    have hterm (u : Fin p → ℝ) :
        |‖WithLp.toLp 2 ((φ u).mulVec (ξOf Ω))‖ ^ 2 - Matrix.matrixFrobNorm (φ u) ^ 2| =
          |u ⬝ᵥ XΩ *ᵥ u| := by
      have h1 : ‖WithLp.toLp 2 ((φ u).mulVec (ξOf Ω))‖ ^ 2 =
          u ⬝ᵥ (R * SΩ * SΩᵀ * R) *ᵥ u := by
        rw [EuclideanSpace.norm_sq_eq]
        have hj (j : Fin r) :
            ‖((φ u).mulVec (ξOf Ω)) j‖ ^ 2 = (((SΩᵀ * R) *ᵥ u) j) ^ 2 := by
          change |(blockRowMat (r := r) (R *ᵥ u)).mulVec (ξOf Ω) j| ^ 2 = _
          rw [sq_abs, blockRowMat_mulVec, ← Matrix.mulVec_mulVec]; congr 1
          change (Real.sqrt r)⁻¹ * ∑ k : Fin p, (R *ᵥ u) k * Ω k j =
            (((Real.sqrt r)⁻¹ • Ω)ᵀ *ᵥ (R *ᵥ u)) j
          rw [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            Matrix.mulVec, dotProduct]
          exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm])
        simp_rw [hj]
        calc ∑ j : Fin r, (((SΩᵀ * R) *ᵥ u) j) ^ 2
            = ((SΩᵀ * R) *ᵥ u) ⬝ᵥ ((SΩᵀ * R) *ᵥ u) := by simp [dotProduct, sq]
          _ = ((SΩᵀ * R)ᵀ *ᵥ ((SΩᵀ * R) *ᵥ u)) ⬝ᵥ u := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = u ⬝ᵥ (R * SΩ * SΩᵀ * R) *ᵥ u := by
              rw [Matrix.mulVec_mulVec, dotProduct_comm]
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_symm.eq,
                Matrix.mul_assoc]
      have h2 : Matrix.matrixFrobNorm (φ u) ^ 2 = u ⬝ᵥ D *ᵥ u := by
        change Matrix.matrixFrobNorm (blockRowMat (r := r) (R *ᵥ u)) ^ 2 = _
        rw [matrixFrobNorm_blockRowMat_sq hr]
        calc ∑ k : Fin p, (R *ᵥ u) k ^ 2
            = (R *ᵥ u) ⬝ᵥ (R *ᵥ u) := by simp [dotProduct, sq]
          _ = (Rᵀ *ᵥ (R *ᵥ u)) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = u ⬝ᵥ D *ᵥ u := by rw [hR_symm.eq, Matrix.mulVec_mulVec, hR_sq, dotProduct_comm]
      rw [h1, h2]; simp only [XΩ, Matrix.sub_mulVec, dotProduct_sub]
    rw [norm_symm_eq_csSup_quadForm hXΩ_symm, matrixChaosSup_def]
    congr 1; ext val; simp only [𝒜, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, (hterm u).symm⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨φ u, ⟨u, hu, rfl⟩, hterm u⟩
  let γ₂ := gammaFunctional 2 𝒜 matrixOpDist
  let dF := matrixFrobRadius 𝒜
  let d₂ := matrixOpRadius 𝒜
  let E_chaos := γ₂ * (γ₂ + dF) + dF * d₂
  let V_chaos := d₂ * (γ₂ + dF)
  let U_chaos := d₂ ^ 2
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  have hdF_nn : 0 ≤ dF := matrixFrobRadius_nonneg _
  have hd₂_nn : 0 ≤ d₂ := matrixOpRadius_nonneg _
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2 : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ_pos]; linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ),
        lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)]
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact hexp_half.trans h2.le
  have hC_sqrt : 400000000000000 * Real.sqrt (D.trace + Real.log (2 / δ)) ≤ η * Real.sqrt r := by
    have hsq : (400000000000000 * Real.sqrt (D.trace + Real.log (2 / δ))) ^ 2 ≤
        (η * Real.sqrt r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hr_pos.le]
      have hr' := hr_size
      rw [gaussianApproxMatMulConst, div_le_iff₀ (sq_pos_of_pos hη_pos)] at hr'
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hsqrt_deff_le : Real.sqrt D.trace / Real.sqrt r ≤ η / 400000000000000 := by
    have h1 : Real.sqrt D.trace ≤ Real.sqrt (D.trace + Real.log (2 / δ)) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [div_le_div_iff₀ hsqrt_r_pos (by norm_num)]; nlinarith
  have hγ₂_eta : γ₂ ≤ η / 2000000 := by
    calc γ₂ ≤ 200000000 * (Real.sqrt D.trace / Real.sqrt r) := by
          simpa [div_eq_mul_inv, mul_assoc] using hγ₂_le
      _ ≤ 200000000 * (η / 400000000000000) :=
          mul_le_mul_of_nonneg_left hsqrt_deff_le (by norm_num)
      _ = η / 2000000 := by ring
  have h252000E_le : 252000 * E_chaos ≤ η / 2 := by
    have hsqrt_r_ge : 200000000000000 / η ≤ Real.sqrt r := by
      have h1 : (1 / 2 : ℝ) ≤ Real.sqrt (D.trace + Real.log (2 / δ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      rw [div_le_iff₀ hη_pos, mul_comm]; nlinarith
    have hd₂_eta : d₂ ≤ η / 200000000000000 := by
      refine hd₂_le.trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_r_pos (by norm_num)]
      linarith [(div_le_iff₀ hη_pos).mp hsqrt_r_ge]
    have hE_le : E_chaos ≤ 2 * γ₂ + d₂ := by
      change γ₂ * (γ₂ + dF) + dF * d₂ ≤ 2 * γ₂ + d₂
      have h1 : γ₂ + dF ≤ 2 := by linarith [hdF_le]
      have h2 : γ₂ * (γ₂ + dF) ≤ 2 * γ₂ := by nlinarith
      have h3 : dF * d₂ ≤ d₂ := mul_le_of_le_one_left hd₂_nn hdF_le
      linarith
    have h1 : 252000 * (2 * (η / 2000000) + η / 200000000000000) ≤ η / 2 := by
      calc 252000 * (2 * (η / 2000000) + η / 200000000000000)
          = (252000 * (2 / 2000000 + 1 / 200000000000000)) * η := by ring
        _ ≤ (1 / 2 : ℝ) * η := mul_le_mul_of_nonneg_right (by norm_num) hη_pos.le
        _ = η / 2 := by ring
    linarith
  have hV_le : V_chaos ≤ 2 / Real.sqrt r := by
    change d₂ * (γ₂ + dF) ≤ 2 / Real.sqrt r
    calc d₂ * (γ₂ + dF) ≤ (Real.sqrt r)⁻¹ * 2 :=
          mul_le_mul hd₂_le (by linarith [hdF_le]) (add_nonneg hγ₂_nn hdF_nn) (by positivity)
      _ = 2 / Real.sqrt r := by ring
  have hU_le : U_chaos ≤ 1 / (r : ℝ) := by
    change d₂ ^ 2 ≤ 1 / (r : ℝ)
    calc d₂ ^ 2 ≤ ((Real.sqrt r)⁻¹) ^ 2 := pow_le_pow_left₀ hd₂_nn hd₂_le 2
      _ = 1 / (r : ℝ) := by rw [inv_pow, Real.sq_sqrt hr_pos.le, one_div]
  let t : ℝ := η / 2
  have ht_pos : 0 < t := half_pos hη_pos
  have htail_kmr := gaussianChaos_real_tail_le h𝒜_bdd ht_pos
  have hd₂_pos : 0 < d₂ := by
    have hR_ne0 : R ≠ 0 := fun h0 ↦ hD0 (by rw [← hR_sq, h0, Matrix.zero_mul])
    obtain ⟨i, k, hik⟩ : ∃ i k, R i k ≠ 0 := by
      by_contra hall; push Not at hall; exact hR_ne0 (Matrix.ext hall)
    let ek : Fin p → ℝ := Pi.single k 1
    have hek_T : ek ∈ T := by
      change ‖(PiLp.single 2 k (1 : ℝ) : EuclideanSpace ℝ (Fin p))‖ ≤ 1; simp [PiLp.norm_single]
    have hRk : (R *ᵥ ek) i = R i k := by simp [ek]
    have hA₀_entry : (φ ek) ⟨0, hr⟩ (⟨0, hr⟩, i) ≠ 0 := by
      simp [φ, blockRowMat, hRk, hsqrt_r_pos.ne', hik]
    exact lt_of_lt_of_le
      (lt_of_lt_of_le (abs_pos.mpr hA₀_entry) (Matrix.norm_apply_le_l2_opNorm (φ ek) _ _))
      (l2_opNorm_le_matrixOpRadius h𝒜_bdd ⟨ek, hek_T, rfl⟩)
  have hdF_pos : 0 < dF := lt_of_lt_of_le hd₂_pos <|
    (matrixOpRadius_le_iff h𝒜_ne h𝒜_bdd).mpr fun B hB ↦
      (Matrix.l2_opNorm_le_matrixFrobNorm B).trans (matrixFrobNorm_le_matrixFrobRadius h𝒜_bdd hB)
  have hV_pos : 0 < V_chaos := mul_pos hd₂_pos (by linarith)
  have hU_pos : 0 < U_chaos := sq_pos_of_pos hd₂_pos
  have hr_ge_log : 160000000000000000000000000000 * Real.log (2 / δ) / η ^ 2 ≤ (r : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) := by linarith
    have h1 : 160000000000000000000000000000 * Real.log (2 / δ) ≤
        gaussianApproxMatMulConst * (D.trace + Real.log (2 / δ)) := by
      rw [gaussianApproxMatMulConst]; nlinarith
    exact (div_le_div_of_nonneg_right h1 (sq_nonneg η)).trans hr_size
  have hmin_ge : 5000000 * Real.log (2 / δ) ≤ min (t ^ 2 / V_chaos ^ 2) (t / U_chaos) := by
    have hr' := (div_le_iff₀ (sq_pos_of_pos hη_pos)).mp hr_ge_log
    refine le_min ?_ ?_
    · have hV_sq : V_chaos ^ 2 ≤ 4 / (r : ℝ) :=
        (pow_le_pow_left₀ hV_pos.le hV_le 2).trans_eq
          (by rw [div_pow, Real.sq_sqrt hr_pos.le]; norm_num)
      calc 5000000 * Real.log (2 / δ) ≤ (η ^ 2 * (r : ℝ)) / 16 := by linarith
        _ = t ^ 2 / (4 / (r : ℝ)) := by
            change (η ^ 2 * r) / 16 = (η / 2) ^ 2 / (4 / r); field_simp; ring
        _ ≤ t ^ 2 / V_chaos ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hV_pos) hV_sq
    · calc 5000000 * Real.log (2 / δ) ≤ (η ^ 2 * (r : ℝ)) / 2 := by linarith
        _ ≤ (η * (r : ℝ)) / 2 := by nlinarith
        _ = t / (1 / (r : ℝ)) := by change (η * r) / 2 = (η / 2) / (1 / r); field_simp
        _ ≤ t / U_chaos := div_le_div_of_nonneg_left ht_pos.le hU_pos hU_le
  have hexp_le_δ :
      2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V_chaos ^ 2) (t / U_chaos)) ≤ δ := by
    calc 2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V_chaos ^ 2) (t / U_chaos))
        ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  let GoodG : Set (Matrix (Fin p) (Fin r) ℝ) :=
    {Ω | ‖R * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * R - D‖ ≤ η}
  have hGoodG_meas : MeasurableSet GoodG := by
    have hm : Continuous (fun Ω : Matrix (Fin p) (Fin r) ℝ ↦
        R * ((Real.sqrt r)⁻¹ • Ω) * ((Real.sqrt r)⁻¹ • Ω)ᵀ * R - D) :=
      (((continuous_const.matrix_mul (continuous_const_smul _)).matrix_mul
        (Continuous.matrix_transpose (continuous_const_smul _))).matrix_mul
        continuous_const).sub continuous_const
    exact (isClosed_le (continuous_norm.comp hm) continuous_const).measurableSet
  let Badξ : Set (Fin r × Fin p → ℝ) := {ξ | 252000 * E_chaos + t ≤ matrixChaosSup 𝒜 ξ}
  have hBadξ_meas : MeasurableSet Badξ :=
    measurableSet_le measurable_const (measurable_matrixChaosSup h𝒜_bdd)
  have hcompl_pre : GoodGᶜ ⊆ ξOf ⁻¹' Badξ := fun Ω hΩ ↦ by
    simp only [GoodG, mem_compl_iff, Set.mem_ofPred_eq, not_le] at hΩ
    change 252000 * E_chaos + t ≤ matrixChaosSup 𝒜 (ξOf Ω)
    rw [hchaos_eq Ω]
    exact (show 252000 * E_chaos + η / 2 ≤ η by linarith).trans hΩ.le
  have hBad_prob : μG.real GoodGᶜ ≤ δ := by
    calc μG.real GoodGᶜ
        ≤ μG.real (ξOf ⁻¹' Badξ) := measureReal_mono hcompl_pre
      _ = (Measure.pi fun _ : Fin r × Fin p ↦ gaussianReal 0 1).real Badξ := by
          rw [measureReal_def, measureReal_def, hmp_ξ.measure_preimage hBadξ_meas.nullMeasurableSet]
      _ ≤ 2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V_chaos ^ 2) (t / U_chaos)) := htail_kmr
      _ ≤ δ := hexp_le_δ
  change 1 - δ ≤ μG.real GoodG
  rw [probReal_compl_eq_one_sub hGoodG_meas] at hBad_prob
  linarith

end GaussianApproxMatMul

end Papers.arxiv_2309_02014
