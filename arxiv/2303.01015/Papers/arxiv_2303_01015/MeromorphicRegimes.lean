/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Toward a certified
   greedy Loewner framework with minimal sampling", arXiv:2303.01015v2,
   https://arxiv.org/abs/2303.01015v2, DOI: https://doi.org/10.1007/s10444-023-10091-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Order
public import Papers.arxiv_2303_01015.OutputConditionBound

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Meromorphic Pole Orders, Spectral-Norm Bounds, and Asymptotic `δ` Regimes

This module formalizes the meromorphic pole-order uniform spectral-norm conditioning bound,
explicit instantiations on biorthogonal pencils and a higher-order Jordan block, and the
sharpness counterexamples and asymptotic `δ` regimes (`arXiv:2303.01015v2`, Subsection 3.1 and
Section 6):

1. **Meromorphic pole orders and spectral-norm uniform bound**:
   meromorphicity `meromorphicAt_pencilTransfer` of `Matrix.pencilTransfer` whenever
   `pencilCharPoly E A ≠ 0`, global uniform boundedness
   `exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer` of the spectral-norm resolvent ratio
   $\|(zE - A)^{-1}\|_\star / (\|H(z)\|_F + \delta)$ under matching pole orders
   `meromorphicOrderAt (Matrix.pencilTransfer E A B C) μ =`
   `-((pencilCharPoly E A).rootMultiplicity μ)`, and the resulting uniform bound
   `exists_uniform_bound_outputConditionFactor_of_meromorphicOrderAt` on `outputConditionFactor`.
2. **Instantiations (biorthogonal general position and higher-order Jordan block)**:
   eigenvalue characterization `det_sub_eq_zero_iff_exists_eq_of_isBiorthogonalPencil`, simple root
   multiplicity `rootMultiplicity_pencilCharPoly_of_isBiorthogonalPencil`, simple pole order
   `meromorphicOrderAt_pencilTransfer_of_isBiorthogonalPencil` (`-1`), and uniform spectral-norm
   bound `exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer_of_isBiorthogonalPencil` for
   `Matrix.IsBiorthogonalPencil` with nonzero rank-1 residues, together with the higher-order
   (`ν = 2`) non-diagonalizable $2 \times 2$ Jordan block instantiation
   `rootMultiplicity_and_meromorphicOrderAt_jordan_fin_two` (`meromorphicOrderAt = -2`) and
   `exists_uniform_bound_jordan_fin_two`.
3. **Sharpness counterexamples and asymptotic `δ` regimes**:
   pole-cancellation unboundedness `not_bddAbove_l2_opNorm_inv_div_pencilTransfer_pole_cancel`,
   $\delta = 0$ blowup `tendsto_and_not_bddAbove_outputConditionFactor_zero_delta` at a
   transmission zero of `Matrix.pencilTransfer`, threshold scaling equivalence
   `adjustedRelError_lt_iff_mul_lt_mul`, and $\delta \to \infty$ absolute-error asymptotics
   `tendsto_mul_adjustedRelError_atTop`, `tendsto_mul_outputConditionFactor_atTop`, and pole
   blowup `tendsto_and_not_bddAbove_absConditionFactor_pole`.

## Main declarations

All local declarations live in `namespace Papers.arxiv_2303_01015`:

* `meromorphicAt_pencilTransfer`, `exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer`,
  `exists_uniform_bound_outputConditionFactor_of_meromorphicOrderAt`.
* `det_sub_eq_zero_iff_exists_eq_of_isBiorthogonalPencil`,
  `rootMultiplicity_pencilCharPoly_of_isBiorthogonalPencil`,
  `meromorphicOrderAt_pencilTransfer_of_isBiorthogonalPencil`,
  `exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer_of_isBiorthogonalPencil`,
  `rootMultiplicity_and_meromorphicOrderAt_jordan_fin_two`,
  `exists_uniform_bound_jordan_fin_two`.
* `not_bddAbove_l2_opNorm_inv_div_pencilTransfer_pole_cancel`,
  `tendsto_and_not_bddAbove_outputConditionFactor_zero_delta`,
  `adjustedRelError_lt_iff_mul_lt_mul`, `tendsto_mul_adjustedRelError_atTop`,
  `tendsto_mul_outputConditionFactor_atTop`,
  `tendsto_and_not_bddAbove_absConditionFactor_pole`.

## Source correspondence

Corresponds to `arXiv:2303.01015v2` (`paper.tex`),
Subsection 3.1 and Section 6, under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01015

open Filter Matrix Polynomial Set Topology

/-! ### 1. Meromorphic Pole Orders and Spectral-Norm Uniform Bound -/

section MeromorphicSpectralBound

open scoped Matrix.Norms.Frobenius

private lemma analyticAt_entrywise_pencilMatrix {n : Type*} (E A : Matrix n n ℂ) (μ : ℂ) (i j : n) :
    AnalyticAt ℂ (fun z : ℂ ↦ (z • E - A) i j) μ :=
  (analyticAt_id.smul analyticAt_const).sub analyticAt_const

private lemma analyticAt_entrywise_adjugate_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (μ : ℂ) (i j : n) :
    AnalyticAt ℂ (fun z : ℂ ↦ (z • E - A).adjugate i j) μ := by
  have hdef : ∀ z : ℂ, (z • E - A).adjugate i j =
      ((z • E - A).updateRow j (Pi.single i 1)).det := fun z ↦
    Matrix.adjugate_apply (z • E - A) i j
  simp_rw [hdef, Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
  have hprod : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ k : n, ((z • E - A).updateRow j (Pi.single i 1)) (σ k) k) μ := by
    refine Finset.analyticAt_fun_prod _ fun k _ ↦ ?_
    by_cases hkj : σ k = j
    · have hconst : (fun z : ℂ ↦ ((z • E - A).updateRow j (Pi.single i 1)) (σ k) k) =
          fun _ ↦ (Pi.single i (1 : ℂ) : n → ℂ) k := by ext z; rw [hkj, Matrix.updateRow_self]
      rw [hconst]; exact analyticAt_const
    · have hne : (fun z : ℂ ↦ ((z • E - A).updateRow j (Pi.single i 1)) (σ k) k) =
          fun z : ℂ ↦ (z • E - A) (σ k) k := by ext z; rw [Matrix.updateRow_ne hkj]
      rw [hne]; exact analyticAt_entrywise_pencilMatrix E A μ (σ k) k
  have hsmul : (fun z : ℂ ↦ Equiv.Perm.sign σ •
      ∏ k : n, ((z • E - A).updateRow j (Pi.single i 1)) (σ k) k) =
      fun z : ℂ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k : n, ((z • E - A).updateRow j (Pi.single i 1)) (σ k) k := by
    ext z; exact zsmul_eq_mul _ _
  rw [hsmul]; exact analyticAt_const.mul hprod

private lemma analyticAt_matrix_of_entrywise {a b : Type*} [Fintype a] [Fintype b]
    {f : ℂ → Matrix a b ℂ} {μ : ℂ} (hf : ∀ i j, AnalyticAt ℂ (fun z ↦ f z i j) μ) :
    AnalyticAt ℂ f μ := by
  classical
  have hsum : f = fun z ↦ ∑ i : a, ∑ j : b, f z i j • Matrix.single i j (1 : ℂ) := by
    ext z i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [Matrix.sum_apply, hi'])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), Matrix.sum_apply, Finset.sum_eq_single j
      (fun _ _ hj' ↦ by simp [hj']) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp
  rw [hsum]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
    (hf i j).smul analyticAt_const

private lemma analyticAt_adjugate_mul_const {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (μ : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ C * (z • E - A).adjugate * B) μ := by
  refine analyticAt_matrix_of_entrywise fun a b ↦ ?_
  have hmul : ∀ z : ℂ, (C * (z • E - A).adjugate * B) a b =
      ∑ k : n, ∑ l : n, C a k * (z • E - A).adjugate k l * B l b := fun z ↦ by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [hmul]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ Finset.analyticAt_fun_sum _ fun l _ ↦
    (analyticAt_const.mul (analyticAt_entrywise_adjugate_pencil E A μ k l)).mul analyticAt_const

private lemma analyticAt_poly_eval (g : ℂ[X]) (μ : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ g.eval z) μ := by
  refine Polynomial.induction_on' g (fun p q hp hq ↦ ?_) (fun d a ↦ ?_)
  · have hsum : (fun z : ℂ ↦ (p + q).eval z) = (fun z ↦ p.eval z) + (fun z ↦ q.eval z) := by
      ext z; simp
    rw [hsum]; exact hp.add hq
  · have hmon : (fun z : ℂ ↦ (Polynomial.monomial d a).eval z) = (fun _ ↦ a) * (id ^ d) := by
      ext z; simp [Polynomial.eval_monomial]
    rw [hmon]; exact analyticAt_const.mul (analyticAt_id.pow d)

private lemma l2_opNorm_le_frobenius_complex {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm M) ≤ ‖M‖ := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M
  change ‖T‖ ≤ ‖M‖
  refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  let xm : Matrix n (Fin 1) ℂ := Matrix.replicateCol (Fin 1) x.ofLp
  have hxm_norm : ‖xm‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq]
    simp [Complex.normSq_eq_norm_sq, xm])
  have hTx : ‖T x‖ = ‖M * xm‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq_eq_sum_normSq, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.normSq_eq_norm_sq, Matrix.mul_apply, Matrix.replicateCol_apply, xm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct])
  rw [hTx, ← hxm_norm]; exact Matrix.frobenius_norm_mul M xm

private lemma l2_opNorm_nonneg_complex {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    0 ≤ (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm M) :=
  (@norm_nonneg (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) _
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M))

private lemma l2_opNorm_zero_complex {n : Type*} [Fintype n] [DecidableEq n] :
    (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (0 : Matrix n n ℂ)) = 0 := by
  change ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (0 : Matrix n n ℂ))‖ = 0
  rw [map_zero, norm_zero]

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Whenever `pencilCharPoly E A ≠ 0`, the output transfer function `pencilTransfer E A B C` is
meromorphic at every `μ : ℂ`. -/
theorem meromorphicAt_pencilTransfer [Fintype m] [Fintype p] (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (hpoly : pencilCharPoly E A ≠ 0) (μ : ℂ) :
    MeromorphicAt (pencilTransfer E A B C) μ := by
  obtain ⟨g, hfac, hdvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (pencilCharPoly E A) hpoly μ
  let ν : ℕ := (pencilCharPoly E A).rootMultiplicity μ
  have hgμ : g.eval μ ≠ 0 := fun h0 ↦ hdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ g.eval z) μ := analyticAt_poly_eval g μ
  have hq_an : AnalyticAt ℂ
      (fun z : ℂ ↦ ((z - μ) * (g.eval z)⁻¹) • (C * (z • E - A).adjugate * B)) μ :=
    ((analyticAt_id.sub analyticAt_const).mul (hg_an.inv hgμ)).smul
      (analyticAt_adjugate_mul_const E A B C μ)
  refine ⟨ν + 1, hq_an.congr ?_⟩
  filter_upwards [hg_an.continuousAt.eventually_ne hgμ] with z hz_g
  rcases eq_or_ne z μ with rfl | hz_ne
  · simp [sub_self]
  · have hdet_eq : (z • E - A).det = (z - μ) ^ ν * g.eval z := by
      rw [← eval_pencilCharPoly, hfac, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hinv : (z • E - A)⁻¹ = ((z • E - A).det)⁻¹ • (z • E - A).adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    change ((z - μ) * (g.eval z)⁻¹) • (C * (z • E - A).adjugate * B) =
      (z - μ) ^ (ν + 1) • pencilTransfer E A B C z
    rw [pencilTransfer_def, hinv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hdet_eq, pow_succ']
    congr 1; field_simp [pow_ne_zero ν (sub_ne_zero.mpr hz_ne), hz_g]

private lemma exists_local_bound_l2_opNorm_inv_div_pencilTransfer [Fintype m] [Fintype p]
    {E A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hpoly : pencilCharPoly E A ≠ 0) (μ : ℂ)
    (hord : (μ • E - A).det = 0 →
      meromorphicOrderAt (pencilTransfer E A B C) μ =
        -(((pencilCharPoly E A).rootMultiplicity μ : ℤ) : WithTop ℤ)) :
    ∃ r > 0, ∃ M ≥ 0, ∀ z ∈ Metric.closedBall μ r,
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ M := by
  by_cases hμ_det : (μ • E - A).det = 0
  · obtain ⟨g, hfac, hdvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (pencilCharPoly E A) hpoly μ
    let ν : ℕ := (pencilCharPoly E A).rootMultiplicity μ
    have hgμ : g.eval μ ≠ 0 := fun h0 ↦ hdvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hg_an : AnalyticAt ℂ (fun z : ℂ ↦ g.eval z) μ := analyticAt_poly_eval g μ
    have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ (g.eval z)⁻¹ • (z • E - A).adjugate) μ :=
      (hg_an.inv hgμ).smul
        (analyticAt_matrix_of_entrywise fun i j ↦ analyticAt_entrywise_adjugate_pencil E A μ i j)
    obtain ⟨h_an, h_an_cont, h_ne, h_eq⟩ := (meromorphicOrderAt_eq_int_iff
      (meromorphicAt_pencilTransfer E A B C hpoly μ)).mp (hord hμ_det)
    have hev : ∀ᶠ z in 𝓝 μ,
        (z ≠ μ → pencilTransfer E A B C z = (z - μ) ^ (-(ν : ℤ)) • h_an z) ∧
        g.eval z ≠ 0 ∧ ‖h_an μ‖ / 2 < ‖h_an z‖ ∧
        ‖(g.eval z)⁻¹ • (z • E - A).adjugate‖ ≤
          ‖(g.eval μ)⁻¹ • (μ • E - A).adjugate‖ + 1 :=
      (eventually_nhdsWithin_iff.mp h_eq).and ((hg_an.continuousAt.eventually_ne hgμ).and
        ((h_an_cont.continuousAt.norm.eventually
          (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h_ne)))).and
          (hnum_an.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev
    let A_num : ℝ := ‖(g.eval μ)⁻¹ • (μ • E - A).adjugate‖ + 1
    let β_den : ℝ := ‖h_an μ‖ / 2
    have hA_nonneg : 0 ≤ A_num := by positivity
    have hβ_pos : 0 < β_den := half_pos (norm_pos_iff.mpr h_ne)
    refine ⟨r / 2, half_pos hr_pos, A_num / β_den, div_nonneg hA_nonneg hβ_pos.le, fun z hz ↦ ?_⟩
    rcases hr (Metric.closedBall_subset_ball (half_lt_self hr_pos) hz) with
      ⟨hH_eq, _, hhz, hnum_le⟩
    rcases eq_or_ne z μ with rfl | hz_ne
    · have hinv0 : (z • E - A)⁻¹ = 0 :=
        Matrix.nonsing_inv_apply_not_isUnit _ (by simp [isUnit_iff_ne_zero, hμ_det])
      rw [hinv0, l2_opNorm_zero_complex, zero_div]; exact div_nonneg hA_nonneg hβ_pos.le
    · have hdet_eq : (z • E - A).det = (z - μ) ^ ν * g.eval z := by
        rw [← eval_pencilCharPoly, hfac, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hinv_eq : (z • E - A)⁻¹ =
          ((z - μ) ^ ν)⁻¹ • ((g.eval z)⁻¹ • (z • E - A).adjugate) := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, hdet_eq, mul_inv, mul_comm]
      have hnum_bound :
          (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) ≤
            ‖z - μ‖⁻¹ ^ ν * A_num :=
        (l2_opNorm_le_frobenius_complex _).trans (by
          rw [hinv_eq, norm_smul, norm_inv, norm_pow, inv_pow]
          exact mul_le_mul_of_nonneg_left hnum_le (by positivity))
      have hH_norm : ‖z - μ‖⁻¹ ^ ν * β_den ≤ ‖pencilTransfer E A B C z‖ + δ := by
        have hzpow : (z - μ) ^ (-(ν : ℤ)) = ((z - μ) ^ ν)⁻¹ := by
          rw [_root_.zpow_neg, zpow_natCast]
        have hHz : ‖pencilTransfer E A B C z‖ = ‖z - μ‖⁻¹ ^ ν * ‖h_an z‖ := by
          rw [hH_eq hz_ne, hzpow, norm_smul, norm_inv, norm_pow, inv_pow]
        exact ((mul_le_mul_of_nonneg_left hhz.le (by positivity)).trans_eq hHz.symm).trans
          (le_add_of_nonneg_right hδ.le)
      have hpow_pos : 0 < ‖z - μ‖⁻¹ ^ ν :=
        pow_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne))) ν
      exact ((div_le_div₀ (mul_nonneg hpow_pos.le hA_nonneg) hnum_bound (mul_pos hpow_pos hβ_pos)
        hH_norm)).trans_eq (mul_div_mul_left _ _ hpow_pos.ne')
  · have hopen : IsOpen {z : ℂ | IsUnit (z • E - A)} :=
      Units.isOpen.preimage ((continuous_id.smul continuous_const).sub continuous_const)
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.mem_nhds_iff.mp (hopen.mem_nhds ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hμ_det)))
    have hK_unit : ∀ z ∈ Metric.closedBall μ (ε / 2), IsUnit (z • E - A) := fun z hz ↦
      hball (Metric.closedBall_subset_ball (half_lt_self hε_pos) hz)
    let f : ℂ → ℝ := fun z ↦ ‖(z • E - A)⁻¹‖ / δ
    obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall μ (ε / 2)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (half_pos hε_pos).le)
      ((continuousOn_pencil_inv E A hK_unit).norm.div_const δ)
    refine ⟨ε / 2, half_pos hε_pos, f z₀, div_nonneg (norm_nonneg _) hδ.le, fun z hz ↦ ?_⟩
    exact ((div_le_div_of_nonneg_right (l2_opNorm_le_frobenius_complex _) (by positivity)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hδ
        (le_add_of_nonneg_left (norm_nonneg _)))).trans (hz₀ hz)

/-- Global spectral-norm uniform bound: if `IsUnit E`, `0 < δ`, and at every eigenvalue `μ` of
`(A, E)` (`(μ • E - A).det = 0`) the meromorphic order of `pencilTransfer E A B C` equals
`-((pencilCharPoly E A).rootMultiplicity μ)`, then `‖(z • E - A)⁻¹‖_op / (‖H(z)‖_F + δ)` is
uniformly bounded on all of `ℂ`. -/
theorem exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer [Fintype m] [Fintype p]
    {E A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ} (hE : IsUnit E)
    {δ : ℝ} (hδ : 0 < δ)
    (hord : ∀ μ : ℂ, (μ • E - A).det = 0 →
      meromorphicOrderAt (pencilTransfer E A B C) μ =
        -(((pencilCharPoly E A).rootMultiplicity μ : ℤ) : WithTop ℤ)) :
    ∃ K ≥ 0, ∀ z : ℂ,
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ K := by
  have hpoly : pencilCharPoly E A ≠ 0 := pencilCharPoly_ne_zero hE
  let R : ℝ := max 1 (2 * ‖E⁻¹ * A‖)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M_far : ℝ := (2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖) / δ
  have hfar : ∀ z : ℂ, R ≤ ‖z‖ →
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ M_far := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR_pos hz)
    have hsub : ‖z⁻¹ • (E⁻¹ * A)‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv]
      by_cases hEA : ‖E⁻¹ * A‖ = 0
      · simp [hEA]
      · have hEA_pos : 0 < ‖E⁻¹ * A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hEA)
        exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
          ((le_max_right _ _).trans hz)) (norm_nonneg _)).trans_eq (by field_simp [hEA_pos.ne'])
    let u := Units.oneSub (z⁻¹ • (E⁻¹ * A)) (lt_of_le_of_lt hsub (by norm_num))
    have hu_val : (u : Matrix n n ℂ) = 1 - z⁻¹ • (E⁻¹ * A) := Units.val_oneSub _ _
    have hnorm_u : ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        2 * max 1 ‖(1 : Matrix n n ℂ)‖ := by
      have hid : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          1 + (z⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
        have hu_eq : (1 - z⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 := by
          rw [← hu_val]; exact u.mul_inv
        rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hu_eq
      have hmul : ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
          ‖(1 : Matrix n n ℂ)‖ + (1 / 2 : ℝ) * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ :=
        calc ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖
            = ‖1 + (z⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ :=
                congrArg norm hid
          _ ≤ ‖(1 : Matrix n n ℂ)‖ +
                ‖z⁻¹ • (E⁻¹ * A)‖ * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ :=
                (norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
          _ ≤ ‖(1 : Matrix n n ℂ)‖ + (1 / 2 : ℝ) * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ := by
              gcongr
      linarith [le_max_right (1 : ℝ) ‖(1 : Matrix n n ℂ)‖]
    have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE
    have hfac_inv : (z • E - A)⁻¹ = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (z⁻¹ • E⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      have hfac : z • E - A = (z • E) * (1 - z⁻¹ • (E⁻¹ * A)) := by
        calc z • E - A = z • E - (z * z⁻¹) • (E * E⁻¹ * A) := by
              rw [mul_inv_cancel₀ hz0, one_smul, Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
          _ = (z • E) * (1 - z⁻¹ • (E⁻¹ * A)) := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                Matrix.mul_assoc]
      calc (z • E - A) * (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (z⁻¹ • E⁻¹))
          = (z • E) * ((u : Matrix n n ℂ) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) *
              (z⁻¹ • E⁻¹) := by rw [hfac, hu_val]; simp only [Matrix.mul_assoc]
        _ = (z * z⁻¹) • (E * E⁻¹) := by
            rw [u.mul_inv, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [mul_inv_cancel₀ hz0, one_smul, Matrix.mul_nonsing_inv E hEdet]
    have hinv_norm : ‖(z • E - A)⁻¹‖ ≤ 2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖ :=
      calc ‖(z • E - A)⁻¹‖
          = ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (z⁻¹ • E⁻¹)‖ := by rw [hfac_inv]
        _ ≤ ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ * (‖z‖⁻¹ * ‖E⁻¹‖) := by
            refine (norm_mul_le _ _).trans ?_; rw [norm_smul, norm_inv]
        _ ≤ (2 * max 1 ‖(1 : Matrix n n ℂ)‖) * (1 * ‖E⁻¹‖) := by
            gcongr; exact inv_le_one_of_one_le₀ ((le_max_left _ _).trans hz)
        _ = 2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖ := by ring
    exact ((div_le_div_of_nonneg_right (l2_opNorm_le_frobenius_complex _) (by positivity)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hδ (le_add_of_nonneg_left (norm_nonneg _)))).trans
      (div_le_div_of_nonneg_right hinv_norm hδ.le)
  have hloc : ∀ μ : ℂ, ∃ U ∈ 𝓝 μ, ∃ M ≥ 0, ∀ z ∈ U,
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ M := fun μ ↦ by
    obtain ⟨r, hr_pos, M, hM_nonneg, hM⟩ :=
      exists_local_bound_l2_opNorm_inv_div_pencilTransfer hδ hpoly μ (hord μ)
    exact ⟨Metric.closedBall μ r, Metric.closedBall_mem_nhds μ hr_pos, M, hM_nonneg, hM⟩
  let U : ℂ → Set ℂ := fun μ ↦ Classical.choose (hloc μ)
  let M_u : ℂ → ℝ := fun μ ↦ Classical.choose (Classical.choose_spec (hloc μ)).2
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover U
    fun μ _ ↦ (Classical.choose_spec (hloc μ)).1
  refine ⟨max M_far (∑ μ ∈ t, M_u μ), le_trans (by positivity) (le_max_left _ _), fun z ↦ ?_⟩
  by_cases hz : R ≤ ‖z‖
  · exact (hfar z hz).trans (le_max_left _ _)
  · obtain ⟨μ, hμt, hzU⟩ := Set.mem_iUnion₂.mp (ht.2 (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (lt_of_not_ge hz).le))
    exact ((Classical.choose_spec (Classical.choose_spec (hloc μ)).2).2 z hzU |>.trans
      (Finset.single_le_sum (fun ν _ ↦
        (Classical.choose_spec (Classical.choose_spec (hloc ν)).2).1) hμt)).trans (le_max_right _ _)

/-- If `IsUnit E`, `0 < δ`, and every root `μ` of `(μ • E - A).det = 0` has `meromorphicOrderAt`
of `pencilTransfer E A B C` equal to `-((pencilCharPoly E A).rootMultiplicity μ)`, then there is
`K ≥ 0` such that `outputConditionFactor E A B C δ B_tilde z ≤ γ * K` for all `B_tilde`,
`‖C‖ * ‖B_tilde‖ ≤ γ`, and `z : ℂ`. -/
theorem exists_uniform_bound_outputConditionFactor_of_meromorphicOrderAt
    [Fintype m] [Fintype p] {E A : Matrix n n ℂ} {B : Matrix n m ℂ} {C : Matrix p n ℂ}
    (hE : IsUnit E) {δ : ℝ} (hδ : 0 < δ)
    (hord : ∀ μ : ℂ, (μ • E - A).det = 0 →
      meromorphicOrderAt (pencilTransfer E A B C) μ =
        -(((pencilCharPoly E A).rootMultiplicity μ : ℤ) : WithTop ℤ)) :
    ∃ K ≥ 0, ∀ (B_tilde : Matrix n m ℂ) (γ : ℝ), ‖C‖ * ‖B_tilde‖ ≤ γ → ∀ z : ℂ,
      outputConditionFactor E A B C δ B_tilde z ≤ γ * K := by
  obtain ⟨K, hK_nonneg, hK⟩ :=
    exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer (B := B) (C := C) hE hδ hord
  refine ⟨K, hK_nonneg, fun B_tilde γ hγ z ↦ ?_⟩
  have hden_nonneg : 0 ≤ ‖pencilTransfer E A B C z‖ + δ := by positivity
  exact (outputConditionFactor_le_mul_l2_opNorm E A B C B_tilde hden_nonneg).trans
    (mul_le_mul hγ (hK z) (div_nonneg (l2_opNorm_nonneg_complex _) hden_nonneg)
      ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hγ))

end MeromorphicSpectralBound

/-! ### 2. Instantiations: Biorthogonal General Position and Higher-Order Jordan Block -/

section Instantiations

open scoped Matrix.Norms.Frobenius

/-- Eigenvalue characterization for a biorthogonally diagonalized pencil: `(μ • E - A).det = 0`
if and only if `μ = Λ k` for some index `k : n`. -/
theorem det_sub_eq_zero_iff_exists_eq_of_isBiorthogonalPencil {n : Type*} [Fintype n]
    [DecidableEq n] {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (hbio : IsBiorthogonalPencil E A S T Λ) (μ : ℂ) :
    (μ • E - A).det = 0 ↔ ∃ k : n, μ = Λ k := by
  rw [← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  push Not; exact isUnit_pencil_iff_forall_ne hbio μ

/-- For an injectively diagonalized biorthogonal pencil `IsBiorthogonalPencil E A S T Λ`, the
characteristic polynomial `pencilCharPoly E A` has simple root multiplicity `1` at each `Λ k`. -/
theorem rootMultiplicity_pencilCharPoly_of_isBiorthogonalPencil {n : Type*} [Fintype n]
    [DecidableEq n] {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (hbio : IsBiorthogonalPencil E A S T Λ) (hΛ : Function.Injective Λ) (k : n) :
    (pencilCharPoly E A).rootMultiplicity (Λ k) = 1 := by
  have hpoly_ne : pencilCharPoly E A ≠ 0 := pencilCharPoly_ne_zero hbio.isUnit_E
  have hfac : pencilCharPoly E A =
      Polynomial.C (((Sᴴ)⁻¹).det * (T⁻¹).det) * ∏ j : n, (Polynomial.X - Polynomial.C (Λ j)) := by
    refine Polynomial.funext fun z ↦ ?_
    rw [eval_pencilCharPoly, hbio.det_pencil z, Polynomial.eval_mul, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom, map_prod]
    exact congrArg (((Sᴴ)⁻¹).det * (T⁻¹).det * ·) (Finset.prod_congr rfl fun j _ ↦ by simp)
  have hS_ne : ((Sᴴ)⁻¹).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp ⟨⟨(Sᴴ)⁻¹, Sᴴ,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hbio.isUnit_conjTranspose_left),
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hbio.isUnit_conjTranspose_left)⟩,
      rfl⟩).ne_zero
  have hT_ne : (T⁻¹).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp ⟨⟨T⁻¹, T,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hbio.isUnit_right),
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hbio.isUnit_right)⟩, rfl⟩).ne_zero
  let q_rest : ℂ[X] := Polynomial.C (((Sᴴ)⁻¹).det * (T⁻¹).det) *
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Λ j))
  have hsplit : pencilCharPoly E A = (Polynomial.X - Polynomial.C (Λ k)) * q_rest := by
    rw [hfac, ← Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (Λ j))
      (Finset.mem_univ k)]; simp only [q_rest]; ring
  have hq_eval : q_rest.eval (Λ k) ≠ 0 := by
    rw [← Polynomial.coe_evalRingHom, map_mul, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero hS_ne hT_ne) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hΛ.ne (Finset.ne_of_mem_erase hj)).symm)
  have hle : (pencilCharPoly E A).rootMultiplicity (Λ k) ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hpoly_ne]
    rintro ⟨u, hu⟩; rw [hsplit, pow_succ, pow_one, mul_assoc] at hu
    exact hq_eval (Polynomial.dvd_iff_isRoot.mp
      ⟨u, mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) hu⟩)
  exact le_antisymm hle ((Polynomial.le_rootMultiplicity_iff hpoly_ne).mpr
    (by rw [pow_one]; exact ⟨q_rest, hsplit⟩))

/-- Under a biorthogonal general-position pencil (`hΛ` injective and nonzero rank-1 residues
`vecMulVec ((C * T).col k) (star ((Bᴴ * S).col k)) ≠ 0`), every eigenvalue `Λ k` is a simple pole
(`meromorphicOrderAt = -1`) of `pencilTransfer E A B C`. -/
theorem meromorphicOrderAt_pencilTransfer_of_isBiorthogonalPencil
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {E A S T : Matrix n n ℂ} {Λ : n → ℂ} (hbio : IsBiorthogonalPencil E A S T Λ)
    (hΛ : Function.Injective Λ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (hres : ∀ k : n, vecMulVec ((C * T).col k) (fun j ↦ star ((Bᴴ * S).col k j)) ≠ 0) (k : n) :
    meromorphicOrderAt (pencilTransfer E A B C) (Λ k) = (-1 : ℤ) := by
  have hmer := meromorphicAt_pencilTransfer E A B C (pencilCharPoly_ne_zero hbio.isUnit_E) (Λ k)
  rw [meromorphicOrderAt_eq_int_iff hmer]
  let Rk : Matrix p m ℂ := vecMulVec ((C * T).col k) (fun j ↦ star ((Bᴴ * S).col k j))
  let g_tail : ℂ → Matrix p m ℂ := fun z ↦
    ∑ j ∈ Finset.univ.erase k, ((z - Λ k) / (z - Λ j)) •
      vecMulVec ((C * T).col j) (fun l ↦ star ((Bᴴ * S).col j l))
  let g : ℂ → Matrix p m ℂ := fun z ↦ Rk + g_tail z
  have hg_an : AnalyticAt ℂ g (Λ k) := analyticAt_const.add (Finset.analyticAt_fun_sum _ fun j hj ↦
    ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (hΛ.ne (Finset.ne_of_mem_erase hj)).symm)).smul analyticAt_const)
  have hg_val : g (Λ k) = Rk := by
    have h0 : g_tail (Λ k) = 0 := by
      simp only [g_tail, sub_self, zero_div, zero_smul, Finset.sum_const_zero]
    rw [show g (Λ k) = Rk + g_tail (Λ k) from rfl, h0, add_zero]
  have hev_ne : ∀ᶠ z in 𝓝[≠] (Λ k), ∀ j : n, z ≠ Λ j := by
    have hother : ∀ᶠ z in 𝓝 (Λ k), ∀ j : n, j ≠ k → z ≠ Λ j :=
      eventually_all.mpr fun j ↦ by
        by_cases hjk : j = k
        · simp [hjk]
        · exact Eventually.mono (isOpen_ne.mem_nhds (hΛ.ne hjk).symm) fun _ hz _ ↦ hz
    filter_upwards [nhdsWithin_le_nhds hother, eventually_mem_nhdsWithin] with z hze hzk j
    by_cases hjk : j = k
    · subst hjk; exact hzk
    · exact hze j hjk
  refine ⟨g, hg_an, by rw [hg_val]; exact hres k, ?_⟩
  filter_upwards [hev_ne, eventually_mem_nhdsWithin] with z hzne (hz_ne_k : z ≠ Λ k)
  rw [pencilTransfer_eq_sum_vecMulVec_conjTranspose hbio B C hzne]
  have hzk_pow : (z - Λ k) ^ (-1 : ℤ) = (z - Λ k)⁻¹ := by
    change (z - Λ k) ^ (-(1 : ℕ) : ℤ) = _; rw [_root_.zpow_neg, zpow_natCast, pow_one]
  change _ = (z - Λ k) ^ (-1 : ℤ) • g z
  rw [hzk_pow, smul_add, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1
  have hzk : z - Λ k ≠ 0 := sub_ne_zero.mpr hz_ne_k
  field_simp [hzk]

/-- For any `IsBiorthogonalPencil E A S T Λ` with `Function.Injective Λ`, `0 < δ`, and nonzero
rank-one residues `vecMulVec ((C * T).col k) (star ∘ (Bᴴ * S).col k) ≠ 0`, the ratio
`‖(z • E - A)⁻¹‖_op / (‖pencilTransfer E A B C z‖ + δ)` is uniformly bounded on all of `ℂ`. -/
theorem exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer_of_isBiorthogonalPencil
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {E A S T : Matrix n n ℂ} {Λ : n → ℂ} (hbio : IsBiorthogonalPencil E A S T Λ)
    (hΛ : Function.Injective Λ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (hres : ∀ k : n, vecMulVec ((C * T).col k) (fun j ↦ star ((Bᴴ * S).col k j)) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ≥ 0, ∀ z : ℂ,
      (@Norm.norm (Matrix n n ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ K := by
  refine exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer (B := B) (C := C)
    hbio.isUnit_E hδ fun μ hdet ↦ ?_
  obtain ⟨k, rfl⟩ := (det_sub_eq_zero_iff_exists_eq_of_isBiorthogonalPencil hbio μ).mp hdet
  rw [meromorphicOrderAt_pencilTransfer_of_isBiorthogonalPencil hbio hΛ B C hres k,
    rootMultiplicity_pencilCharPoly_of_isBiorthogonalPencil hbio hΛ k]; simp

/-- Higher-order (`ν = 2`) non-diagonalizable `2 × 2` Jordan block instantiation: for any `μ₀ : ℂ`,
with `E = 1`, `A = ![![μ₀, 1], ![0, μ₀]]`, `B = ![![0], ![1]]`, `C = ![![1, 0]]`, we have
`pencilTransfer E A B C z = ![![(z - μ₀)⁻¹ ^ 2]]` for `z ≠ μ₀`, algebraic multiplicity `2`, and
`meromorphicOrderAt (pencilTransfer E A B C) μ₀ = (-2 : ℤ)`. -/
theorem rootMultiplicity_and_meromorphicOrderAt_jordan_fin_two (μ₀ : ℂ) :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![μ₀, 1], ![0, μ₀]]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
    (∀ μ : ℂ, (μ • E - A).det = 0 ↔ μ = μ₀) ∧ (pencilCharPoly E A).rootMultiplicity μ₀ = 2 ∧
      meromorphicOrderAt (pencilTransfer E A B C) μ₀ = (-2 : ℤ) := by
  intro E A B C
  have hpoly : pencilCharPoly E A = (Polynomial.X - Polynomial.C μ₀) ^ 2 := by
    refine Polynomial.funext fun z ↦ ?_
    rw [eval_pencilCharPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Matrix.det_fin_two]; simp [E, A, pow_two]
  have hdet : ∀ μ : ℂ, (μ • E - A).det = 0 ↔ μ = μ₀ := fun μ ↦ by
    rw [← eval_pencilCharPoly, hpoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, pow_eq_zero_iff (by norm_num), sub_eq_zero]
  have hmult : (pencilCharPoly E A).rootMultiplicity μ₀ = 2 := by
    rw [hpoly]
    have hle : ((Polynomial.X - Polynomial.C μ₀) ^ 2).rootMultiplicity μ₀ ≤ 2 := by
      rw [Polynomial.rootMultiplicity_le_iff (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero μ₀))]
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hq; exact (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero μ₀)) hq
      have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero μ₀)) hq0,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    exact le_antisymm hle ((Polynomial.le_rootMultiplicity_iff
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero μ₀))).mpr dvd_rfl)
  have hH_eq : ∀ z : ℂ, z ≠ μ₀ →
      pencilTransfer E A B C z = (z - μ₀) ^ (-2 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    fun z hz ↦ by
    have hz_sub : z - μ₀ ≠ 0 := sub_ne_zero.mpr hz
    have hinv_eq : (z • E - A)⁻¹ =
        Matrix.of ![![ (z - μ₀)⁻¹, ((z - μ₀) ^ 2)⁻¹ ], ![ 0, (z - μ₀)⁻¹ ]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, E, A, mul_inv_cancel₀ hz_sub]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, E, A]; field_simp [hz_sub]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, E, A]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, E, A, mul_inv_cancel₀ hz_sub]
    rw [pencilTransfer_def, hinv_eq]; ext i j; fin_cases i; fin_cases j
    change (C * Matrix.of ![![ (z - μ₀)⁻¹, ((z - μ₀) ^ 2)⁻¹ ], ![ 0, (z - μ₀)⁻¹ ]] * B) 0 0 =
      ((z - μ₀) ^ (-2 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, B, C]
    have hzpow : (z - μ₀) ^ (-2 : ℤ) = ((z - μ₀) ^ 2)⁻¹ := by
      change (z - μ₀) ^ (-(2 : ℕ) : ℤ) = _; rw [_root_.zpow_neg, zpow_natCast]
    rw [hzpow]; ring
  have hord : meromorphicOrderAt (pencilTransfer E A B C) μ₀ = (-2 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff (meromorphicAt_pencilTransfer E A B C
      (pencilCharPoly_ne_zero isUnit_one) μ₀)]
    exact ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦ hH_eq z hz)⟩
  exact ⟨hdet, hmult, hord⟩

/-- Uniform spectral-norm bound instantiated on the `ν = 2` Jordan block descriptor system. -/
theorem exists_uniform_bound_jordan_fin_two (μ₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![μ₀, 1], ![0, μ₀]]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 0]]
    ∃ K ≥ 0, ∀ z : ℂ,
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + δ) ≤ K := by
  intro E A B C
  obtain ⟨hdet, hmult, hord⟩ := rootMultiplicity_and_meromorphicOrderAt_jordan_fin_two μ₀
  refine exists_uniform_bound_l2_opNorm_inv_div_pencilTransfer (B := B) (C := C)
    isUnit_one hδ fun μ hμ ↦ ?_
  obtain rfl := (hdet μ).mp hμ; rw [hord, hmult]; rfl

end Instantiations

/-! ### 3. Sharpness Counterexamples and Asymptotic `δ` Regimes -/

section SharpnessAndAsymptotics

open scoped Matrix.Norms.Frobenius

/-- **Pole-cancellation sharpness**: for the `2 × 2` system `E = 1`, `A = diag(0, 1)`,
`B = ![0, 1]ᵀ`, `C = ![1, 1]`, `μ = 0` is an eigenvalue of `(A, E)` canceled in
`H(z) = (z - 1)⁻¹`, and the spectral-norm ratio `‖(zE - A)⁻¹‖_op / (‖H(z)‖_F + 1)` is unbounded
above near `z = 0`. -/
theorem not_bddAbove_l2_opNorm_inv_div_pencilTransfer_pole_cancel :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
    ((0 : ℂ) • E - A).det = 0 ∧
      (∀ z : ℂ, z ≠ 0 → z ≠ 1 → pencilTransfer E A B C z = Matrix.of ![![ (z - 1)⁻¹ ]]) ∧
      ¬ BddAbove (Set.range fun z : ℂ ↦
        (@Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm
          (z • E - A)⁻¹) / (‖pencilTransfer E A B C z‖ + 1)) := by
  intro E A B C
  have hdet0 : ((0 : ℂ) • E - A).det = 0 := by simp [E, A]
  have hinv_diag : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      (z • E - A)⁻¹ = Matrix.diagonal ![z⁻¹, (z - 1)⁻¹] := fun z hz0 hz1 ↦ by
    have hdiag : z • E - A = Matrix.diagonal ![z, z - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, A]
    rw [hdiag]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hz0, sub_ne_zero.mpr hz1]
  have hH_eq : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      pencilTransfer E A B C z = Matrix.of ![![ (z - 1)⁻¹ ]] := fun z hz0 hz1 ↦ by
    rw [pencilTransfer_def, hinv_diag z hz0 hz1]; ext i j; fin_cases i; fin_cases j
    change (C * Matrix.diagonal ![z⁻¹, (z - 1)⁻¹] * B) 0 0 = (z - 1)⁻¹
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, B, C]
  refine ⟨hdet0, hH_eq, fun ⟨M, hM⟩ ↦ ?_⟩
  let N : ℕ := Nat.floor (4 * max 0 M) + 3
  have hN_ge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  let z : ℂ := (((N : ℝ)⁻¹ : ℝ) : ℂ)
  have hz_norm : ‖z‖ = (N : ℝ)⁻¹ := by
    dsimp only [z]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz0 : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
  have hz1 : z ≠ 1 := fun h ↦ by
    have : (N : ℝ) = 1 := inv_eq_one.mp (Complex.ofReal_injective (by simpa [z] using h)); linarith
  have hop : (N : ℝ) ≤ @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ)
      instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹ := by
    rw [hinv_diag z hz0 hz1, Matrix.l2_opNorm_diagonal]
    simpa [Matrix.cons_val_zero, norm_inv, hz_norm, inv_inv] using
      norm_le_pi_norm ![z⁻¹, (z - 1)⁻¹] 0
  have hH_norm : ‖pencilTransfer E A B C z‖ ≤ 2 := by
    rw [hH_eq z hz0 hz1]
    have h1 : ‖Matrix.of ![![ (z - 1)⁻¹ ]]‖ = ‖(z - 1)⁻¹‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [frobenius_norm_sq_eq_sum_normSq]; simp [Complex.normSq_eq_norm_sq])
    rw [h1, norm_inv]
    have hsub_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have hz_le : ‖z‖ ≤ 1 / 2 := by
        rw [hz_norm]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      have htri := norm_sub_norm_le (1 : ℂ) z; rw [norm_one, norm_sub_rev] at htri; linarith
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hratio : (N : ℝ) / 3 ≤
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) instL2OpNormedAddCommGroup.toNorm (z • E - A)⁻¹) /
        (‖pencilTransfer E A B C z‖ + 1) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
      (div_le_div_of_nonneg_right hop (by positivity))
  have hN_gt : 3 * max 0 M < (N : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (4 * max 0 M)
    have hN_cast : (N : ℝ) = (Nat.floor (4 * max 0 M) : ℝ) + 3 := by
      change ((Nat.floor (4 * max 0 M) + 3 : ℕ) : ℝ) = _; push_cast; rfl
    linarith [le_max_left (0 : ℝ) M]
  linarith [hratio.trans (hM ⟨z, rfl⟩), le_max_right (0 : ℝ) M]

private lemma fin2_diag_inv {z : ℂ} (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![1, -1])⁻¹ =
      Matrix.diagonal ![(z - 1)⁻¹, (z + 1)⁻¹] := by
  have hdiag : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![1, -1] =
      Matrix.diagonal ![z - 1, z + 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]; refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
  have hz_add : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_ne_zero.mpr hz1, hz_add]

private lemma fin2_defect_values :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    let z_nodes : Fin 2 → ℂ := ![2, 3]
    let q : Fin 2 → ℂ := ![1, 1]
    (∀ j, IsUnit (z_nodes j • E - A)) ∧
      barycentricStateDefect E A B z_nodes q 0 0 = 3 / 2 ∧
      barycentricStateDefect E A B z_nodes q 1 0 = 7 / 12 := by
  intro E A B z_nodes q
  have hreg : ∀ j, IsUnit (z_nodes j • E - A) := fun j ↦ by
    have hdiag : ∀ z : ℂ, z ≠ 1 → z ≠ -1 → IsUnit (z • E - A) := fun z hz1 hzm1 ↦ by
      have hd : z • E - A = Matrix.diagonal ![z - 1, z + 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [E, A]
      rw [hd, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
      exact IsUnit.mul (Ne.isUnit (sub_ne_zero.mpr hz1))
        (Ne.isUnit (fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)))
    fin_cases j
    · exact hdiag 2 (by norm_num) (by norm_num)
    · exact hdiag 3 (by norm_num) (by norm_num)
  have hg2 : stateTransfer E A B 2 0 0 = 1 ∧ stateTransfer E A B 2 1 0 = 1 / 3 := by
    rw [stateTransfer_def, fin2_diag_inv (z := 2) (by norm_num) (by norm_num)]
    constructor <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, B]
  have hg3 : stateTransfer E A B 3 0 0 = 1 / 2 ∧ stateTransfer E A B 3 1 0 = 1 / 4 := by
    rw [stateTransfer_def, fin2_diag_inv (z := 3) (by norm_num) (by norm_num)]
    constructor <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, B]
  refine ⟨hreg, ?_⟩
  rw [barycentricStateDefect_apply, Fin.sum_univ_two, barycentricStateDefect_apply,
    Fin.sum_univ_two]
  simp only [E, z_nodes, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul, one_mul]
  rw [hg2.1, hg2.2, hg3.1, hg3.2]; constructor <;> norm_num

private lemma fin2_continuousOn_inv :
    ContinuousOn (fun z : ℂ ↦
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![1, -1])⁻¹)
      (Metric.ball 0 (1 / 2)) :=
  continuousOn_pencil_inv 1 (Matrix.diagonal ![1, -1]) fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz
    have hzm1 : z ≠ -1 := fun h ↦ by subst h; norm_num at hz
    have hd : z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![1, -1] =
        Matrix.diagonal ![z - 1, z + 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hd, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]
    exact IsUnit.mul (Ne.isUnit (sub_ne_zero.mpr hz1))
      (Ne.isUnit (fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)))

/-- **`δ = 0` unboundedness near a transmission zero of `H`**: for the general-position `2 × 2`
system `E = 1`, `A = diag(1, -1)`, `B = ![1, 1]ᵀ`, `C = ![1, 1]`, `H(z) = 2z / (z² - 1)` has a
transmission zero at `z₀ = 0`, and with regular nodes `z_nodes = ![2, 3]` and `q = ![1, 1]`, the
`δ = 0` condition factor `outputConditionFactor E A B C 0 (barycentricStateDefect E A B z_nodes q)`
tends to `+∞` along `𝓝[≠] 0` and is unbounded above on `ℂ`. -/
theorem tendsto_and_not_bddAbove_outputConditionFactor_zero_delta :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
    let z_nodes : Fin 2 → ℂ := ![2, 3]
    let q : Fin 2 → ℂ := ![1, 1]
    (∀ j, IsUnit (z_nodes j • E - A)) ∧ pencilTransfer E A B C 0 = 0 ∧
      Tendsto (outputConditionFactor E A B C 0 (barycentricStateDefect E A B z_nodes q))
        (𝓝[≠] 0) atTop ∧
      ¬ BddAbove (Set.range
        (outputConditionFactor E A B C 0 (barycentricStateDefect E A B z_nodes q))) := by
  intro E A B C z_nodes q
  obtain ⟨hreg, hdef0, hdef1⟩ := fin2_defect_values
  have hH_entry : ∀ z : ℂ, z ≠ 1 → z ≠ -1 →
      pencilTransfer E A B C z 0 0 = (z - 1)⁻¹ + (z + 1)⁻¹ := fun z hz1 hzm1 ↦ by
    rw [pencilTransfer_apply, fin2_diag_inv hz1 hzm1]
    change (C * Matrix.diagonal ![(z - 1)⁻¹, (z + 1)⁻¹] * B) 0 0 = (z - 1)⁻¹ + (z + 1)⁻¹
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, B, C]
  have hH0 : pencilTransfer E A B C 0 = 0 := by
    ext i j; fin_cases i; fin_cases j; change pencilTransfer E A B C 0 0 0 = 0
    rw [hH_entry 0 (by norm_num) (by norm_num)]; norm_num
  have hnum0_ne : (C * ((0 : ℂ) • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q) 0 0 ≠ 0 := by
    rw [fin2_diag_inv (z := 0) (by norm_num) (by norm_num)]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, C, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
    rw [hdef0, hdef1]; norm_num
  have hnum_ne : C * ((0 : ℂ) • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q ≠ 0 := fun h0 ↦
    hnum0_ne (congrFun (congrFun h0 0) 0)
  have hinv_cont : ContinuousAt (fun z : ℂ ↦ (z • E - A)⁻¹) 0 :=
    fin2_continuousOn_inv.continuousAt (Metric.ball_mem_nhds 0 (by norm_num))
  let D : Matrix (Fin 2) (Fin 1) ℂ := barycentricStateDefect E A B z_nodes q
  have hclm_cont : ∀ (M : Matrix (Fin 2) (Fin 1) ℂ),
      Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ C * X * M) := fun M ↦
    let gL : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 1) (Fin 2) ℂ := LinearMap.mkContinuous
      { toFun := (C * ·), map_add' := Matrix.mul_add C, map_smul' := Matrix.mul_smul C }
      ‖C‖ (Matrix.frobenius_norm_mul C)
    let gR : Matrix (Fin 1) (Fin 2) ℂ →L[ℂ] Matrix (Fin 1) (Fin 1) ℂ := LinearMap.mkContinuous
      { toFun := (· * M), map_add' := fun X Y ↦ Matrix.add_mul X Y M,
        map_smul' := fun c X ↦ Matrix.smul_mul c X M }
      ‖M‖ (fun X ↦ (Matrix.frobenius_norm_mul X M).trans (mul_comm _ _).le)
    (gR.comp gL).continuous
  have hnum_cont : ContinuousAt (fun z : ℂ ↦ ‖C * (z • E - A)⁻¹ * D‖) 0 :=
    ((hclm_cont D).continuousAt.comp hinv_cont).norm
  have hH_cont : ContinuousAt (fun z : ℂ ↦ pencilTransfer E A B C z) 0 :=
    (hclm_cont B).continuousAt.comp hinv_cont
  have hH_ne_nhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < ‖pencilTransfer E A B C z‖ := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_mem_nhdsWithin] with z hz_ball hz0
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz_ball
    have hzm1 : z ≠ -1 := fun h ↦ by subst h; norm_num at hz_ball
    rw [norm_pos_iff]; intro h0
    have h00 : pencilTransfer E A B C z 0 0 = 0 := congrFun (congrFun h0 0) 0
    rw [hH_entry z hz1 hzm1] at h00
    have hsum : (2 : ℂ) * z = 0 := by
      have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have h2 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
      have hmul := congrArg (· * ((z - 1) * (z + 1))) h00
      have hLHS : ((z - 1)⁻¹ + (z + 1)⁻¹) * ((z - 1) * (z + 1)) = (z + 1) + (z - 1) := by
        rw [add_mul, ← mul_assoc, inv_mul_cancel₀ h1, one_mul, mul_left_comm,
          inv_mul_cancel₀ h2, mul_one]
      rw [hLHS, zero_mul] at hmul; linear_combination hmul
    exact hz0 ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
  have htend_inv : Tendsto (fun z : ℂ ↦ (‖pencilTransfer E A B C z‖ + 0)⁻¹) (𝓝[≠] 0) atTop := by
    have hnorm0 : Tendsto (fun z : ℂ ↦ ‖pencilTransfer E A B C z‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [hH0, norm_zero] using hH_cont.norm.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun z : ℂ ↦ ‖pencilTransfer E A B C z‖⁻¹) (𝓝[≠] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hnorm0, hH_ne_nhds⟩)
    simpa only [add_zero] using hcomp
  have htend : Tendsto (outputConditionFactor E A B C 0 D) (𝓝[≠] 0) atTop := by
    have hcon : outputConditionFactor E A B C 0 D =
        fun z : ℂ ↦ ‖C * (z • E - A)⁻¹ * D‖ * (‖pencilTransfer E A B C z‖ + 0)⁻¹ := by
      ext z; rw [outputConditionFactor_def, div_eq_mul_inv]
    rw [hcon]
    exact (hnum_cont.mono_left nhdsWithin_le_nhds).pos_mul_atTop
      (norm_pos_iff.mpr hnum_ne) htend_inv
  refine ⟨hreg, hH0, htend, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := (htend.eventually (eventually_gt_atTop M)).exists; exact hz.not_ge (hM ⟨z, rfl⟩)

variable {p m : Type*} [Fintype p] [Fintype m]

private lemma tendsto_div_add_atTop (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun δ : ℝ ↦ δ / (a + δ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun δ : ℝ ↦ a * δ⁻¹ + 1) atTop (𝓝 (a * 0 + 1)) :=
    (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  refine (by simpa only [inv_one] using hinv.inv₀ one_ne_zero :
    Tendsto (fun δ : ℝ ↦ (a * δ⁻¹ + 1)⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have hden : a + δ ≠ 0 := (add_pos_of_nonneg_of_pos ha hδ).ne'; field_simp [hδ.ne', hden]

/-- Scaling equivalence for the termination threshold in the large-`δ` regime: for `0 < δ`,
`adjustedRelError H_surr H δ z < tol` iff `δ * adjustedRelError H_surr H δ z < δ * tol`. -/
theorem adjustedRelError_lt_iff_mul_lt_mul (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) (tol : ℝ) :
    adjustedRelError H_surr H δ z < tol ↔ δ * adjustedRelError H_surr H δ z < δ * tol :=
  (mul_lt_mul_iff_right₀ hδ).symm

/-- **`δ → ∞` absolute-error asymptotic regime**: for any `H_surr, H : ℂ → Matrix p m ℂ` and any
frequency `z : ℂ`, `δ * adjustedRelError H_surr H δ z → ‖H_surr z - H z‖` as `δ → ∞`. -/
theorem tendsto_mul_adjustedRelError_atTop (H_surr H : ℂ → Matrix p m ℂ) (z : ℂ) :
    Tendsto (fun δ : ℝ ↦ δ * adjustedRelError H_surr H δ z) atTop (𝓝 ‖H_surr z - H z‖) := by
  have h := (tendsto_div_add_atTop ‖H z‖ (norm_nonneg _)).mul_const ‖H_surr z - H z‖
  rw [one_mul] at h; exact h.congr fun δ ↦ by rw [adjustedRelError_def]; ring

/-- **`δ → ∞` absolute condition factor asymptotic regime**: for any descriptor system
`(E, A, B, C)`, any defect `B_tilde : Matrix n m ℂ`, and any frequency `z : ℂ`,
`δ * outputConditionFactor E A B C δ B_tilde z → ‖C * (z • E - A)⁻¹ * B_tilde‖` as `δ → ∞`. -/
theorem tendsto_mul_outputConditionFactor_atTop {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (B_tilde : Matrix n m ℂ) (z : ℂ) :
    Tendsto (fun δ : ℝ ↦ δ * outputConditionFactor E A B C δ B_tilde z) atTop
      (𝓝 ‖C * (z • E - A)⁻¹ * B_tilde‖) := by
  have h := (tendsto_div_add_atTop ‖pencilTransfer E A B C z‖ (norm_nonneg _)).mul_const
    ‖C * (z • E - A)⁻¹ * B_tilde‖
  rw [one_mul] at h; exact h.congr fun δ ↦ by rw [outputConditionFactor_def]; ring

/-- **Pole unboundedness of the `δ → ∞` limiting absolute condition factor**: on a concrete `Fin 2`
descriptor system with regular nodes `z_nodes = ![2, 3]` and weights `q = ![1, 1]`, the limiting
absolute condition factor `z ↦ ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖` blows
up to `+∞` along `𝓝[≠] 1` and is unbounded above on `ℂ`. -/
theorem tendsto_and_not_bddAbove_absConditionFactor_pole :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![1, 1]]
    let z_nodes : Fin 2 → ℂ := ![2, 3]
    let q : Fin 2 → ℂ := ![1, 1]
    (∀ j, IsUnit (z_nodes j • E - A)) ∧
      Tendsto (fun z : ℂ ↦ ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖)
        (𝓝[≠] 1) atTop ∧
      ¬ BddAbove (Set.range fun z : ℂ ↦
        ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖) := by
  intro E A B C z_nodes q
  obtain ⟨hreg, hdef0, hdef1⟩ := fin2_defect_values
  have htend : Tendsto (fun z : ℂ ↦ ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖)
      (𝓝[≠] 1) atTop := by
    have hnorm_eq : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖ =
          ‖(3 / 2 : ℂ) / (z - 1) + (7 / 12 : ℂ) / (z + 1)‖ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 zero_lt_one),
        eventually_mem_nhdsWithin] with z hz_ball hz1
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball
      have hzm1 : z ≠ -1 := fun h ↦ by subst h; norm_num at hz_ball
      rw [fin2_diag_inv hz1 hzm1]
      have h1x1 : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, ‖M‖ = ‖M 0 0‖ := fun M ↦
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [frobenius_norm_sq_eq_sum_normSq]; simp [Complex.normSq_eq_norm_sq])
      rw [h1x1]; congr 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, C, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add, one_mul]
      rw [hdef0, hdef1]; ring
    have hsub_tend : Tendsto (fun z : ℂ ↦ ‖z - 1‖⁻¹) (𝓝[≠] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_id.sub continuous_const).norm.continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds : Tendsto (fun z : ℂ ↦ ‖z - 1‖) (𝓝[≠] 1) (𝓝 ‖(1 : ℂ) - 1‖)),
          eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun z hz ↦
            norm_pos_iff.mpr (sub_ne_zero.mpr hz))⟩)
    have htail : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ‖(7 / 12 : ℂ) / (z + 1)‖ ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 1 zero_lt_one)] with z hz_ball
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball
      have hzp1 : 1 ≤ ‖z + 1‖ := by
        have htri := norm_sub_norm_le (2 : ℂ) (1 - z)
        have heq : (2 : ℂ) - (1 - z) = z + 1 := by ring
        rw [heq, norm_sub_rev] at htri; norm_num at htri; linarith
      rw [norm_div]; exact div_le_one_of_le₀ (by norm_num; linarith) (by positivity)
    have hlow : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        (3 / 2 : ℝ) * ‖z - 1‖⁻¹ - 1 ≤
          ‖C * (z • E - A)⁻¹ * barycentricStateDefect E A B z_nodes q‖ := by
      filter_upwards [hnorm_eq, htail] with z hz_eq _
      rw [hz_eq]
      have htri := norm_sub_norm_le ((3 / 2 : ℂ) / (z - 1)) (-((7 / 12 : ℂ) / (z + 1)))
      rw [sub_neg_eq_add, norm_neg, norm_div] at htri
      have h32 : ‖(3 / 2 : ℂ)‖ / ‖z - 1‖ = (3 / 2 : ℝ) * ‖z - 1‖⁻¹ := by
        rw [div_eq_mul_inv]; norm_num
      linarith
    exact tendsto_atTop_mono' (𝓝[≠] 1) hlow
      (tendsto_atTop_add_const_right (𝓝[≠] 1) (-1) (hsub_tend.const_mul_atTop (by norm_num)))
  refine ⟨hreg, htend, fun ⟨M, hM⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := (htend.eventually (eventually_gt_atTop M)).exists; exact hz.not_ge (hM ⟨z, rfl⟩)

end SharpnessAndAsymptotics

end Papers.arxiv_2303_01015
