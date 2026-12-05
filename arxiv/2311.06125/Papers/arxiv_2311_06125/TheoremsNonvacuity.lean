module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauline Kergus, Ion Victor Gosea, Mihaly
   Petreczky, "Loewner functions for bilinear systems", arXiv:2311.06125v2,
   https://arxiv.org/abs/2311.06125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06125.CanonicalBilinear

/-!
# End-to-End Theorems Non-Vacuity for Canonical Complex Bilinear Witness

This module establishes the end-to-end non-vacuity witness
`canonicalComplexBilinearSystem_theorems_nonvacuity` on `canonicalComplexBilinearSystem`
(`arXiv:2311.06125v2`), simultaneously instantiating all hypotheses and full conclusions of
Theorems 1, 2 (plus Eqs. (25) and (30)), 3 ($\kappa = 1$), 4 ($\kappa = 1$ and $\kappa = 2$), and 6
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_06125.canonicalComplexBilinearSystem_theorems_nonvacuity`: simultaneous
  non-vacuity witness for Theorems 1–4 and 6 at $\lambda = i$, $\mu = -i$ (and
  $M = \mathrm{diag}(-i, -2i)$, $L = [1, 1]^T$ for Theorem 6).

## Source correspondence

- `main.tex`, lines 109–690 (`arXiv:2311.06125v2`).
-/

namespace Papers.arxiv_2311_06125

open Matrix FormalMultilinearSeries
open scoped Matrix ENNReal Topology

public section

private lemma canon_norm_imag_add_pos_inv_le (t c : ℝ) (hc : 0 < c) :
    ‖((t : ℂ) * Complex.I + (c : ℂ))⁻¹‖ ≤ 1 / c := by
  have hge : c ≤ ‖(t : ℂ) * Complex.I + (c : ℂ)‖ := by
    have hre : ((t : ℂ) * Complex.I + (c : ℂ)).re = c := by simp
    simpa [hre, abs_of_pos hc] using Complex.abs_re_le_norm ((t : ℂ) * Complex.I + (c : ℂ))
  rw [norm_inv, one_div]; exact inv_anti₀ hc hge

private lemma canon_norm_imag_ge_inv_le {z : ℂ} {c : ℝ} (hc : 0 < c) (him : c ≤ |z.im|) :
    ‖z⁻¹‖ ≤ 1 / c := by
  rw [norm_inv, one_div]; exact inv_anti₀ hc (him.trans (Complex.abs_im_le_norm z))

private lemma canon_norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans (by linarith)

private lemma canon_mat1_inv {M : Matrix (Fin 1) (Fin 1) ℂ} (h : M 0 0 ≠ 0) :
    M⁻¹ = !![(M 0 0)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, h]

private lemma canon_series_loewnerFun_inv {ζ_r : Fin 1 → ℂ}
    (hζ : ζ_r ∈ Metric.ball (0 : Fin 1 → ℂ) (1 / 4)) :
    let L_fun := loewnerFun (canonicalComplexBilinearSystem.controllabilitySeries Complex.I 1)
      (canonicalComplexBilinearSystem.observabilityLinear (-Complex.I) 1)
    let J_inv : (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) := fun w ↦
      ContinuousLinearMap.pi fun _ ↦
        (deriv (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) (w 0))⁻¹ •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    (J_inv ζ_r).comp (fderiv ℂ L_fun ζ_r) = .id ℂ (Fin 1 → ℂ) ∧
      (fderiv ℂ L_fun ζ_r).comp (J_inv ζ_r) = .id ℂ (Fin 1 → ℂ) := by
  intro L_fun J_inv
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  set c₁ : ℂ := -((-Complex.I + 1)⁻¹ * (Complex.I + 1)⁻¹)
  set c₂ : ℂ := -((-Complex.I + 1)⁻¹ * (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹)
  let g : ℂ → ℂ := fun z ↦ c₁ * z + c₂ * z ^ 2
  have hL_eq : L_fun = fun w : Fin 1 → ℂ ↦ fun _ : Fin 1 ↦ g (w 0) := by
    ext w i; fin_cases i
    dsimp only [L_fun]
    rw [loewnerFun_apply, Pi.neg_apply, BilinearSystem.observabilityLinear_apply,
      canonicalComplexBilinearSystem_pencil_inv _ hmu1 hmu2,
      canonicalComplexBilinearSystem_controllabilitySeries_eq_poly _ _ h1 h2 h21 h22,
      canonicalComplexBilinearSystem_phiCoeff_one _ _ h1 h2,
      canonicalComplexBilinearSystem_phiCoeff_two _ _ h1 h2 h21 h22]
    simp [canonicalComplexBilinearSystem_C, Matrix.vecMul, dotProduct, Fin.sum_univ_two, g, c₁, c₂]
    ring
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (c₁ + 2 * c₂ * z) z := fun z ↦ by
    convert ((hasDerivAt_id z).const_mul c₁).add
      (((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul c₂) using 1
    · ext t; simp [g, sq]
    · simp; ring
  have hderiv_val : deriv (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) (ζ_r 0) = c₁ + 2 * c₂ * ζ_r 0 := by
    rw [show (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) = g from funext fun z ↦ by simp [hL_eq],
      (hg_deriv (ζ_r 0)).deriv]
  have hd_ne : deriv (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) (ζ_r 0) ≠ 0 := by
    rw [hderiv_val, show c₁ + 2 * c₂ * ζ_r 0 = -(-Complex.I + 1)⁻¹ *
        ((Complex.I + 1)⁻¹ + 2 * (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹ * ζ_r 0) by
      dsimp [c₁, c₂]; ring]
    refine mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hmu1)) fun hsum ↦ ?_
    have hI1 : (1 / 2 : ℝ) ≤ ‖(Complex.I + 1)⁻¹‖ := by
      rw [norm_inv, one_div]
      exact inv_anti₀ (norm_pos_iff.mpr h1) ((norm_add_le _ _).trans (by simp; norm_num))
    have h21' : ‖(2 * Complex.I + 1)⁻¹‖ ≤ 1 / 2 := canon_norm_imag_ge_inv_le (by norm_num) (by simp)
    have h12' : ‖(Complex.I + 2)⁻¹‖ ≤ 1 / 2 := by
      simpa using canon_norm_imag_add_pos_inv_le 1 2 two_pos
    have hz : ‖ζ_r 0‖ < 1 / 4 :=
      lt_of_le_of_lt (norm_le_pi_norm ζ_r 0) (by simpa [mem_ball_zero_iff] using hζ)
    have hmul : ‖2 * (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_mul, show (‖(2 : ℂ)‖ : ℝ) = 2 by norm_num]
      nlinarith [norm_nonneg (2 * Complex.I + 1)⁻¹, norm_nonneg (Complex.I + 2)⁻¹]
    have hsmall : ‖2 * (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹ * ζ_r 0‖ < 1 / 8 := by
      rw [norm_mul]; nlinarith [norm_nonneg (ζ_r 0),
        norm_nonneg (2 * (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹)]
    have heq := congrArg norm (eq_neg_of_add_eq_zero_right hsum)
    rw [norm_neg] at heq; linarith
  have hfd : HasFDerivAt L_fun (ContinuousLinearMap.pi fun _ : Fin 1 ↦
      (deriv (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) (ζ_r 0)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0) ζ_r := by
    have hpi : HasFDerivAt (fun w : Fin 1 → ℂ ↦ fun _ : Fin 1 ↦ g (w 0))
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (c₁ + 2 * c₂ * ζ_r 0) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0) ζ_r := by
      refine hasFDerivAt_pi.mpr fun _ ↦ ?_
      have hc := (hg_deriv (ζ_r 0)).hasFDerivAt.comp ζ_r
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt
      have hsm : (ContinuousLinearMap.toSpanSingleton ℂ (c₁ + 2 * c₂ * ζ_r 0)).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0) =
          (c₁ + 2 * c₂ * ζ_r 0) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0 := by
        ext v; simp [mul_comm]
      rwa [hsm] at hc
    rwa [← hL_eq, ← hderiv_val] at hpi
  rw [hfd.fderiv]; constructor <;>
  · ext v i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp [J_inv, hd_ne]

private lemma canon_blf1_spec :
    let bil := canonicalComplexBilinearSystem
    let blf₁ := bil.blfReducedSystem (momentMatchingLeftTuple (-Complex.I))
      (momentMatchingRightTuple (κ := 1) Complex.I)
    let red₁ := blf₁.toStandard
    blf₁.E 0 0 = (-Complex.I + 1)⁻¹ * (Complex.I + 1)⁻¹ ∧
      blf₁.A 0 0 = -((-Complex.I + 1)⁻¹ * (Complex.I + 1)⁻¹) ∧
      IsUnit blf₁.E.det ∧ red₁.A = !![-1] ∧
      red₁.N 0 0 = (Complex.I + 1) * (Complex.I + 2)⁻¹ ∧
      red₁.B 0 = Complex.I + 1 ∧ red₁.C 0 = (Complex.I + 1)⁻¹ := by
  intro bil blf₁ red₁
  obtain ⟨h1, h2, _, _, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hE : blf₁.E 0 0 = (-Complex.I + 1)⁻¹ * (Complex.I + 1)⁻¹ := by
    dsimp only [blf₁, bil]
    simp only [BilinearSystem.blfReducedSystem_E, canonicalComplexBilinearSystem_E_eq_one,
      Matrix.mul_one, Matrix.mul_apply, BilinearSystem.observabilityMatrix_apply,
      BilinearSystem.reachabilityMatrix_apply, momentMatchingLeftTuple_apply,
      momentMatchingRightTuple_apply, Fin.val_zero, zero_add, descendingMultiples_one,
      BilinearSystem.observabilityVec_singleton, BilinearSystem.reachabilityVec_singleton,
      BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2]
    simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_B,
      Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA : blf₁.A 0 0 = -((-Complex.I + 1)⁻¹ * (Complex.I + 1)⁻¹) := by
    dsimp only [blf₁, bil]
    simp only [BilinearSystem.blfReducedSystem_A, Matrix.mul_apply,
      BilinearSystem.observabilityMatrix_apply, BilinearSystem.reachabilityMatrix_apply,
      momentMatchingLeftTuple_apply, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
      descendingMultiples_one, BilinearSystem.observabilityVec_singleton,
      BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2]
    simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_A,
      canonicalComplexBilinearSystem_B, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hN : blf₁.N 0 0 = (-Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹ := by
    dsimp only [blf₁, bil]
    simp only [BilinearSystem.blfReducedSystem_N, BilinearSystem.blfT_apply,
      momentMatchingLeftTuple_apply, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
      descendingMultiples_one, BilinearSystem.observabilityVec_singleton,
      BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
      canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2]
    simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_N,
      canonicalComplexBilinearSystem_B, Matrix.vecMul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hB : blf₁.B 0 = (-Complex.I + 1)⁻¹ := by
    dsimp only [blf₁, bil]
    simp only [BilinearSystem.blfReducedSystem_B, BilinearSystem.blfV_apply,
      momentMatchingLeftTuple_apply, BilinearSystem.observabilityVec_singleton,
      BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2]
    simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_B,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hC : red₁.C 0 = (Complex.I + 1)⁻¹ := by
    dsimp only [red₁, blf₁, bil]
    simp only [BilinearSystem.toStandard_C, BilinearSystem.blfReducedSystem_C,
      BilinearSystem.blfW_apply, momentMatchingRightTuple_apply, Fin.val_zero, zero_add,
      descendingMultiples_one, BilinearSystem.generalizedTransferFun_singleton,
      BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
      canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2]
    simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_B,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet : IsUnit blf₁.E.det := by
    rw [Matrix.det_unique, Fin.default_eq_zero, hE]
    exact (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1)).isUnit
  have hEinv : blf₁.E⁻¹ = !![(-Complex.I + 1) * (Complex.I + 1)] := by
    rw [canon_mat1_inv (by rw [hE]; exact mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1)), hE]
    ext i j; fin_cases i; fin_cases j; simp [_root_.mul_inv_rev, mul_comm]
  refine ⟨hE, hA, hdet, ?_, ?_, ?_, hC⟩
  · ext i j; fin_cases i; fin_cases j; dsimp only [red₁]
    rw [BilinearSystem.toStandard_A]
    simp only [hEinv, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, hA]
    field_simp [hmu1, h1]
  · dsimp only [red₁]; rw [BilinearSystem.toStandard_N]
    simp only [hEinv, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.isValue, hN]; field_simp [hmu1]
  · dsimp only [red₁]; rw [BilinearSystem.toStandard_B]
    simp only [hEinv, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, Fin.isValue, hB]; field_simp [hmu1]

private lemma canon_red1_pencil_isUnit (s : ℂ) (hs : s + 1 ≠ 0) :
    let blf₁ := canonicalComplexBilinearSystem.blfReducedSystem
      (momentMatchingLeftTuple (-Complex.I)) (momentMatchingRightTuple (κ := 1) Complex.I)
    let red₁ := blf₁.toStandard
    (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - red₁.A)⁻¹ = !![(s + 1)⁻¹] ∧
      IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - red₁.A).det ∧
      IsUnit (s • blf₁.E - blf₁.A).det := by
  intro blf₁ red₁
  have hmat : s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - red₁.A = !![s + 1] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.sub_apply, Matrix.smul_apply, canon_blf1_spec.2.2.2.1]; simp
  have hunit : IsUnit (s • (1 : Matrix (Fin 1) (Fin 1) ℂ) - red₁.A).det := by
    rw [hmat, Matrix.det_unique, Fin.default_eq_zero]; exact hs.isUnit
  exact ⟨by rw [hmat]; exact canon_mat1_inv (by simpa using hs),
    hunit, (blf₁.toStandard_pencil_det_isUnit canon_blf1_spec.2.2.1 s).mp hunit⟩

private lemma canon_red1_coeff_bounds :
    let red₁ := (canonicalComplexBilinearSystem.blfReducedSystem
      (momentMatchingLeftTuple (-Complex.I))
      (momentMatchingRightTuple (κ := 1) Complex.I)).toStandard
    (1 : ℝ≥0∞) ≤ (ofScalars ℂ (fun k ↦ red₁.phiCoeff Complex.I 1 k 0)).radius ∧
      (1 : ℝ≥0∞) ≤ (ofScalars ℂ (red₁.psiLeftCoeff Complex.I 1 (-Complex.I) 1)).radius ∧
      (1 : ℝ≥0∞) ≤ (ofScalars ℂ (red₁.psiRightCoeff Complex.I 1 (-Complex.I) 1)).radius := by
  intro red₁
  have hspec := canon_blf1_spec
  obtain ⟨h1, _, _, _, hmu1, _⟩ := canon_imag_res_ne_zero
  have hN_le : ‖red₁.N 0 0‖ ≤ 1 := by
    have hI1 : ‖Complex.I + 1‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    have hI2 : ‖(Complex.I + 2)⁻¹‖ ≤ 1 / 2 := by
      simpa using canon_norm_imag_add_pos_inv_le 1 2 two_pos
    rw [show red₁.N 0 0 = (Complex.I + 1) * (Complex.I + 2)⁻¹ from hspec.2.2.2.2.1, norm_mul]
    nlinarith [norm_nonneg (Complex.I + 1), norm_nonneg (Complex.I + 2)⁻¹]
  have hB : red₁.B 0 = Complex.I + 1 := hspec.2.2.2.2.2.1
  have hC : red₁.C 0 = (Complex.I + 1)⁻¹ := hspec.2.2.2.2.2.2
  have hC_le : ‖red₁.C 0‖ ≤ 1 := by
    rw [hC]; simpa using canon_norm_imag_add_pos_inv_le 1 1 one_pos
  have hmu_le : ‖(-Complex.I + 1)⁻¹‖ ≤ 1 := by
    simpa using canon_norm_imag_add_pos_inv_le (-1) 1 one_pos
  have hphi_le : ∀ k : ℕ, ‖red₁.phiCoeff Complex.I 1 k 0‖ ≤ 1 := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero =>
        rw [BilinearSystem.phiCoeff_one, one_smul, (canon_red1_pencil_isUnit Complex.I h1).1]
        simp [Matrix.mulVec, dotProduct, hB, inv_mul_cancel₀ h1]
      | succ m' =>
        have h_ne : (((m' + 2 : ℕ) : ℂ) * Complex.I + 1) ≠ 0 := by
          simpa using canon_nat_mul_I_add_pos_ne_zero (m' + 2) 1 one_pos
        rw [BilinearSystem.phiCoeff_succ_succ, one_smul,
          (canon_red1_pencil_isUnit (((m' + 2 : ℕ) : ℂ) * Complex.I) h_ne).1]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val_fin_one]
        exact canon_norm_mul_le_one
          (by simpa using canon_norm_imag_add_pos_inv_le (m' + 2) 1 one_pos)
          (canon_norm_mul_le_one hN_le ih)
  have hpsiL_le : ∀ k : ℕ, ‖red₁.psiLeftCoeff Complex.I 1 (-Complex.I) 1 k‖ ≤ 1 := by
    intro k; rcases k with _ | _ | m
    · simp
    · rw [BilinearSystem.psiLeftCoeff_one, (canon_red1_pencil_isUnit (-Complex.I) hmu1).1]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_fin_one, one_mul, norm_neg]
      rw [hC, hB, mul_right_comm (Complex.I + 1)⁻¹ (-Complex.I + 1)⁻¹ (Complex.I + 1),
        inv_mul_cancel₀ h1, one_mul]
      have hdiff0 : ‖(Complex.I - -Complex.I)⁻¹‖ ≤ 1 := by
        simpa using canon_norm_imag_ge_inv_le (z := Complex.I - -Complex.I) one_pos
          (by norm_num [Complex.sub_im, Complex.neg_im, Complex.I_im])
      exact canon_norm_mul_le_one hdiff0 hmu_le
    · rw [BilinearSystem.psiLeftCoeff_succ_succ, (canon_red1_pencil_isUnit (-Complex.I) hmu1).1]
      simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_fin_one, one_mul, norm_neg]
      have hdiff : ‖((((m + 2 : ℕ) : ℂ) * Complex.I - -Complex.I)⁻¹)‖ ≤ 1 := by
        simpa using canon_norm_imag_ge_inv_le
          (z := (((m + 2 : ℕ) : ℂ) * Complex.I - -Complex.I)) one_pos
          (by
            have him :
                ((((m + 2 : ℕ) : ℂ) * Complex.I - -Complex.I)).im = (m : ℝ) + 3 := by
              simp; ring
            rw [him, abs_of_nonneg (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) m])
      exact canon_norm_mul_le_one hdiff (canon_norm_mul_le_one (canon_norm_mul_le_one hC_le hmu_le)
        (canon_norm_mul_le_one hN_le (hphi_le (m + 1))))
  have hpsiR_le : ∀ k : ℕ, ‖red₁.psiRightCoeff Complex.I 1 (-Complex.I) 1 k‖ ≤ 2 := fun k ↦ by
    rw [BilinearSystem.psiRightCoeff_def, (canon_red1_pencil_isUnit (-Complex.I) hmu1).1]
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_fin_one, neg_mul, one_mul]
    have h1' : ‖-(red₁.C 0 * (-Complex.I + 1)⁻¹ * red₁.phiCoeff Complex.I 1 k 0)‖ ≤ 1 := by
      rw [norm_neg]; exact canon_norm_mul_le_one (canon_norm_mul_le_one hC_le hmu_le) (hphi_le k)
    exact (norm_sub_le _ _).trans (by linarith [hpsiL_le k])
  refine ⟨?_, ?_, ?_⟩
  · simpa using (ofScalars ℂ (fun k ↦ red₁.phiCoeff Complex.I 1 k 0)).le_radius_of_bound
      (r := (1 : NNReal)) 1 (fun k ↦ by simpa using hphi_le k)
  · simpa using (ofScalars ℂ (red₁.psiLeftCoeff Complex.I 1 (-Complex.I) 1)).le_radius_of_bound
      (r := (1 : NNReal)) 1 (fun k ↦ by simpa using hpsiL_le k)
  · simpa using (ofScalars ℂ (red₁.psiRightCoeff Complex.I 1 (-Complex.I) 1)).le_radius_of_bound
      (r := (1 : NNReal)) 2 (fun k ↦ by simpa using hpsiR_le k)

private lemma canon_blf2_similarity :
    let bil := canonicalComplexBilinearSystem
    let leftT₂ : Fin 2 → List ℂ := ![[-Complex.I], [-Complex.I, 2 * (-Complex.I)]]
    let rightT₂ : Fin 2 → List ℂ := ![[Complex.I], [2 * Complex.I, Complex.I]]
    let blf₂ := bil.blfReducedSystem leftT₂ rightT₂
    let red₂ := blf₂.toStandard
    IsPrefixClosed leftT₂ ∧ IsSuffixClosed rightT₂ ∧ IsUnit blf₂.E.det ∧
      (∀ s : ℂ, (∃ j, s ∈ rightT₂ j) ∨ (∃ i, s ∈ leftT₂ i) →
        IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det) ∧
      (∀ s : ℂ, IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det →
        IsUnit (s • blf₂.E - blf₂.A).det ∧
          IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - red₂.A).det) ∧
      (ofScalars ℂ (red₂.psiLeftCoeff Complex.I 1 (-Complex.I) 1)).radius = ⊤ ∧
      (ofScalars ℂ (red₂.psiRightCoeff Complex.I 1 (-Complex.I) 1)).radius = ⊤ := by
  intro bil leftT₂ rightT₂ blf₂ red₂
  have hpre : IsPrefixClosed leftT₂ := by
    rw [isPrefixClosed_def]
    refine ⟨fun i ↦ by fin_cases i <;> simp [leftT₂], fun i L m hL h ↦ ?_⟩
    fin_cases i
    · change [-Complex.I] = L ++ [m] at h
      cases L with
      | nil => exact (hL rfl).elim
      | cons a t => cases t <;> simp at h
    · change [-Complex.I, 2 * (-Complex.I)] = L ++ [m] at h
      rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact (hL rfl).elim
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact ⟨0, by simp [leftT₂, h.1]⟩
      · simp at h
  have hsuf : IsSuffixClosed rightT₂ := by
    rw [isSuffixClosed_def]
    refine ⟨fun j ↦ by fin_cases j <;> simp [rightT₂], fun j s s' rest h ↦ ?_⟩
    fin_cases j
    · change [Complex.I] = s :: s' :: rest at h; cases h
    · change [2 * Complex.I, Complex.I] = s :: s' :: rest at h
      simp only [List.cons.injEq] at h; exact ⟨0, by simp [rightT₂, h.2]⟩
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have h2mu1 : 2 * (-Complex.I) + 1 ≠ 0 := by
    simpa using canon_imag_add_pos_ne_zero (-2) 1 one_pos
  have h2mu2 : 2 * (-Complex.I) + 2 ≠ 0 := by
    simpa using canon_imag_add_pos_ne_zero (-2) 2 two_pos
  set O₂ := bil.observabilityMatrix leftT₂
  set R₂ := bil.reachabilityMatrix rightT₂
  have hO₂_eq : O₂ = Matrix.diagonal ![(-Complex.I + 1)⁻¹, (-Complex.I + 1)⁻¹ *
      (2 * (-Complex.I) + 2)⁻¹] := by
    ext i j; fin_cases i
    · dsimp only [O₂, bil]; rw [BilinearSystem.observabilityMatrix_apply]
      change canonicalComplexBilinearSystem.observabilityVec [-Complex.I] j = _
      simp only [BilinearSystem.observabilityVec_singleton, BilinearSystem.resolvent_def,
        canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2]
      fin_cases j <;> simp [canonicalComplexBilinearSystem_C, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    · dsimp only [O₂, bil]; rw [BilinearSystem.observabilityMatrix_apply]
      change canonicalComplexBilinearSystem.observabilityVec [-Complex.I, 2 * (-Complex.I)] j = _
      simp only [BilinearSystem.observabilityVec_cons_cons,
        BilinearSystem.observabilityVecAux_singleton, BilinearSystem.resolvent_def,
        canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2,
        canonicalComplexBilinearSystem_pencil_inv (2 * (-Complex.I)) h2mu1 h2mu2]
      fin_cases j <;> simp [canonicalComplexBilinearSystem_C, canonicalComplexBilinearSystem_N,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hR₂_eq : R₂ = !![(Complex.I + 1)⁻¹, (2 * Complex.I + 1)⁻¹ * (Complex.I + 2)⁻¹;
      (Complex.I + 2)⁻¹, 0] := by
    ext i j; fin_cases j
    · dsimp only [R₂, bil]; rw [BilinearSystem.reachabilityMatrix_apply]
      change canonicalComplexBilinearSystem.reachabilityVec [Complex.I] i = _
      simp only [BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
        canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2]
      fin_cases i <;> simp [canonicalComplexBilinearSystem_B, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · dsimp only [R₂, bil]; rw [BilinearSystem.reachabilityMatrix_apply]
      change canonicalComplexBilinearSystem.reachabilityVec [2 * Complex.I, Complex.I] i = _
      simp only [BilinearSystem.reachabilityVec_cons_cons,
        BilinearSystem.reachabilityVec_singleton, BilinearSystem.resolvent_def,
        canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv Complex.I h1 h2,
        canonicalComplexBilinearSystem_pencil_inv (2 * Complex.I) h21 h22]
      fin_cases i <;> simp [canonicalComplexBilinearSystem_N, canonicalComplexBilinearSystem_B,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hO₂ : IsUnit O₂.det := by
    rw [hO₂_eq, Matrix.det_diagonal, Fin.prod_univ_two]
    exact (mul_ne_zero (inv_ne_zero hmu1)
      (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h2mu2))).isUnit
  have hR₂ : IsUnit R₂.det := by
    rw [hR₂_eq, Matrix.det_fin_two]; simp [h21, h2]
  have hE_eq : blf₂.E = O₂ * R₂ := by
    dsimp only [blf₂, bil, O₂, R₂]
    rw [BilinearSystem.blfReducedSystem_E, canonicalComplexBilinearSystem_E_eq_one, Matrix.mul_one]
  have hE_unit : IsUnit blf₂.E.det := by rw [hE_eq, Matrix.det_mul]; exact hO₂.mul hR₂
  have hEinv : blf₂.E⁻¹ = R₂⁻¹ * O₂⁻¹ := by
    rw [hE_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hR₂, Matrix.mul_nonsing_inv _ hO₂]
  have hA_eq : red₂.A = R₂⁻¹ * bil.A * R₂ := by
    dsimp only [red₂, blf₂, bil, O₂, R₂]; rw [BilinearSystem.toStandard_A, hEinv,
      BilinearSystem.blfReducedSystem_A]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hO₂]
  have hN_eq : red₂.N = R₂⁻¹ * bil.N * R₂ := by
    dsimp only [red₂, blf₂, bil, O₂, R₂]
    rw [BilinearSystem.toStandard_N, hEinv, BilinearSystem.blfReducedSystem_N,
      BilinearSystem.blfT_def]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ hO₂]
  have hB_eq : red₂.B = R₂⁻¹ *ᵥ bil.B := by
    dsimp only [red₂, blf₂, bil, O₂, R₂]
    rw [BilinearSystem.toStandard_B, hEinv, BilinearSystem.blfReducedSystem_B,
      BilinearSystem.blfV_def]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hO₂, Matrix.mul_one]
  have hs_bil : ∀ s : ℂ, (∃ j, s ∈ rightT₂ j) ∨ (∃ i, s ∈ leftT₂ i) →
      IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det := fun s hs ↦ by
    rcases hs with ⟨j, hj⟩ | ⟨i, hi⟩
    · fin_cases j
      · change s ∈ [Complex.I] at hj
        rw [List.mem_singleton] at hj
        subst hj; exact canonicalComplexBilinearSystem_pencil_isUnit _ h1 h2
      · change s ∈ [2 * Complex.I, Complex.I] at hj
        rw [List.mem_cons, List.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact canonicalComplexBilinearSystem_pencil_isUnit _ h21 h22
        · exact canonicalComplexBilinearSystem_pencil_isUnit _ h1 h2
    · fin_cases i
      · change s ∈ [-Complex.I] at hi
        rw [List.mem_singleton] at hi
        subst hi; exact canonicalComplexBilinearSystem_pencil_isUnit _ hmu1 hmu2
      · change s ∈ [-Complex.I, 2 * (-Complex.I)] at hi
        rw [List.mem_cons, List.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact canonicalComplexBilinearSystem_pencil_isUnit _ hmu1 hmu2
        · exact canonicalComplexBilinearSystem_pencil_isUnit _ h2mu1 h2mu2
  have h_reg : ∀ s : ℂ, IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det →
      IsUnit (s • blf₂.E - blf₂.A).det ∧
        IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - red₂.A).det := fun s hs ↦ by
    have hblf : IsUnit (s • blf₂.E - blf₂.A).det := by
      dsimp only [blf₂, bil]
      rw [bil.blfReducedSystem_pencil, canonicalComplexBilinearSystem_E_eq_one,
        Matrix.det_mul, Matrix.det_mul]; exact (hO₂.mul hs).mul hR₂
    exact ⟨hblf, (blf₂.toStandard_pencil_det_isUnit hE_unit s).mpr hblf⟩
  have hres_inv : ∀ s : ℂ, IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det →
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - red₂.A)⁻¹ =
        R₂⁻¹ * (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A)⁻¹ * R₂ := fun s hs ↦ by
    have hp : s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - red₂.A =
        R₂⁻¹ * (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A) * R₂ := by
      rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.nonsing_inv_mul _ hR₂]
    refine Matrix.inv_eq_right_inv ?_
    rw [hp, Matrix.mul_assoc (R₂⁻¹ * (s • 1 - bil.A)) R₂, Matrix.mul_assoc R₂⁻¹ _ R₂,
      Matrix.mul_nonsing_inv_cancel_left _ _ hR₂, Matrix.mul_assoc R₂⁻¹,
      ← Matrix.mul_assoc (s • 1 - bil.A), Matrix.mul_nonsing_inv _ hs, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hR₂]
  have hphi_sim : ∀ k : ℕ, red₂.phiCoeff Complex.I 1 k = R₂⁻¹ *ᵥ bil.phiCoeff Complex.I 1 k := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero =>
        rw [BilinearSystem.phiCoeff_one, BilinearSystem.phiCoeff_one, one_smul, one_smul,
          hres_inv _ (canonicalComplexBilinearSystem_pencil_isUnit Complex.I h1 h2), hB_eq,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ hR₂, ← Matrix.mulVec_mulVec]
      | succ m' =>
        have hm1 : (((m' + 2 : ℕ) : ℂ) * Complex.I) + 1 ≠ 0 := by
          simpa using canon_nat_mul_I_add_pos_ne_zero (m' + 2) 1 one_pos
        have hm2 : (((m' + 2 : ℕ) : ℂ) * Complex.I) + 2 ≠ 0 := by
          simpa using canon_nat_mul_I_add_pos_ne_zero (m' + 2) 2 two_pos
        rw [BilinearSystem.phiCoeff_succ_succ, BilinearSystem.phiCoeff_succ_succ, one_smul,
          one_smul, ih, hres_inv _ (canonicalComplexBilinearSystem_pencil_isUnit _ hm1 hm2),
          hN_eq]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv_cancel_left _ _ hR₂, Matrix.mul_nonsing_inv _ hR₂,
          Matrix.mul_one]
  have hN_zero : ∀ k : ℕ, red₂.N *ᵥ red₂.phiCoeff Complex.I 1 (k + 2) = 0 := fun k ↦ by
    rw [hphi_sim (k + 2), hN_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right _ _ hR₂,
      ← Matrix.mulVec_mulVec]
    have hbilN : bil.N *ᵥ bil.phiCoeff Complex.I 1 (k + 2) = 0 := by
      cases k with
      | zero =>
        rw [canonicalComplexBilinearSystem_phiCoeff_two _ _ h1 h2 h21 h22]
        dsimp only [bil]
        ext i; fin_cases i <;>
          simp [canonicalComplexBilinearSystem_N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      | succ m =>
        rw [canonicalComplexBilinearSystem_phiCoeff_ge_three _ _ h1 h2 h21 h22 m,
          Matrix.mulVec_zero]
    rw [hbilN, Matrix.mulVec_zero]
  have hpsiL_zero : ∀ k : ℕ, red₂.psiLeftCoeff Complex.I 1 (-Complex.I) 1 (k + 3) = 0 := fun k ↦ by
    rw [BilinearSystem.psiLeftCoeff_succ_succ, hN_zero k, dotProduct_zero, mul_zero, mul_zero,
      neg_zero]
  have hpsiR_zero : ∀ k : ℕ, red₂.psiRightCoeff Complex.I 1 (-Complex.I) 1 (k + 3) = 0 := fun k ↦ by
    rw [BilinearSystem.psiRightCoeff_def, hphi_sim (k + 3),
      canonicalComplexBilinearSystem_phiCoeff_ge_three _ _ h1 h2 h21 h22 k,
      Matrix.mulVec_zero, dotProduct_zero, mul_zero, hpsiL_zero k, sub_zero]
  exact ⟨hpre, hsuf, hE_unit, hs_bil, h_reg,
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hpsiL_zero m),
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hpsiR_zero m)⟩

/-- End-to-end non-vacuity theorem instantiating **all hypotheses** and full conclusions of
Theorems 1, 2 (plus Eqs. (25) and (30)), 3 ($\kappa = 1$), 4 ($\kappa = 1$ and $\kappa = 2$), and 6
on `canonicalComplexBilinearSystem` at $\lambda = i, \mu = -i$ (and $M = \mathrm{diag}(-i, -2i),
L = [1, 1]^T$ for Theorem 6). -/
theorem canonicalComplexBilinearSystem_theorems_nonvacuity :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    let X := bil.controllabilitySeries lam 1
    let Y := bil.observabilityLinear mu 1
    let L_fun := loewnerFun X Y
    let V_fun := loewnerV bil.toInputAffineSystem X Y
    let W_fun := loewnerW bil.toInputAffineSystem X
    let L_s := shiftedLoewnerFun (scalarRightGenerator mu 1) L_fun W_fun
    let L_left := bil.bilinearLeftLoewnerFun lam 1 mu 1
    let U : Set (Fin 1 → ℂ) := Metric.ball 0 (1 / 4)
    let J_inv : (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) := fun ζ_r ↦
      ContinuousLinearMap.pi fun _ ↦
        (deriv (fun z : ℂ ↦ L_fun (fun _ ↦ z) 0) (ζ_r 0))⁻¹ •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    let red_nl := loewnerReducedSystem J_inv L_s V_fun W_fun
    let X_hat := bil.controllabilityTrunc lam 1 1
    let L_hat := loewnerFun X_hat Y
    let V_hat := loewnerV bil.toInputAffineSystem X_hat Y
    let W_hat := loewnerW bil.toInputAffineSystem X_hat
    let L_s_hat := shiftedLoewnerFun (scalarRightGenerator mu 1) L_hat W_hat
    let blf₁ := bil.blfReducedSystem (momentMatchingLeftTuple mu)
      (momentMatchingRightTuple (κ := 1) lam)
    let red₁ := blf₁.toStandard
    let J_inv₁ : (Fin 1 → ℂ) → ((Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) := fun _ ↦
      ContinuousLinearMap.pi fun _ ↦
        (-(blf₁.E⁻¹ 0 0)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0
    let red_trunc₁ := loewnerReducedSystem J_inv₁ L_s_hat V_hat W_hat
    let X_r₁ := red₁.controllabilitySeries lam 1
    let Y_r₁ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun x_r ↦ -L_hat x_r
    let L_l_red₁ := red₁.bilinearLeftLoewnerFun lam 1 mu 1
    let L_r_red₁ := rightLoewnerFun (loewnerFun X_r₁ Y_r₁) L_l_red₁
    let U₁ : Set (Fin 1 → ℂ) := Metric.ball 0 (1 / 2)
    let leftT₂ : Fin 2 → List ℂ := ![[mu], [mu, 2 * mu]]
    let rightT₂ : Fin 2 → List ℂ := ![[lam], [2 * lam, lam]]
    let red₂ := (bil.blfReducedSystem leftT₂ rightT₂).toStandard
    SolvesControllabilityPDE bil.toInputAffineSystem (scalarLeftGenerator lam 1) X Set.univ ∧
      SolvesObservabilityPDE bil.toInputAffineSystem (scalarRightGenerator mu 1) Y Set.univ ∧
      SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
        (bil.bilinearLoewnerV lam 1 mu 1) L_left Set.univ ∧
      SolvesControllabilityPDE red_nl (scalarLeftGenerator lam 1) id U ∧
      SolvesObservabilityPDE red_nl (scalarRightGenerator mu 1) (fun x_r ↦ -L_fun x_r) U ∧
      (∀ ζ_r ∈ U, loewnerFun id (fun x_r ↦ -L_fun x_r) ζ_r = L_fun ζ_r) ∧
      (∀ ζ_r ∈ U, loewnerV red_nl id (fun x_r ↦ -L_fun x_r) ζ_r = V_fun ζ_r) ∧
      (∀ ζ_r ∈ U, loewnerW red_nl id ζ_r = W_fun ζ_r) ∧
      SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
        (loewnerV red_nl id (fun x_r ↦ -L_fun x_r)) L_left U ∧
      AreLoewnerEquivalentAt L_left
        (rightLoewnerFun (loewnerFun id (fun x_r ↦ -L_fun x_r)) L_left)
        L_left (rightLoewnerFun L_fun L_left) ∧
      SolvesControllabilityPDE red_trunc₁ (scalarLeftGenerator lam 1) X_r₁ U₁ ∧
      SolvesObservabilityPDE red_trunc₁ (scalarRightGenerator mu 1) Y_r₁ U₁ ∧
      SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
        (loewnerV red_trunc₁ X_r₁ Y_r₁) L_l_red₁ U₁ ∧
      (∀ k ≤ 1, iteratedDeriv k (fun z : ℂ ↦ X_r₁ (fun _ ↦ z) 0) 0 =
        iteratedDeriv k (id : ℂ → ℂ) 0) ∧
      AreKappaLoewnerEquivalentAt 1
        (fun z ↦ bil.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ bil.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ L_l_red₁ (fun _ ↦ z) 0) (fun z ↦ L_r_red₁ (fun _ ↦ z) 0) ∧
      AreKappaLoewnerEquivalentAt 1
        (fun z ↦ bil.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ bil.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ red₁.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ red₁.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0) ∧
      AreKappaLoewnerEquivalentAt 2
        (fun z ↦ bil.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ bil.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ red₂.bilinearLeftLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0)
        (fun z ↦ red₂.bilinearRightLoewnerFun lam 1 mu 1 (fun _ ↦ z) 0) ∧
      SolvesObservabilityPDE bil.toInputAffineSystem
        (diagonalRightGenerator ![-Complex.I, -2 * Complex.I] ![1, 1])
        (bil.multiObservabilityFun ![-Complex.I, -2 * Complex.I] ![1, 1]) Set.univ := by
  intro bil lam mu X Y L_fun V_fun W_fun L_s L_left U J_inv red_nl X_hat L_hat V_hat W_hat
    L_s_hat blf₁ red₁ J_inv₁ red_trunc₁ X_r₁ Y_r₁ L_l_red₁ L_r_red₁ U₁ leftT₂ rightT₂ red₂
  have hjn := canonicalComplexBilinearSystem_joint_nonvacuity
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have hrad_X : ∀ i : Fin 2, (ofScalars ℂ (fun k ↦ bil.phiCoeff lam 1 k i)).radius = ⊤ := fun i ↦
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [canonicalComplexBilinearSystem_phiCoeff_ge_three lam 1 h1 h2 h21 h22 m]; rfl
  have hrad_L : (ofScalars ℂ (bil.psiLeftCoeff lam 1 mu 1)).radius = ⊤ :=
    canon_ofScalars_radius_eq_top_of_eventually_zero (M := 4) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact canonicalComplexBilinearSystem_psiLeftCoeff_ge_four lam 1 mu 1 h1 h2 h21 h22 m
  have h_inv_bil := hjn.2.2.2.2.2.2.1; have hmu_bil := hjn.2.2.2.2.2.2.2.1
  have h_nonres := hjn.2.2.2.2.2.2.2.2.1
  have h_rad_l_bil := hjn.2.2.2.2.2.2.2.2.2.2.1; have h_rad_r_bil := hjn.2.2.2.2.2.2.2.2.2.2.2.1
  have hThm2X : SolvesControllabilityPDE bil.toInputAffineSystem (scalarLeftGenerator lam 1) X
      Set.univ :=
    bil.controllabilitySeries_solves_pde lam 1 h_inv_bil
      fun _ _ i ↦ by rw [hrad_X i]; exact ENNReal.coe_lt_top
  have hEq25Y : SolvesObservabilityPDE bil.toInputAffineSystem (scalarRightGenerator mu 1) Y
      Set.univ := bil.observabilityLinear_solves_pde mu 1 hmu_bil
  have hEq30L : SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
      (bil.bilinearLoewnerV lam 1 mu 1) L_left Set.univ :=
    bil.bilinearLeftLoewnerFun_solves_pde lam 1 mu 1 h_nonres
      (fun _ _ i ↦ by rw [hrad_X i]; exact ENNReal.coe_lt_top)
      (fun _ _ ↦ by rw [hrad_L]; exact ENNReal.coe_lt_top)
  have hV_eq : bil.bilinearLoewnerV lam 1 mu 1 = V_fun := by
    ext w i j; exact congrFun (congrFun (bil.bilinearLoewnerV_eq_loewnerV lam 1 mu 1 w) i) j
  have hThm1 := reduced_model_loewnerEquivalent
    ((solvesControllabilityPDE_iff _ _ _ _).mpr
      ⟨(solvesControllabilityPDE_iff _ _ _ _).mp hThm2X |>.1,
        fun ζ _ ↦ ((solvesControllabilityPDE_iff _ _ _ _).mp hThm2X).2 ζ (Set.mem_univ _)⟩)
    hEq25Y (fun _ _ ↦ Set.mem_univ _)
    ((solvesLeftLoewnerPDE_iff _ _ _ _ _).mpr
      ⟨(solvesLeftLoewnerPDE_iff _ _ _ _ _).mp hEq30L |>.1,
        fun ζ _ ↦ by simpa [← hV_eq] using
          ((solvesLeftLoewnerPDE_iff _ _ _ _ _).mp hEq30L).2 ζ (Set.mem_univ _)⟩)
    (fun ζ hζ ↦ (canon_series_loewnerFun_inv hζ).1)
    (fun ζ hζ ↦ (canon_series_loewnerFun_inv hζ).2)
  have hblf1 := canon_blf1_spec; have hred1_bnds := canon_red1_coeff_bounds
  have h_coinc := (bil.kappa_one_models_coincide canonicalComplexBilinearSystem_E_eq_one
    lam mu hmu_bil).2 hblf1.2.2.1
  have hU1_mem : ∀ ζ ∈ U₁, ‖ζ 0‖ₑ < (1 : ℝ≥0∞) := fun ζ hζ ↦ by
    rw [← ENNReal.coe_one, eNorm_lt_coe]; change ‖ζ 0‖ < 1
    exact lt_of_le_of_lt (norm_le_pi_norm ζ 0)
      (lt_trans (by simpa [U₁, mem_ball_zero_iff] using hζ) (by norm_num))
  have h_inv_red1 : ∀ k : ℕ, k ≠ 0 →
      IsUnit ((((k : ℕ) : ℂ) * lam) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - red₁.A).det :=
    fun k _ ↦ (canon_red1_pencil_isUnit (((k : ℕ) : ℂ) * lam)
      (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 1 one_pos)).2.1
  have h_rad_x1 : 0 < (ofScalars ℂ (fun k ↦ red₁.phiCoeff lam 1 k 0)).radius := by
    dsimp only [red₁, lam, mu]; exact lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hred1_bnds.1
  have h_rad_l1 : 0 < (ofScalars ℂ (red₁.psiLeftCoeff lam 1 mu 1)).radius := by
    dsimp only [red₁, lam, mu]; exact lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hred1_bnds.2.1
  have h_rad_r1 : 0 < (ofScalars ℂ (red₁.psiRightCoeff lam 1 mu 1)).radius := by
    dsimp only [red₁, lam, mu]; exact lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hred1_bnds.2.2
  have hXr_pde : SolvesControllabilityPDE red_trunc₁ (scalarLeftGenerator lam 1) X_r₁ U₁ := by
    change SolvesControllabilityPDE (loewnerReducedSystem J_inv₁ L_s_hat V_hat W_hat)
      (scalarLeftGenerator lam 1) X_r₁ U₁
    rw [h_coinc.2]
    exact red₁.controllabilitySeries_solves_pde lam 1 h_inv_red1 fun ζ hζ i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      dsimp only [red₁, blf₁, bil, lam, mu] at hζ ⊢
      exact lt_of_lt_of_le (hU1_mem ζ hζ) hred1_bnds.1
  have hXr_sm : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ ↦ X_r₁ (fun _ ↦ z) 0) 0 := by
    have hfun : (fun z : ℂ ↦ X_r₁ (fun _ ↦ z) 0) =
        (ofScalars ℂ (fun k ↦ red₁.phiCoeff lam 1 k 0)).sum := by
      ext z; dsimp only [X_r₁]; rw [BilinearSystem.controllabilitySeries_def]; rfl
    rw [hfun]
    exact ((ofScalars ℂ (fun k ↦ red₁.phiCoeff lam 1 k 0)).hasFPowerSeriesOnBall
      h_rad_x1).analyticAt.contDiffAt
  have h_obs1 : red₁.observabilityLinear mu 1 = Y_r₁ := by
    ext x_r i; obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [BilinearSystem.observabilityLinear_apply]
    dsimp only [lam, mu]
    rw [(canon_red1_pencil_isUnit (-Complex.I) hmu1).1]
    dsimp only [Y_r₁, L_hat, X_hat, Y, bil]
    dsimp only [lam, mu]
    simp only [loewnerFun_apply, Pi.neg_apply, neg_neg,
      BilinearSystem.observabilityLinear_apply,
      canonicalComplexBilinearSystem_pencil_inv (-Complex.I) hmu1 hmu2,
      Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, one_mul,
      show red₁.C 0 = (Complex.I + 1)⁻¹ from hblf1.2.2.2.2.2.2,
      Matrix.of_apply, Matrix.cons_val_fin_one,
      BilinearSystem.controllabilityTrunc_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, BilinearSystem.phiCoeff_zero, Pi.zero_apply, zero_mul, pow_one,
      canonicalComplexBilinearSystem_phiCoeff_one Complex.I 1 h1 h2]
    simp [canonicalComplexBilinearSystem_C]; ring
  have hLl_pde : SolvesLeftLoewnerPDE (scalarLeftGenerator lam 1) (scalarRightGenerator mu 1)
      (loewnerV red_trunc₁ X_r₁ Y_r₁) L_l_red₁ U₁ := by
    have hV1 : red₁.bilinearLoewnerV lam 1 mu 1 = loewnerV red_trunc₁ X_r₁ Y_r₁ := by
      ext w i j
      rw [congrFun (congrFun (red₁.bilinearLoewnerV_eq_loewnerV lam 1 mu 1 w) i) j]
      dsimp only [red_trunc₁, X_r₁]
      rw [h_coinc.2, h_obs1]
    rw [← hV1]
    exact red₁.bilinearLeftLoewnerFun_solves_pde lam 1 mu 1 h_nonres
      (fun ζ hζ i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        dsimp only [red₁, blf₁, bil, lam, mu] at hζ ⊢
        exact lt_of_lt_of_le (hU1_mem ζ hζ) hred1_bnds.1)
      (fun ζ hζ ↦ by
        dsimp only [red₁, blf₁, bil, lam, mu] at hζ ⊢
        exact lt_of_lt_of_le (hU1_mem ζ hζ) hred1_bnds.2.1)
  have hLl_sm : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ ↦ L_l_red₁ (fun _ ↦ z) 0) 0 := by
    have hfun : (fun z : ℂ ↦ L_l_red₁ (fun _ ↦ z) 0) =
        (ofScalars ℂ (red₁.psiLeftCoeff lam 1 mu 1)).sum := by
      ext z; dsimp only [L_l_red₁]; rw [BilinearSystem.bilinearLeftLoewnerFun_def]; rfl
    rw [hfun]
    exact ((ofScalars ℂ (red₁.psiLeftCoeff lam 1 mu 1)).hasFPowerSeriesOnBall
      h_rad_l1).analyticAt.contDiffAt
  have h_nonres_red1 : ∀ k : ℕ, 1 ≤ k → k ≤ 1 →
      ((k : ℕ) : ℂ) * lam * deriv (fun z : ℂ ↦ L_hat (fun _ ↦ z) 0) 0 -
        deriv (fun z : ℂ ↦ L_s_hat (fun _ ↦ z) 0) 0 ≠ 0 := by
    intro k hk1 hk2; obtain rfl : k = 1 := by omega
    have hLhat : (fun z : ℂ ↦ L_hat (fun _ ↦ z) 0) = fun z ↦ -((mu + 1)⁻¹ * (lam + 1)⁻¹) * z := by
      ext z
      have h1' := congrFun (bil.momentMatching_loewner_identities
        canonicalComplexBilinearSystem_E_eq_one lam mu hmu_bil 1 (fun _ ↦ z)).1 0
      have hE00 : bil.loewnerMatrix (momentMatchingLeftTuple mu)
          (momentMatchingRightTuple lam (κ := 1)) 0 0 = -((mu + 1)⁻¹ * (lam + 1)⁻¹) := by
        simpa [blf₁, BilinearSystem.blfReducedSystem_E, BilinearSystem.loewnerMatrix_def] using
          congrArg Neg.neg hblf1.1
      simpa [L_hat, X_hat, Y, BilinearSystem.observabilityLinear_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, hE00] using h1'
    have hLshat : (fun z : ℂ ↦ L_s_hat (fun _ ↦ z) 0) = fun z ↦ ((mu + 1)⁻¹ * (lam + 1)⁻¹) * z := by
      ext z
      have h1' := congrFun (bil.momentMatching_loewner_identities
        canonicalComplexBilinearSystem_E_eq_one lam mu hmu_bil 1 (fun _ ↦ z)).2.2.2 0
      have hA00 : bil.shiftedLoewnerMatrix (momentMatchingLeftTuple mu)
          (momentMatchingRightTuple lam (κ := 1)) 0 0 = (mu + 1)⁻¹ * (lam + 1)⁻¹ := by
        simpa [blf₁, BilinearSystem.blfReducedSystem_A,
          BilinearSystem.shiftedLoewnerMatrix_def] using
          congrArg Neg.neg hblf1.2.1
      simpa [L_s_hat, L_hat, W_hat, X_hat, Y, BilinearSystem.observabilityLinear_apply,
        BilinearSystem.toInputAffineSystem_h, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        hA00] using h1'
    rw [hLhat, hLshat]
    simp only [Nat.cast_one, one_mul, deriv_const_mul_id']
    have hfac : lam * -((mu + 1)⁻¹ * (lam + 1)⁻¹) - (mu + 1)⁻¹ * (lam + 1)⁻¹ = -(mu + 1)⁻¹ := by
      calc lam * -((mu + 1)⁻¹ * (lam + 1)⁻¹) - (mu + 1)⁻¹ * (lam + 1)⁻¹
          = -(mu + 1)⁻¹ * ((lam + 1) * (lam + 1)⁻¹) := by ring
        _ = -(mu + 1)⁻¹ := by
            dsimp only [lam]
            rw [mul_inv_cancel₀ h1, mul_one]
    rw [hfac]; exact neg_ne_zero.mpr (by dsimp only [mu]; exact inv_ne_zero hmu1)
  have hThm3 := bil.truncated_model_isKappaLoewnerEquivalent lam 1 mu 1 1 hmu_bil
    (fun k _ _ ↦ h_inv_bil k (by omega)) (fun k _ _ ↦ h_nonres k (by omega))
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    (fun r _ ↦ (h_coinc.1 r).2) h_nonres_red1 hXr_pde hXr_sm hLl_pde hLl_sm
    h_rad_l_bil h_rad_r_bil
  have hThm4_1 := bil.momentMatching_kappa_one_blf_isKappaLoewnerEquivalent
    canonicalComplexBilinearSystem_E_eq_one lam mu hmu_bil h_inv_bil
    (canon_red1_pencil_isUnit lam h1).2.2 (canon_red1_pencil_isUnit mu hmu1).2.2
    hblf1.2.2.1 h_inv_red1 h_nonres h_rad_l_bil h_rad_r_bil h_rad_l1 h_rad_r1
  have hblf2 := canon_blf2_similarity
  have hThm4_2 := bil.blfReducedSystem_isKappaLoewnerEquivalent
    canonicalComplexBilinearSystem_E_eq_one leftT₂ rightT₂ hblf2.1 hblf2.2.1 lam mu 2 ⟨0, rfl⟩
    (fun k hk1 hk2 ↦ by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · exact ⟨0, by simp [rightT₂]⟩
      · exact ⟨1, by simp [rightT₂, descendingMultiples_succ_succ]⟩)
    (fun s hs ↦ by
      dsimp only [bil]
      rw [canonicalComplexBilinearSystem_E_eq_one]
      exact hblf2.2.2.2.1 s hs)
    (fun s hs ↦ (hblf2.2.2.2.2.1 s (hblf2.2.2.2.1 s hs)).1)
    hblf2.2.2.1 h_inv_bil (fun k hk ↦ (hblf2.2.2.2.2.1 _ (h_inv_bil k hk)).2) h_nonres
    h_rad_l_bil h_rad_r_bil
    (by rw [hblf2.2.2.2.2.2.1]; exact ENNReal.zero_lt_top)
    (by rw [hblf2.2.2.2.2.2.2]; exact ENNReal.zero_lt_top)
  have hThm6 := bil.multiObservabilityFun_solves_pde ![-Complex.I, -2 * Complex.I] ![1,
    1] fun i ↦ by
    fin_cases i; · exact hmu_bil
    · exact canonicalComplexBilinearSystem_pencil_isUnit _
        (by simpa using canon_imag_add_pos_ne_zero (-2) 1 one_pos)
        (by simpa using canon_imag_add_pos_ne_zero (-2) 2 two_pos)
  exact ⟨hThm2X, hEq25Y, hEq30L, hThm1.1, hThm1.2.1, hThm1.2.2.1, hThm1.2.2.2.1,
    hThm1.2.2.2.2.1, hThm1.2.2.2.2.2.1, hThm1.2.2.2.2.2.2,
    hXr_pde, hThm3.1, hLl_pde, hThm3.2.1, hThm3.2.2, hThm4_1, hThm4_2, hThm6⟩

end

end Papers.arxiv_2311_06125
