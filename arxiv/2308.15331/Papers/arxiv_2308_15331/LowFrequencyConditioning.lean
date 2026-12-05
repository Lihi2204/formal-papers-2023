module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johann Bourhis, Adrien Merlini, and
Francesco P. Andriulli, "High-order quasi-Helmholtz Projectors: Definition, Analyses,
Algorithms", arXiv:2308.15331 (arXiv:2308.15331v1), https://arxiv.org/abs/2308.15331v1.
Original paper copyright (c) 2023 Johann Bourhis, Adrien Merlini, and Francesco P. Andriulli,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2308_15331.PreconditionedEFIE

/-!
# Low-Frequency Spectral Conditioning Asymptotics of Preconditioned and Raw EFIE

Norm-balancing scaling factor `C = √(‖Th‖ / ‖P_sol * Ts * P_sol‖)`, nonsingularity of the static
preconditioned limit matrix `M₀`, low-frequency `O(1)` spectral condition-number stabilization
of `P(k) T(k) P(k)` as `k → 0⁺`, exact `Θ(k⁻²)` low-frequency conditioning breakdown of the
unpreconditioned EFIE `T(k)` as `k → 0⁺`, and a concrete non-degenerate intended-domain witness
simultaneously satisfying both asymptotic regimes from `arXiv:2308.15331v1`.

## Main declarations

- **Scaling & static limit**: `Papers.arxiv_2308_15331.qhScalingConst`,
  `Papers.arxiv_2308_15331.qhLimitMatrix`,
  `Papers.arxiv_2308_15331.norm_smul_sol_eq_norm_smul_th_of_qhScalingConst`,
  `Papers.arxiv_2308_15331.qhScalingConst_pos_of_posDef`,
  `Papers.arxiv_2308_15331.isUnit_qhLimitMatrix`.
- **Preconditioned `O(1)` stability (`k → 0⁺`)**:
  `Papers.arxiv_2308_15331.tendsto_precond_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.eventually_isUnit_precond_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.tendsto_precond_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isBigO_precond_efieMatrix_l2CondNumber_nhdsWithin_zero`.
- **Unpreconditioned `Θ(k⁻²)` breakdown (`k → 0⁺`)**:
  `Papers.arxiv_2308_15331.eventually_isUnit_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.tendsto_sq_mul_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isTheta_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isBigO_efieMatrix_l2CondNumber_nhdsWithin_zero`.
- **Intended-domain joint witness**:
  `Papers.arxiv_2308_15331.exists_efie_preconditioning_and_breakdown_witness_fin_two`.

## Source correspondence

- Section II (, Eq. (13)):
  `Papers.arxiv_2308_15331.eventually_isUnit_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.tendsto_sq_mul_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isTheta_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isBigO_efieMatrix_l2CondNumber_nhdsWithin_zero`.
- Section III-B (, Eqs. (34)–(36)):
  `Papers.arxiv_2308_15331.qhScalingConst`,
  `Papers.arxiv_2308_15331.norm_smul_sol_eq_norm_smul_th_of_qhScalingConst`,
  `Papers.arxiv_2308_15331.qhScalingConst_pos_of_posDef`,
  `Papers.arxiv_2308_15331.qhLimitMatrix`,
  `Papers.arxiv_2308_15331.isUnit_qhLimitMatrix`,
  `Papers.arxiv_2308_15331.tendsto_precond_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.eventually_isUnit_precond_efieMatrix_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.tendsto_precond_efieMatrix_l2CondNumber_nhdsWithin_zero`,
  `Papers.arxiv_2308_15331.isBigO_precond_efieMatrix_l2CondNumber_nhdsWithin_zero`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped ComplexOrder Topology Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2308_15331

section LowFrequencyConditioning
variable {I : Type*}

private lemma nonempty_of_qhNonSolenoidalProj_ne_zero {J : Type*} [Fintype I] [Fintype J]
    {S : Matrix I J ℝ} (h : qhNonSolenoidalProj S ≠ 0) : Nonempty I := by
  by_contra hEmpty; rw [not_nonempty_iff] at hEmpty; exact h (Subsingleton.elim _ _)

private lemma star_dotProduct_quad {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (G : Matrix m m ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Bᴴ * G * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (G *ᵥ (B *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
    ← mulVec_mulVec]

private lemma map_ofReal_mulVec_eq_zero_iff {m : Type*} [Fintype I] (M : Matrix m I ℝ)
    (x : I → ℂ) : M.map Complex.ofReal *ᵥ x = 0 ↔
      M *ᵥ (fun i ↦ (x i).re) = 0 ∧ M *ᵥ (fun i ↦ (x i).im) = 0 := by
  simp only [funext_iff, Complex.ext_iff, mulVec, dotProduct, map_apply, Pi.zero_apply,
    Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩⟩

private lemma realMatToComplex_injective_local : Function.Injective (realMatToComplex (I := I)) :=
  fun _ _ hAB ↦ Matrix.ext fun i j ↦
    Complex.ofReal_injective (by simpa using congrFun (congrFun hAB i) j)

private lemma conjTranspose_map_ofReal_mulVec_eq_zero_iff {J K : Type*} [Fintype I] [Fintype J]
    [Fintype K] {S : Matrix I J ℝ} {A : Matrix I K ℝ}
    (hrange : S.rangeProjector = A.rangeProjector) (x : I → ℂ) :
    (A.map Complex.ofReal)ᴴ *ᵥ x = 0 ↔
      realMatToComplex (qhNonSolenoidalProj S) *ᵥ x = 0 := by
  have hconj : (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by ext k i; simp
  have hreal_iff : ∀ v : I → ℝ, Aᵀ *ᵥ v = 0 ↔ qhNonSolenoidalProj S *ᵥ v = 0 := fun v ↦ by
    rw [← qhNonSolenoidalProj_mulVec_eq_zero_iff A v, qhNonSolenoidalProj_eq_rangeProjector,
      ← hrange, ← qhNonSolenoidalProj_eq_rangeProjector]
  rw [hconj, realMatToComplex_def, map_ofReal_mulVec_eq_zero_iff, map_ofReal_mulVec_eq_zero_iff,
    hreal_iff, hreal_iff]

variable [Fintype I] [DecidableEq I]

/-- Quasi-Helmholtz norm-balancing scaling factor `√(‖Th‖ / ‖P_sol * Ts * P_sol‖)`. -/
noncomputable def qhScalingConst (Ts Th P_sol : Matrix I I ℂ) : ℝ :=
  Real.sqrt (‖Th‖ / ‖P_sol * Ts * P_sol‖)
/-- Definitional expansion of `qhScalingConst`. -/
theorem qhScalingConst_def (Ts Th P_sol : Matrix I I ℂ) :
    qhScalingConst Ts Th P_sol = Real.sqrt (‖Th‖ / ‖P_sol * Ts * P_sol‖) := by rfl
/-- Zero-frequency preconditioned limit matrix `(i C₀) • (P_sol * Ts₀ * P_sol) + (i / C₀) • Th₀`. -/
noncomputable def qhLimitMatrix (Ts₀ Th₀ P_sol : Matrix I I ℂ) : Matrix I I ℂ :=
  let C₀ := qhScalingConst Ts₀ Th₀ P_sol
  (Complex.I * (C₀ : ℂ)) • (P_sol * Ts₀ * P_sol) + (Complex.I / (C₀ : ℂ)) • Th₀
/-- Definitional expansion of `qhLimitMatrix`. -/
theorem qhLimitMatrix_def (Ts₀ Th₀ P_sol : Matrix I I ℂ) :
    qhLimitMatrix Ts₀ Th₀ P_sol =
      (Complex.I * (qhScalingConst Ts₀ Th₀ P_sol : ℂ)) • (P_sol * Ts₀ * P_sol) +
        (Complex.I / (qhScalingConst Ts₀ Th₀ P_sol : ℂ)) • Th₀ := by rfl

/-- Norm balancing `0 < C` and `‖(i C) • (P_sol * Ts * P_sol)‖ = ‖(i / C) • Th‖`. -/
theorem norm_smul_sol_eq_norm_smul_th_of_qhScalingConst {Ts Th P_sol : Matrix I I ℂ}
    (hTh : 0 < ‖Th‖) (hTs : 0 < ‖P_sol * Ts * P_sol‖) :
    0 < qhScalingConst Ts Th P_sol ∧
      ‖(Complex.I * (qhScalingConst Ts Th P_sol : ℂ)) • (P_sol * Ts * P_sol)‖ =
        ‖(Complex.I / (qhScalingConst Ts Th P_sol : ℂ)) • Th‖ := by
  set C := qhScalingConst Ts Th P_sol
  have hdiv_pos : 0 < ‖Th‖ / ‖P_sol * Ts * P_sol‖ := div_pos hTh hTs
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hdiv_pos
  have hC_sq : C ^ 2 = ‖Th‖ / ‖P_sol * Ts * P_sol‖ := Real.sq_sqrt hdiv_pos.le
  refine ⟨hC_pos, ?_⟩
  rw [norm_smul, norm_smul, norm_mul, norm_div, Complex.norm_I, one_mul, one_div,
    Complex.norm_real, Real.norm_of_nonneg hC_pos.le]
  have := hC_pos.ne'; have hTs_ne := hTs.ne'
  calc C * ‖P_sol * Ts * P_sol‖ = (C ^ 2 * ‖P_sol * Ts * P_sol‖) / C := by field_simp
    _ = ‖Th‖ / C := by rw [hC_sq, div_mul_cancel₀ _ hTs_ne]
    _ = C⁻¹ * ‖Th‖ := by ring

section StaticHelpers
variable {J K : Type*} [Fintype J] [Fintype K]

private lemma norm_conjTranspose_mul_pos {m : Type*} [Fintype m] {B : Matrix m I ℂ}
    {e : I → ℂ} (hBe : B *ᵥ e ≠ 0) {G : Matrix m m ℂ} (hG : G.PosDef) : 0 < ‖Bᴴ * G * B‖ := by
  have hpos : 0 < star e ⬝ᵥ ((Bᴴ * G * B) *ᵥ e) :=
    (star_dotProduct_quad B G e).symm ▸ hG.dotProduct_mulVec_pos hBe
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  rw [h0, zero_mulVec, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

private lemma norm_sol_ts_sol_pos {S : Matrix I J ℝ} (hP_sol_ne : qhSolenoidalProj S ≠ 0)
    {Ts₀ : Matrix I I ℂ} (hTs₀ : Ts₀.PosDef) :
    0 < ‖realMatToComplex (qhSolenoidalProj S) * Ts₀ * realMatToComplex (qhSolenoidalProj S)‖ := by
  set P_sol := realMatToComplex (qhSolenoidalProj S)
  have hC_ne : P_sol ≠ 0 := fun h0 ↦
    hP_sol_ne (realMatToComplex_injective_local (h0.trans realMatToComplex_zero.symm))
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : I, P_sol i₀ j₀ ≠ 0 := by
    by_contra! hall; exact hC_ne (Matrix.ext hall)
  have hv_ne : P_sol *ᵥ (Pi.single j₀ 1 : I → ℂ) ≠ 0 := fun hv0 ↦
    hij (by simpa [mulVec_single] using congrFun hv0 i₀)
  have hP_herm : P_solᴴ = P_sol := by
    rw [conjTranspose_realMatToComplex, transpose_qhSolenoidalProj]
  simpa only [hP_herm] using norm_conjTranspose_mul_pos hv_ne hTs₀

private lemma norm_th0_pos {S : Matrix I J ℝ} (hP_nsol_ne : qhNonSolenoidalProj S ≠ 0)
    {A : Matrix I K ℝ} {Gb₀ : Matrix K K ℂ} {Th₀ : Matrix I I ℂ} (hGb₀ : Gb₀.PosDef)
    (hrange : S.rangeProjector = A.rangeProjector)
    (hTh₀ : Th₀ = A.map Complex.ofReal * Gb₀ * Aᵀ.map Complex.ofReal) : 0 < ‖Th₀‖ := by
  set P_nsol := realMatToComplex (qhNonSolenoidalProj S)
  have hP_ne : P_nsol ≠ 0 := fun h0 ↦
    hP_nsol_ne (realMatToComplex_injective_local (h0.trans realMatToComplex_zero.symm))
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : I, P_nsol i₀ j₀ ≠ 0 := by
    by_contra! hall; exact hP_ne (Matrix.ext hall)
  have hPe_ne : P_nsol *ᵥ (Pi.single j₀ 1 : I → ℂ) ≠ 0 := fun hv0 ↦
    hij (by simpa [mulVec_single] using congrFun hv0 i₀)
  have hAe_ne := mt (conjTranspose_map_ofReal_mulVec_eq_zero_iff hrange _).mp hPe_ne
  have hAt_eq : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by ext k i; simp
  rw [hTh₀, hAt_eq]; simpa only [conjTranspose_conjTranspose] using
    norm_conjTranspose_mul_pos hAe_ne hGb₀

/-- Positivity `0 < qhScalingConst Ts₀ Th₀ P_sol` under positive-definite static operators. -/
theorem qhScalingConst_pos_of_posDef {S : Matrix I J ℝ}
    (hP_nsol_ne : qhNonSolenoidalProj S ≠ 0) (hP_sol_ne : qhSolenoidalProj S ≠ 0)
    {Ts₀ Th₀ : Matrix I I ℂ} (hTs₀ : Ts₀.PosDef) {A : Matrix I K ℝ} {Gb₀ : Matrix K K ℂ}
    (hGb₀ : Gb₀.PosDef) (hrange : S.rangeProjector = A.rangeProjector)
    (hTh₀ : Th₀ = A.map Complex.ofReal * Gb₀ * Aᵀ.map Complex.ofReal) :
    0 < qhScalingConst Ts₀ Th₀ (realMatToComplex (qhSolenoidalProj S)) :=
  (norm_smul_sol_eq_norm_smul_th_of_qhScalingConst
    (norm_th0_pos hP_nsol_ne hGb₀ hrange hTh₀) (norm_sol_ts_sol_pos hP_sol_ne hTs₀)).1

/-- Nonsingularity `IsUnit (qhLimitMatrix Ts₀ Th₀ P_sol)` of the static limit matrix. -/
theorem isUnit_qhLimitMatrix {S : Matrix I J ℝ}
    (hP_nsol_ne : qhNonSolenoidalProj S ≠ 0) (hP_sol_ne : qhSolenoidalProj S ≠ 0)
    {Ts₀ Th₀ : Matrix I I ℂ} (hTs₀ : Ts₀.PosDef) {A : Matrix I K ℝ} {Gb₀ : Matrix K K ℂ}
    (hGb₀ : Gb₀.PosDef) (hrange : S.rangeProjector = A.rangeProjector)
    (hTh₀ : Th₀ = A.map Complex.ofReal * Gb₀ * Aᵀ.map Complex.ofReal) :
    IsUnit (qhLimitMatrix Ts₀ Th₀ (realMatToComplex (qhSolenoidalProj S))) := by
  set P_sol := realMatToComplex (qhSolenoidalProj S)
  set P_nsol := realMatToComplex (qhNonSolenoidalProj S)
  set C₀ := qhScalingConst Ts₀ Th₀ P_sol
  have hC₀ : 0 < C₀ := qhScalingConst_pos_of_posDef hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have hPsol_herm : P_solᴴ = P_sol := by
    rw [conjTranspose_realMatToComplex, transpose_qhSolenoidalProj]
  have hAt_eq : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by ext k i; simp
  have hS₁_psd : (P_sol * Ts₀ * P_sol).PosSemidef := by
    have h := hTs₀.posSemidef.conjTranspose_mul_mul_same P_sol; rwa [hPsol_herm] at h
  have hS₂_psd : Th₀.PosSemidef := by
    rw [hTh₀, hAt_eq]; exact hGb₀.posSemidef.mul_mul_conjTranspose_same (A.map Complex.ofReal)
  have hC₀_c_pos : (0 : ℂ) < (C₀ : ℂ) := Complex.zero_lt_real.mpr hC₀
  have hC₀_inv_c_pos : (0 : ℂ) < ((C₀⁻¹ : ℝ) : ℂ) := Complex.zero_lt_real.mpr (inv_pos.mpr hC₀)
  let H₀ : Matrix I I ℂ := (C₀ : ℂ) • (P_sol * Ts₀ * P_sol) + ((C₀⁻¹ : ℝ) : ℂ) • Th₀
  have hH₀_psd : H₀.PosSemidef :=
    (hS₁_psd.smul hC₀_c_pos.le).add (hS₂_psd.smul hC₀_inv_c_pos.le)
  have hH₀_posDef : H₀.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH₀_psd.isHermitian fun x hx ↦ ?_
    have ht₁_nn := mul_nonneg hC₀_c_pos.le (hS₁_psd.dotProduct_mulVec_nonneg x)
    have ht₂_nn := mul_nonneg hC₀_inv_c_pos.le (hS₂_psd.dotProduct_mulVec_nonneg x)
    rw [show star x ⬝ᵥ (H₀ *ᵥ x) = (C₀ : ℂ) * (star x ⬝ᵥ ((P_sol * Ts₀ * P_sol) *ᵥ x)) +
      ((C₀⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (Th₀ *ᵥ x)) by
      dsimp only [H₀]; rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]]
    refine lt_of_le_of_ne (add_nonneg ht₁_nn ht₂_nn) fun hzero ↦ hx ?_
    have ht₁_z := le_antisymm (by rw [hzero]; exact le_add_of_nonneg_right ht₂_nn) ht₁_nn
    have ht₂_z := le_antisymm (by rw [hzero]; exact le_add_of_nonneg_left ht₁_nn) ht₂_nn
    have hq₁_z : star (P_sol *ᵥ x) ⬝ᵥ (Ts₀ *ᵥ (P_sol *ᵥ x)) = 0 := by
      rw [← star_dotProduct_quad P_sol Ts₀ x, hPsol_herm]
      exact (mul_eq_zero.mp ht₁_z).resolve_left (Complex.ofReal_ne_zero.mpr hC₀.ne')
    have hq₂_z : star ((A.map Complex.ofReal)ᴴ *ᵥ x) ⬝ᵥ
        (Gb₀ *ᵥ ((A.map Complex.ofReal)ᴴ *ᵥ x)) = 0 := by
      rw [← star_dotProduct_quad (A.map Complex.ofReal)ᴴ Gb₀ x, conjTranspose_conjTranspose,
        ← hAt_eq, ← hTh₀]
      exact (mul_eq_zero.mp ht₂_z).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hC₀.ne'))
    have hPs_x : P_sol *ᵥ x = 0 := by
      by_contra hne; exact (hTs₀.dotProduct_mulVec_pos hne).ne' hq₁_z
    have hPn_x : P_nsol *ᵥ x = 0 := (conjTranspose_map_ofReal_mulVec_eq_zero_iff hrange x).mp <| by
      by_contra hne; exact (hGb₀.dotProduct_mulVec_pos hne).ne' hq₂_z
    have hpart : P_nsol + P_sol = 1 := by
      rw [← realMatToComplex_add, qhNonSolenoidalProj_add_qhSolenoidalProj, realMatToComplex_one]
    rw [← one_mulVec x, ← hpart, add_mulVec, hPn_x, hPs_x, add_zero]
  have hM₀_eq : qhLimitMatrix Ts₀ Th₀ P_sol = (Complex.I • (1 : Matrix I I ℂ)) * H₀ := by
    rw [qhLimitMatrix_def, Matrix.smul_mul, Matrix.one_mul]
    ext i j; simp [H₀, C₀, div_eq_mul_inv]; ring
  have hI_mul : (Complex.I • (1 : Matrix I I ℂ)) * ((-Complex.I) • (1 : Matrix I I ℂ)) = 1 := by
    rw [smul_mul_smul_comm, mul_one, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hI_unit : IsUnit (Complex.I • (1 : Matrix I I ℂ)) :=
    ⟨⟨_, _, hI_mul, _root_.mul_eq_one_comm.mp hI_mul⟩, rfl⟩
  rw [hM₀_eq]; exact hI_unit.mul hH₀_posDef.isUnit

private lemma isOpen_isUnit_matrix : IsOpen {M : Matrix I I ℂ | IsUnit M} := by
  rw [show {M : Matrix I I ℂ | IsUnit M} = {M : Matrix I I ℂ | M.det ≠ 0} from
    Set.ext fun M ↦ M.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero]
  exact isOpen_ne.preimage continuous_id.matrix_det

private lemma continuousAt_inv_of_isUnit {M₀ : Matrix I I ℂ} (hM₀ : IsUnit M₀) :
    ContinuousAt Inv.inv M₀ :=
  continuousAt_matrix_inv M₀ <| by
    simpa only [Ring.inverse_eq_inv'] using
      continuousAt_inv₀ (isUnit_iff_ne_zero.mp (M₀.isUnit_iff_isUnit_det.mp hM₀))

private lemma proj_realMatToComplex_props (S : Matrix I J ℝ) :
    let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    P_nsol + P_sol = 1 ∧ P_nsol * P_nsol = P_nsol ∧ P_sol * P_sol = P_sol ∧
      P_nsol * P_sol = 0 ∧ P_sol * P_nsol = 0 :=
  ⟨by rw [← realMatToComplex_add, qhNonSolenoidalProj_add_qhSolenoidalProj, realMatToComplex_one],
    by rw [← realMatToComplex_mul, qhNonSolenoidalProj_mul_self],
    by rw [← realMatToComplex_mul, qhSolenoidalProj_mul_self],
    by rw [← realMatToComplex_mul, qhNonSolenoidalProj_mul_qhSolenoidalProj, realMatToComplex_zero],
    by rw [← realMatToComplex_mul, qhSolenoidalProj_mul_qhNonSolenoidalProj, realMatToComplex_zero]⟩

private lemma tendsto_qhScalingConst_nhds_zero {S : Matrix I J ℝ}
    (hP_sol_ne : qhSolenoidalProj S ≠ 0) {Ts Th : ℝ → Matrix I I ℂ}
    (hTs_cont : ContinuousAt Ts 0) (hTh_cont : ContinuousAt Th 0) (hTs₀ : (Ts 0).PosDef) :
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    Tendsto (fun k ↦ qhScalingConst (Ts k) (Th k) P_sol) (𝓝 0)
      (𝓝 (qhScalingConst (Ts 0) (Th 0) P_sol)) := by
  intro P_sol
  have hden : ContinuousAt (fun k ↦ P_sol * Ts k * P_sol) 0 :=
    ((continuousAt_const.mul hTs_cont).mul continuousAt_const)
  exact (hTh_cont.tendsto.norm.div hden.tendsto.norm (norm_sol_ts_sol_pos hP_sol_ne hTs₀).ne').sqrt

end StaticHelpers

section DynamicAsymptotics
variable {J K : Type*} [Fintype J] [Fintype K] {S : Matrix I J ℝ}
  (hP_nsol_ne : qhNonSolenoidalProj S ≠ 0) (hP_sol_ne : qhSolenoidalProj S ≠ 0)
  {Ts Th : ℝ → Matrix I I ℂ} (hTs_cont : ContinuousAt Ts 0) (hTh_cont : ContinuousAt Th 0)
  (hCancel : ∀ k : ℝ,
    realMatToComplex (qhSolenoidalProj S) * Th k = 0 ∧
      Th k * realMatToComplex (qhSolenoidalProj S) = 0)
  (hTs₀ : (Ts 0).PosDef) {A : Matrix I K ℝ} {Gb₀ : Matrix K K ℂ} (hGb₀ : Gb₀.PosDef)
  (hrange : S.rangeProjector = A.rangeProjector)
  (hTh₀ : Th 0 = A.map Complex.ofReal * Gb₀ * Aᵀ.map Complex.ofReal)
include hP_nsol_ne hP_sol_ne hTs_cont hTh_cont hCancel hTs₀ hGb₀ hrange hTh₀

/-- Zero-frequency convergence of `P_k k * efieMatrix k (Ts k) (Th k) * P_k k` to `M₀`. -/
theorem tendsto_precond_efieMatrix_nhdsWithin_zero :
    let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    let P_k := fun k : ℝ ↦ qhPrecondMatrix k (qhScalingConst (Ts k) (Th k) P_sol) P_nsol P_sol
    Tendsto (fun k ↦ P_k k * efieMatrix k (Ts k) (Th k) * P_k k)
      (𝓝[>] 0) (𝓝 (qhLimitMatrix (Ts 0) (Th 0) P_sol)) := by
  intro P_nsol P_sol P_k
  set C_k := fun k : ℝ ↦ qhScalingConst (Ts k) (Th k) P_sol
  have hC₀_pos : 0 < C_k 0 :=
    qhScalingConst_pos_of_posDef hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have hCk_t : Tendsto C_k (𝓝[>] 0) (𝓝 (C_k 0)) :=
    (tendsto_qhScalingConst_nhds_zero hP_sol_ne hTs_cont hTh_cont hTs₀).mono_left nhdsWithin_le_nhds
  have hCk_c : Tendsto (fun k : ℝ ↦ (C_k k : ℂ)) (𝓝[>] 0) (𝓝 (C_k 0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hCk_t
  have hk_c : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTs_w : Tendsto Ts (𝓝[>] 0) (𝓝 (Ts 0)) := hTs_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hTh_w : Tendsto Th (𝓝[>] 0) (𝓝 (Th 0)) := hTh_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hC₀_ne : (C_k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₀_pos.ne'
  have ht₁ : Tendsto (fun k : ℝ ↦ (Complex.I * (C_k k : ℂ)) • (P_sol * Ts k * P_sol)) (𝓝[>] 0)
      (𝓝 ((Complex.I * (C_k 0 : ℂ)) • (P_sol * Ts 0 * P_sol))) :=
    (tendsto_const_nhds.mul hCk_c).smul
      ((tendsto_const_nhds.mul hTs_w).mul tendsto_const_nhds)
  have ht₂ : Tendsto (fun k : ℝ ↦ (Complex.I / (C_k k : ℂ)) • Th k) (𝓝[>] 0)
      (𝓝 ((Complex.I / (C_k 0 : ℂ)) • Th 0)) :=
    ((tendsto_const_nhds (x := Complex.I)).div hCk_c hC₀_ne).smul hTh_w
  have ht₃ : Tendsto (fun k : ℝ ↦ (k : ℂ) • (P_sol * Ts k * P_nsol)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using hk_c.smul ((tendsto_const_nhds.mul hTs_w).mul tendsto_const_nhds)
  have ht₄ : Tendsto (fun k : ℝ ↦ (k : ℂ) • (P_nsol * Ts k * P_sol)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using hk_c.smul ((tendsto_const_nhds.mul hTs_w).mul tendsto_const_nhds)
  have ht₅ : Tendsto
      (fun k : ℝ ↦ (Complex.I * (k : ℂ) ^ 2 / (C_k k : ℂ)) • (P_nsol * Ts k * P_nsol))
      (𝓝[>] 0) (𝓝 0) := by
    have hnum : Tendsto (fun k : ℝ ↦ Complex.I * (k : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hk_c.pow 2)
    have hcoef : Tendsto (fun k : ℝ ↦ Complex.I * (k : ℂ) ^ 2 / (C_k k : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h := hnum.div hCk_c hC₀_ne; rwa [zero_div] at h
    simpa only [zero_smul] using hcoef.smul ((tendsto_const_nhds.mul hTs_w).mul tendsto_const_nhds)
  have h5 : Tendsto (fun k : ℝ ↦ (Complex.I * (C_k k : ℂ)) • (P_sol * Ts k * P_sol) +
      (Complex.I / (C_k k : ℂ)) • Th k - (k : ℂ) • (P_sol * Ts k * P_nsol) -
      (k : ℂ) • (P_nsol * Ts k * P_sol) -
      (Complex.I * (k : ℂ) ^ 2 / (C_k k : ℂ)) • (P_nsol * Ts k * P_nsol))
      (𝓝[>] 0) (𝓝 (qhLimitMatrix (Ts 0) (Th 0) P_sol)) := by
    simpa only [sub_zero, qhLimitMatrix_def, C_k] using
      (((ht₁.add ht₂).sub ht₃).sub ht₄).sub ht₅
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hCk_t.eventually (Ioi_mem_nhds hC₀_pos)] with k hk hCk
  exact (qhPrecondMatrix_mul_efieMatrix_mul_eq hk hCk (proj_realMatToComplex_props S).1
    (hCancel k).1 (hCancel k).2).symm

/-- Eventual invertibility of the preconditioned EFIE matrix as `k → 0⁺`. -/
theorem eventually_isUnit_precond_efieMatrix_nhdsWithin_zero :
    let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    let P_k := fun k : ℝ ↦ qhPrecondMatrix k (qhScalingConst (Ts k) (Th k) P_sol) P_nsol P_sol
    ∀ᶠ k in 𝓝[>] 0, IsUnit (P_k k * efieMatrix k (Ts k) (Th k) * P_k k) := by
  intro P_nsol P_sol P_k
  have hM₀ := isUnit_qhLimitMatrix hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  exact (tendsto_precond_efieMatrix_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont hTh_cont
    hCancel hTs₀ hGb₀ hrange hTh₀).eventually (isOpen_isUnit_matrix.mem_nhds hM₀)

/-- Zero-frequency limit `0 < M₀.l2CondNumber` of the preconditioned condition number. -/
theorem tendsto_precond_efieMatrix_l2CondNumber_nhdsWithin_zero :
    let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    let P_k := fun k : ℝ ↦ qhPrecondMatrix k (qhScalingConst (Ts k) (Th k) P_sol) P_nsol P_sol
    let M₀ := qhLimitMatrix (Ts 0) (Th 0) P_sol
    0 < M₀.l2CondNumber ∧
      Tendsto (fun k ↦ (P_k k * efieMatrix k (Ts k) (Th k) * P_k k).l2CondNumber)
        (𝓝[>] 0) (𝓝 M₀.l2CondNumber) := by
  intro P_nsol P_sol P_k M₀
  have : Nonempty I := nonempty_of_qhNonSolenoidalProj_ne_zero hP_nsol_ne
  have hM₀ : IsUnit M₀ := isUnit_qhLimitMatrix hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have htend := tendsto_precond_efieMatrix_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont hTh_cont
    hCancel hTs₀ hGb₀ hrange hTh₀
  have htend_inv : Tendsto (fun k ↦ (P_k k * efieMatrix k (Ts k) (Th k) * P_k k)⁻¹)
      (𝓝[>] 0) (𝓝 M₀⁻¹) := (continuousAt_inv_of_isUnit hM₀).tendsto.comp htend
  refine ⟨zero_lt_one.trans_le (one_le_l2CondNumber hM₀), ?_⟩
  simp_rw [l2CondNumber_def]; exact htend.norm.mul htend_inv.norm

/-- Low-frequency `O(1)` conditioning stability of the preconditioned EFIE as `k → 0⁺`. -/
theorem isBigO_precond_efieMatrix_l2CondNumber_nhdsWithin_zero :
    let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    let P_k := fun k : ℝ ↦ qhPrecondMatrix k (qhScalingConst (Ts k) (Th k) P_sol) P_nsol P_sol
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun k ↦ (P_k k * efieMatrix k (Ts k) (Th k) * P_k k).l2CondNumber) (fun _ ↦ (1 : ℝ)) := by
  intro P_nsol P_sol P_k
  obtain ⟨hpos, htend⟩ := tendsto_precond_efieMatrix_l2CondNumber_nhdsWithin_zero hP_nsol_ne
    hP_sol_ne hTs_cont hTh_cont hCancel hTs₀ hGb₀ hrange hTh₀
  set κ₀ := (qhLimitMatrix (Ts 0) (Th 0) P_sol).l2CondNumber
  refine Asymptotics.isBigO_iff.mpr ⟨2 * κ₀, ?_⟩
  filter_upwards [htend.eventually (Iio_mem_nhds (by linarith : κ₀ < 2 * κ₀))] with k hk
  rw [Real.norm_of_nonneg (P_k k * efieMatrix k (Ts k) (Th k) * P_k k).l2CondNumber_nonneg,
    norm_one, mul_one]; exact hk.le

/-- Eventual invertibility of the unpreconditioned EFIE matrix as `k → 0⁺`. -/
theorem eventually_isUnit_efieMatrix_nhdsWithin_zero :
    ∀ᶠ k in 𝓝[>] 0, IsUnit (efieMatrix k (Ts k) (Th k)) := by
  set P_nsol := realMatToComplex (qhNonSolenoidalProj S)
  set P_sol := realMatToComplex (qhSolenoidalProj S)
  obtain ⟨hpart, hnsol_idem, hsol_idem, horth₁, horth₂⟩ := proj_realMatToComplex_props S
  set C_k := fun k : ℝ ↦ qhScalingConst (Ts k) (Th k) P_sol
  have hC₀_pos : 0 < C_k 0 :=
    qhScalingConst_pos_of_posDef hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have hCk_t : Tendsto C_k (𝓝[>] 0) (𝓝 (C_k 0)) :=
    (tendsto_qhScalingConst_nhds_zero hP_sol_ne hTs_cont hTh_cont hTs₀).mono_left nhdsWithin_le_nhds
  have hev_M := eventually_isUnit_precond_efieMatrix_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont
    hTh_cont hCancel hTs₀ hGb₀ hrange hTh₀
  filter_upwards [self_mem_nhdsWithin, hCk_t.eventually (Ioi_mem_nhds hC₀_pos), hev_M]
    with k hk hCk hMk
  set P := qhPrecondMatrix k (C_k k) P_nsol P_sol
  set P_inv := qhPrecondInvMatrix k (C_k k) P_nsol P_sol
  have hP'P := qhPrecondInvMatrix_mul_self hk hCk hpart hnsol_idem hsol_idem horth₁ horth₂
  have hPP' := qhPrecondMatrix_mul_inv hk hCk hpart hnsol_idem hsol_idem horth₁ horth₂
  have huPinv : IsUnit P_inv := ⟨⟨P_inv, P, hP'P, hPP'⟩, rfl⟩
  rw [show efieMatrix k (Ts k) (Th k) = P_inv * (P * efieMatrix k (Ts k) (Th k) * P) * P_inv by
    calc efieMatrix k (Ts k) (Th k) = (P_inv * P) * efieMatrix k (Ts k) (Th k) * (P * P_inv) := by
          rw [hP'P, hPP', Matrix.one_mul, Matrix.mul_one]
      _ = P_inv * (P * efieMatrix k (Ts k) (Th k) * P) * P_inv := by simp only [Matrix.mul_assoc]]
  exact (huPinv.mul hMk).mul huPinv

/-- Exact low-frequency `k² κ₂(T(k)) → L > 0` limit for the unpreconditioned EFIE as `k → 0⁺`. -/
theorem tendsto_sq_mul_efieMatrix_l2CondNumber_nhdsWithin_zero :
    let P_sol := realMatToComplex (qhSolenoidalProj S)
    let C₀ := qhScalingConst (Ts 0) (Th 0) P_sol
    let M₀ := qhLimitMatrix (Ts 0) (Th 0) P_sol
    let L := ‖Th 0‖ * ‖(C₀ : ℂ) • (P_sol * M₀⁻¹ * P_sol)‖
    0 < L ∧
      Tendsto (fun k : ℝ ↦ k ^ 2 * (efieMatrix k (Ts k) (Th k)).l2CondNumber) (𝓝[>] 0) (𝓝 L) := by
  intro P_sol C₀ M₀ L
  set P_nsol := realMatToComplex (qhNonSolenoidalProj S)
  obtain ⟨hpart, hnsol_idem, hsol_idem, horth₁, horth₂⟩ := proj_realMatToComplex_props S
  have hTh₀_pos : 0 < ‖Th 0‖ := norm_th0_pos hP_nsol_ne hGb₀ hrange hTh₀
  have hC₀_pos : 0 < C₀ :=
    qhScalingConst_pos_of_posDef hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have hM₀_unit : IsUnit M₀ := isUnit_qhLimitMatrix hP_nsol_ne hP_sol_ne hTs₀ hGb₀ hrange hTh₀
  have hM₀_det : IsUnit M₀.det := M₀.isUnit_iff_isUnit_det.mp hM₀_unit
  have hcomm : P_sol * M₀ = M₀ * P_sol := by
    have hPs : P_sol * (P_sol * Ts 0 * P_sol) = P_sol * Ts 0 * P_sol * P_sol :=
      calc P_sol * (P_sol * Ts 0 * P_sol)
          = (P_sol * P_sol) * Ts 0 * P_sol := by simp only [Matrix.mul_assoc]
        _ = P_sol * Ts 0 * P_sol * P_sol := by
            rw [hsol_idem, Matrix.mul_assoc (P_sol * Ts 0) P_sol P_sol, hsol_idem]
    dsimp only [M₀]; rw [qhLimitMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hPs, (hCancel 0).1, (hCancel 0).2,
      smul_zero]
  have hblock_mul : (P_sol * M₀⁻¹ * P_sol) * M₀ = P_sol :=
    calc (P_sol * M₀⁻¹ * P_sol) * M₀
        = P_sol * M₀⁻¹ * (P_sol * M₀) := by simp only [Matrix.mul_assoc]
      _ = P_sol * (M₀⁻¹ * M₀) * P_sol := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = P_sol := by rw [nonsing_inv_mul M₀ hM₀_det, Matrix.mul_one, hsol_idem]
  have hPsol_ne_c : P_sol ≠ 0 := fun h0 ↦
    hP_sol_ne (realMatToComplex_injective_local (h0.trans realMatToComplex_zero.symm))
  have hblock_ne : (C₀ : ℂ) • (P_sol * M₀⁻¹ * P_sol) ≠ 0 :=
    smul_ne_zero (Complex.ofReal_ne_zero.mpr hC₀_pos.ne') fun hb0 ↦
      hPsol_ne_c (by rw [← hblock_mul, hb0, Matrix.zero_mul])
  have hk_c : Tendsto (fun k : ℝ ↦ (k : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hTs_w : Tendsto Ts (𝓝[>] 0) (𝓝 (Ts 0)) := hTs_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hTh_w : Tendsto Th (𝓝[>] 0) (𝓝 (Th 0)) := hTh_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hkT_lim : Tendsto (fun k : ℝ ↦ (Complex.I * (k : ℂ) ^ 2) • Ts k + (-Complex.I) • Th k)
      (𝓝[>] 0) (𝓝 ((-Complex.I) • Th 0)) := by
    have hc : Tendsto (fun k : ℝ ↦ Complex.I * (k : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hk_c.pow 2)
    have h1 : Tendsto (fun k : ℝ ↦ (Complex.I * (k : ℂ) ^ 2) • Ts k) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using hc.smul hTs_w
    simpa only [zero_add] using h1.add (tendsto_const_nhds.smul hTh_w)
  have hnorm_kT : Tendsto (fun k : ℝ ↦ k * ‖efieMatrix k (Ts k) (Th k)‖) (𝓝[>] 0) (𝓝 ‖Th 0‖) := by
    refine (by simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using hkT_lim.norm :
      Tendsto _ _ (𝓝 ‖Th 0‖)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hsmul_eq : (k : ℂ) • efieMatrix k (Ts k) (Th k) =
        (Complex.I * (k : ℂ) ^ 2) • Ts k + (-Complex.I) • Th k := by
      rw [efieMatrix_def, smul_add, smul_smul, smul_smul]
      congr 2; · ring
      · field_simp; rw [Complex.I_sq]; ring
    rw [← hsmul_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  set C_k := fun k : ℝ ↦ qhScalingConst (Ts k) (Th k) P_sol
  set P_k := fun k : ℝ ↦ qhPrecondMatrix k (C_k k) P_nsol P_sol
  set M_k := fun k : ℝ ↦ P_k k * efieMatrix k (Ts k) (Th k) * P_k k
  have hCk_t : Tendsto C_k (𝓝[>] 0) (𝓝 C₀) :=
    (tendsto_qhScalingConst_nhds_zero hP_sol_ne hTs_cont hTh_cont hTs₀).mono_left nhdsWithin_le_nhds
  have hMk_inv_t : Tendsto (fun k ↦ (M_k k)⁻¹) (𝓝[>] 0) (𝓝 M₀⁻¹) :=
    (continuousAt_inv_of_isUnit hM₀_unit).tendsto.comp
      (tendsto_precond_efieMatrix_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont hTh_cont hCancel
        hTs₀ hGb₀ hrange hTh₀)
  let Q_reg : ℝ → Matrix I I ℂ := fun k ↦
    (Complex.I * ((k / Real.sqrt (C_k k) : ℝ) : ℂ)) • P_nsol + (Real.sqrt (C_k k) : ℂ) • P_sol
  have hQ_t : Tendsto Q_reg (𝓝[>] 0) (𝓝 ((Real.sqrt C₀ : ℂ) • P_sol)) := by
    have hsqrtC : Tendsto (fun k ↦ Real.sqrt (C_k k)) (𝓝[>] 0) (𝓝 (Real.sqrt C₀)) := hCk_t.sqrt
    have hk_r : Tendsto (fun k : ℝ ↦ k) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun k : ℝ ↦ k / Real.sqrt (C_k k)) (𝓝[>] 0) (𝓝 0) := by
      have h := hk_r.div hsqrtC (Real.sqrt_pos.mpr hC₀_pos).ne'; rwa [zero_div] at h
    have hdiv_c : Tendsto (fun k : ℝ ↦ Complex.I * ((k / Real.sqrt (C_k k) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun k : ℝ ↦ ((k / Real.sqrt (C_k k) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hdiv
      simpa only [mul_zero] using (tendsto_const_nhds (x := Complex.I)).mul h
    have hsqrt_c : Tendsto (fun k : ℝ ↦ (Real.sqrt (C_k k) : ℂ)) (𝓝[>] 0)
        (𝓝 (Real.sqrt C₀ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hsqrtC
    simpa only [zero_smul, zero_add] using (hdiv_c.smul (tendsto_const_nhds (x := P_nsol))).add
      (hsqrt_c.smul (tendsto_const_nhds (x := P_sol)))
  have hQM_t : Tendsto (fun k ↦ Q_reg k * (M_k k)⁻¹ * Q_reg k) (𝓝[>] 0)
      (𝓝 ((C₀ : ℂ) • (P_sol * M₀⁻¹ * P_sol))) := by
    have h := (hQ_t.mul hMk_inv_t).mul hQ_t
    rwa [show ((Real.sqrt C₀ : ℂ) • P_sol) * M₀⁻¹ * ((Real.sqrt C₀ : ℂ) • P_sol) =
      (C₀ : ℂ) • (P_sol * M₀⁻¹ * P_sol) by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hC₀_pos.le]] at h
  have hev_M := eventually_isUnit_precond_efieMatrix_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont
    hTh_cont hCancel hTs₀ hGb₀ hrange hTh₀
  have hnorm_kTinv : Tendsto (fun k : ℝ ↦ k * ‖(efieMatrix k (Ts k) (Th k))⁻¹‖) (𝓝[>] 0)
      (𝓝 ‖(C₀ : ℂ) • (P_sol * M₀⁻¹ * P_sol)‖) := by
    refine hQM_t.norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hCk_t.eventually (Ioi_mem_nhds hC₀_pos), hev_M]
      with k (hk : 0 < k) (hCk : 0 < C_k k) hMk
    have hP'P := qhPrecondInvMatrix_mul_self hk hCk hpart hnsol_idem hsol_idem horth₁ horth₂
    have hMk_det : IsUnit (M_k k).det := (M_k k).isUnit_iff_isUnit_det.mp hMk
    have hTinv : (efieMatrix k (Ts k) (Th k))⁻¹ = P_k k * (M_k k)⁻¹ * P_k k := by
      refine Matrix.inv_eq_right_inv ?_
      calc efieMatrix k (Ts k) (Th k) * (P_k k * (M_k k)⁻¹ * P_k k)
          = (qhPrecondInvMatrix k (C_k k) P_nsol P_sol * P_k k) *
              efieMatrix k (Ts k) (Th k) * P_k k * (M_k k)⁻¹ * P_k k := by
            rw [hP'P, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = qhPrecondInvMatrix k (C_k k) P_nsol P_sol * (M_k k * (M_k k)⁻¹) * P_k k := by
            dsimp only [M_k]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv (M_k k) hMk_det, Matrix.mul_one, hP'P]
    have hQ_eq : ((Real.sqrt k : ℝ) : ℂ) • P_k k = Q_reg k := by
      have h1 : ((Real.sqrt k : ℝ) : ℂ) * (Complex.I * (Real.sqrt (k / C_k k) : ℂ)) =
          Complex.I * ((k / Real.sqrt (C_k k) : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_comm ((Real.sqrt k : ℝ) : ℂ) Complex.I, mul_assoc,
          ← Complex.ofReal_mul, Real.sqrt_div hk.le, ← mul_div_assoc, Real.mul_self_sqrt hk.le]
      have h2 : ((Real.sqrt k : ℝ) : ℂ) * (Real.sqrt (C_k k / k) : ℂ) =
          (Real.sqrt (C_k k) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.sqrt_div hCk.le,
          mul_div_cancel₀ _ (Real.sqrt_pos.mpr hk).ne']
      dsimp only [P_k, Q_reg]; rw [qhPrecondMatrix_def, smul_add, smul_smul, smul_smul, h1, h2]
    have hkTinv_eq : Q_reg k * (M_k k)⁻¹ * Q_reg k =
        (k : ℂ) • (efieMatrix k (Ts k) (Th k))⁻¹ := by
      rw [← hQ_eq, hTinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
    rw [hkTinv_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  refine ⟨mul_pos hTh₀_pos (norm_pos_iff.mpr hblock_ne), (hnorm_kT.mul hnorm_kTinv).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with k _; rw [l2CondNumber_def]; ring

/-- Exact `Θ(k⁻²)` low-frequency conditioning breakdown of the unpreconditioned EFIE as `k → 0⁺`. -/
theorem isTheta_efieMatrix_l2CondNumber_nhdsWithin_zero :
    Asymptotics.IsTheta (𝓝[>] 0)
      (fun k : ℝ ↦ (efieMatrix k (Ts k) (Th k)).l2CondNumber) (fun k : ℝ ↦ (k ^ 2)⁻¹) := by
  obtain ⟨hL_pos, htend⟩ := tendsto_sq_mul_efieMatrix_l2CondNumber_nhdsWithin_zero hP_nsol_ne
    hP_sol_ne hTs_cont hTh_cont hCancel hTs₀ hGb₀ hrange hTh₀
  set L := ‖Th 0‖ * ‖(qhScalingConst (Ts 0) (Th 0) (realMatToComplex (qhSolenoidalProj S)) : ℂ) •
    (realMatToComplex (qhSolenoidalProj S) *
      (qhLimitMatrix (Ts 0) (Th 0) (realMatToComplex (qhSolenoidalProj S)))⁻¹ *
      realMatToComplex (qhSolenoidalProj S))‖
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨2 * L, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨2 / L, ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin, htend.eventually (Iio_mem_nhds (by linarith : L < 2 * L))]
      with k (hk : 0 < k) hhi
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
    rw [Real.norm_of_nonneg (efieMatrix k (Ts k) (Th k)).l2CondNumber_nonneg,
      Real.norm_of_nonneg (inv_nonneg.mpr hk2.le)]
    exact (le_div_iff₀' hk2).mpr hhi.le
  · filter_upwards [self_mem_nhdsWithin,
      htend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with k (hk : 0 < k) hlo
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hk2.le),
      Real.norm_of_nonneg (efieMatrix k (Ts k) (Th k)).l2CondNumber_nonneg]
    have hmul : 1 ≤ (2 / L) * (k ^ 2 * (efieMatrix k (Ts k) (Th k)).l2CondNumber) :=
      calc (1 : ℝ) = (2 / L) * (L / 2) := by field_simp [hL_pos.ne']
        _ ≤ (2 / L) * (k ^ 2 * (efieMatrix k (Ts k) (Th k)).l2CondNumber) :=
          mul_le_mul_of_nonneg_left hlo.le (div_pos zero_lt_two hL_pos).le
    exact (inv_le_iff_one_le_mul₀' hk2).mpr (by linarith)

/-- Low-frequency `O(k⁻²)` conditioning bound for the unpreconditioned EFIE as `k → 0⁺`. -/
theorem isBigO_efieMatrix_l2CondNumber_nhdsWithin_zero :
    Asymptotics.IsBigO (𝓝[>] 0)
      (fun k : ℝ ↦ (efieMatrix k (Ts k) (Th k)).l2CondNumber) (fun k : ℝ ↦ (k ^ 2)⁻¹) :=
  (isTheta_efieMatrix_l2CondNumber_nhdsWithin_zero hP_nsol_ne hP_sol_ne hTs_cont hTh_cont
    hCancel hTs₀ hGb₀ hrange hTh₀).1

end DynamicAsymptotics

section Witness

/-- Joint intended-domain consistency witness on `I = Fin 2` simultaneously satisfying the `O(1)`
preconditioned stability law and the `Θ(k⁻²)` unpreconditioned conditioning breakdown. -/
theorem exists_efie_preconditioning_and_breakdown_witness_fin_two :
    ∃ (divPsi : Fin 2 → ℝ) (L : ℝ →ₗ[ℝ] (Fin 1 → ℝ)) (Ts Th : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      let S := abstractStarMatrix divPsi L
      let P_nsol := realMatToComplex (qhNonSolenoidalProj S)
      let P_sol := realMatToComplex (qhSolenoidalProj S)
      let P_k := fun k : ℝ ↦ qhPrecondMatrix k (qhScalingConst (Ts k) (Th k) P_sol) P_nsol P_sol
      Function.Injective L ∧ qhNonSolenoidalProj S ≠ 0 ∧ qhSolenoidalProj S ≠ 0 ∧
        Asymptotics.IsBigO (𝓝[>] 0)
          (fun k ↦ (P_k k * efieMatrix k (Ts k) (Th k) * P_k k).l2CondNumber) (fun _ ↦ (1 : ℝ)) ∧
        Asymptotics.IsTheta (𝓝[>] 0)
          (fun k ↦ (efieMatrix k (Ts k) (Th k)).l2CondNumber) (fun k ↦ (k ^ 2)⁻¹) := by
  let divPsi : Fin 2 → ℝ := ![1, 0]
  let L : ℝ →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun q _ ↦ q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hL : Function.Injective L := fun _ _ hp ↦ congrFun hp 0
  let S₀ := abstractStarMatrix divPsi L
  have hS₀_ne : S₀ ≠ 0 := fun h0 ↦ by simpa [S₀, divPsi, L] using congrFun (congrFun h0 0) 0
  have hPnsol_ne : qhNonSolenoidalProj S₀ ≠ 0 := fun h0 ↦ hS₀_ne <| by
    rw [← qhNonSolenoidalProj_mul_eq_self S₀, h0, Matrix.zero_mul]
  have hPsol_ne : qhSolenoidalProj S₀ ≠ 0 := fun h0 ↦ by
    let v : Fin 2 → ℝ := ![0, 1]
    have hv_ker : S₀ᵀ *ᵥ v = 0 := by
      ext m; fin_cases m; simp [S₀, divPsi, L, v, mulVec, dotProduct, Fin.sum_univ_two]
    have hv_fix := (qhSolenoidalProj_mulVec_eq_self_iff S₀ v).mpr hv_ker
    rw [h0, zero_mulVec] at hv_fix; simpa [v] using congrFun hv_fix 1
  let Ts : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Th : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦
    S₀.map Complex.ofReal * (1 : Matrix (Fin 1) (Fin 1) ℂ) * S₀ᵀ.map Complex.ofReal
  have hCancel : ∀ k : ℝ,
      realMatToComplex (qhSolenoidalProj S₀) * Th k = 0 ∧
        Th k * realMatToComplex (qhSolenoidalProj S₀) = 0 := fun _ ↦
    ⟨qhSolenoidalProj_complex_mul_th_eq_zero S₀ S₀ 1 rfl rfl,
      th_mul_qhSolenoidalProj_complex_eq_zero S₀ S₀ 1 rfl rfl⟩
  exact ⟨divPsi, L, Ts, Th, hL, hPnsol_ne, hPsol_ne,
    isBigO_precond_efieMatrix_l2CondNumber_nhdsWithin_zero hPnsol_ne hPsol_ne
      continuousAt_const continuousAt_const hCancel PosDef.one PosDef.one rfl rfl,
    isTheta_efieMatrix_l2CondNumber_nhdsWithin_zero hPnsol_ne hPsol_ne
      continuousAt_const continuousAt_const hCancel PosDef.one PosDef.one rfl rfl⟩

end Witness
end LowFrequencyConditioning

end Papers.arxiv_2308_15331
