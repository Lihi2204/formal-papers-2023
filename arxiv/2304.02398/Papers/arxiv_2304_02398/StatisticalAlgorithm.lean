module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v1), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.StatisticalTransmit
public import Papers.arxiv_2304_02398.StatisticalReflection
public import Papers.arxiv_2304_02398.BenchmarkSchemes

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Statistical-CSI BTI Witnesses, Thermal-Noise Counterexample, and Alternating Optimization

Joint non-vacuity and erratum counterexamples for the statistical-CSI Bernstein-type inequality
relaxations, rank-one duality between transmit and reflection BTI blocks, and monotone descent,
convergence, and finite-iteration $\varepsilon$-stopping of the statistical-CSI alternating
optimization algorithm solving Problem **P7** from Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
Multicast Communications*, `arXiv:2304.02398v1` (`FINAL_VERSION.tex`), formalized under standard
Lean axioms.

## Main declarations

- **Rank-one transmit/reflection BTI duality**: `jwMat_outerProd_eq_jvCorr_outerProd`,
  `constraintC2Bw1_outerProd_iff_c21FirstCorr`, `constraintC2Bw2New_outerProd_iff_c21SecondCorr`,
  `constraintC2Bw3_outerProd_iff_c21ThirdCorr`.
- **Statistical BTI witness and erratum counterexamples**:
  `exists_statisticalBti_nontrivial`, `exists_c21Paper_not_constraintC20`,
  `exists_isOptimalP10Corr_strictly_increases_power`,
  `exists_isOptimalP9P10Paper_strictly_increases_power`.
- **Statistical-CSI alternating optimization**: `aoStepStat_monotone_descent`,
  `aoIterateStat_antitone_power`, `aoIterateStat_tendsto_power`,
  `aoIterateStat_exists_stopping_step`, `exists_aoStepStat_nontrivial`,
  `exists_aoIterateStat_nontrivial`.

## Source correspondence

- Section 4.1–4.2 (`FINAL_VERSION.tex` lines 598–685): `jwMat_outerProd_eq_jvCorr_outerProd`,
  `exists_statisticalBti_nontrivial`, `exists_c21Paper_not_constraintC20`,
  `exists_isOptimalP10Corr_strictly_increases_power`,
  `exists_isOptimalP9P10Paper_strictly_increases_power`, `aoStepStat_monotone_descent`,
  `aoIterateStat_antitone_power`, `aoIterateStat_tendsto_power`,
  `aoIterateStat_exists_stopping_step`, `exists_aoStepStat_nontrivial`,
  `exists_aoIterateStat_nontrivial`.

## Formalization Notes

- **Section 4.2 (`FINAL_VERSION.tex` lines 635–685)**: (1) Using literal $\bm{J}_v =
  \mathrm{diag}(\bm{G}\bm{w}) \bm{V} \mathrm{diag}(\bm{G}\bm{w})^H - \sigma_I^2 \gamma_e \bm{V}$
  in `(30)`–`(32)` omits $\mathrm{diag}(\mathrm{diag}(\bm{V}))$; theorem
  `exists_c21Paper_not_constraintC20` constructs a non-degenerate active-RIS configuration where
  `ConstraintC21FirstPaper ∧ ConstraintC21SecondPaper ∧ ConstraintC21ThirdPaper` holds at
  `V = outerProd v` yet `ConstraintC20` fails. (2) Maximizing the slack-augmented **P10** objective
  over `FeasibleP10Corr` (or `FeasibleP10Paper`) can strictly increase `objectiveP4` and
  `totalPowerActive` relative to the previous iterate
  (`exists_isOptimalP10Corr_strictly_increases_power`,
  `exists_isOptimalP9P10Paper_strictly_increases_power`); monotone descent holds when the
  reflection update solves `IsOptimalP9Corr` (`aoStepStat_monotone_descent`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. Rank-One Transmit/Reflection BTI Duality -/

/-- On rank-one matrices `W = outerProd w` and `V = outerProd v`, `jwMat` and `jvCorr` coincide. -/
theorem jwMat_outerProd_eq_jvCorr_outerProd {N M : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) (γe σISq : ℝ) :
    jwMat G v (outerProd w) γe σISq = jvCorr G w (outerProd v) γe σISq := by
  rw [jwMat_def, jvCorr_def]
  have hdiag_ct : ∀ d : Fin M → ℂ, (Matrix.diagonal d)ᴴ = Matrix.diagonal (star d) := fun d ↦ by
    ext a b; by_cases h : a = b <;> simp [h, Matrix.conjTranspose_apply, eq_comm]
  congr 1
  · rw [reflectionDiag_def, hdiag_ct, hdiag_ct,
      show Matrix.diagonal v * G * outerProd w * Gᴴ * Matrix.diagonal (star v) =
        Matrix.diagonal v * (G * outerProd w * Gᴴ) * Matrix.diagonal (star v) by
        simp only [Matrix.mul_assoc]]
    ext i j
    have hmul : (G * outerProd w * Gᴴ) i j = (G *ᵥ w) i * star ((G *ᵥ w) j) := by
      simp only [Matrix.mul_apply, outerProd_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hmul, outerProd_apply, Pi.star_apply]
    ring
  · congr 1; ext i j; by_cases hij : i = j
    · subst hij; simp [reflectionDiag_def, Matrix.mul_apply, Matrix.diagonal_apply, outerProd_apply]
    · simp [reflectionDiag_def, Matrix.mul_apply, Matrix.diagonal_apply, hij]

/-- Equivalence between `ConstraintC2Bw1` at `outerProd w` and `ConstraintC21FirstCorr` at
`outerProd v`. -/
theorem constraintC2Bw1_outerProd_iff_c21FirstCorr {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (εg εh ρ e f : Fin Q → ℝ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC2Bw1 ch nc pt εg εh ρ e f (outerProd w) v ↔
      ConstraintC21FirstCorr ch nc pt εg εh ρ e f w (outerProd v) := by
  rw [constraintC2Bw1_def, constraintC21FirstCorr_def]
  refine forall_congr' fun q ↦ ?_
  rw [bMatW_def, bScalW_def, bMatVCorr_def, bScalVCorr_def, jwMat_outerProd_eq_jvCorr_outerProd]

/-- Equivalence between `ConstraintC2Bw2New` at `outerProd w` and `ConstraintC21SecondCorr` at
`outerProd v`. -/
theorem constraintC2Bw2New_outerProd_iff_c21SecondCorr {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (εg εh e : Fin Q → ℝ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC2Bw2New ch nc pt εg εh e (outerProd w) v ↔
      ConstraintC21SecondCorr ch nc pt εg εh e w (outerProd v) := by
  rw [constraintC2Bw2New_def, constraintC21SecondCorr_def]
  refine forall_congr' fun q ↦ ?_
  rw [jwMat_outerProd_eq_jvCorr_outerProd]

/-- Equivalence between `ConstraintC2Bw3` at `outerProd w` and `ConstraintC21ThirdCorr` at
`outerProd v`. -/
theorem constraintC2Bw3_outerProd_iff_c21ThirdCorr {N M K Q : ℕ} (ch : ChannelWeights N M K Q)
    (nc : NoiseVariances K Q) (pt : PowerThresholds) (εg εh f : Fin Q → ℝ)
    (w : Fin N → ℂ) (v : Fin M → ℂ) :
    ConstraintC2Bw3 ch nc pt εg εh f (outerProd w) v ↔
      ConstraintC21ThirdCorr ch nc pt εg εh f w (outerProd v) := by
  rw [constraintC2Bw3_def, constraintC21ThirdCorr_def]
  refine forall_congr' fun q ↦ ?_
  rw [bMatW_def, bMatVCorr_def, jwMat_outerProd_eq_jvCorr_outerProd]

/-! ### 2. Statistical BTI Non-Vacuity and Literal `(30)`–`(32)` Erratum Counterexample -/

/-- Non-vacuity witness: `ConstraintC2Bw1 ∧ ConstraintC2Bw2New ∧ ConstraintC2Bw3` and
`ConstraintC21FirstCorr ∧ ConstraintC21SecondCorr ∧ ConstraintC21ThirdCorr` are simultaneously
inhabited on a non-degenerate `N = 2, M = 2, K = 1, Q = 1` configuration with all standing
positivity bounds and `1 < pt.η`. -/
theorem exists_statisticalBti_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ e f : Fin 1 → ℝ) (w v : Fin 2 → ℂ),
      (∀ q : Fin 1, 0 < εg q ∧ 0 < εh q ∧ 0 < ρ q ∧ ρ q < 1 ∧ 0 < nc.σeSq q) ∧
        (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ 0 < nc.σISq ∧
        0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧
        w ≠ 0 ∧ v ≠ 0 ∧
        ConstraintC2Bw1 ch nc pt εg εh ρ e f (outerProd w) v ∧
        ConstraintC2Bw2New ch nc pt εg εh e (outerProd w) v ∧
        ConstraintC2Bw3 ch nc pt εg εh f (outerProd w) v ∧
        ConstraintC21FirstCorr ch nc pt εg εh ρ e f w (outerProd v) ∧
        ConstraintC21SecondCorr ch nc pt εg εh e w (outerProd v) ∧
        ConstraintC21ThirdCorr ch nc pt εg εh f w (outerProd v) := by
  let e₀ : Fin 2 → ℂ := ![1, 0]; let e₁ : Fin 2 → ℂ := ![0, 1]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ e₁,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ e₁ }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 100, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 4, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let εg : Fin 1 → ℝ := fun _ ↦ 1 / 2; let εh : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ρ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let e : Fin 1 → ℝ := fun _ ↦ 2
  let f : Fin 1 → ℝ := fun _ ↦ 1
  have hw0 : e₀ ≠ 0 := by intro h0; have := congrFun h0 0; norm_num [e₀] at this
  refine ⟨ch, nc, pt, εg, εh, ρ, e, f, e₀, e₀,
    fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun _ ↦ zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    by norm_num, zero_lt_one, zero_lt_one, by decide, hw0, hw0, ?_⟩
  have hjw_eq : jwMat ch.G e₀ (outerProd e₀) pt.γe nc.σISq = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jwMat_def, ch, e₀, pt, nc, reflectionDiag_def, outerProd_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
  have htr_w : (statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) (outerProd e₀) (1 / 2) (1 / 2)).trace.re =
      -(1 / 4) := by
    rw [statBMat_trace_re, Matrix.trace_zero, Complex.zero_re, re_trace_outerProd, l2NormSq_eq_sum]
    simp [e₀, Fin.sum_univ_two]; norm_num
  have hmul0 : outerProd e₀ *ᵥ e₁ = 0 := by
    ext i; fin_cases i <;>
      simp [outerProd_apply, e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hscal_w : statBScal (0 : Matrix (Fin 2) (Fin 2) ℂ) (outerProd e₀) e₁ e₁ 1 100 = 100 := by
    rw [statBScal_def, Matrix.zero_mulVec, dotProduct_zero, Complex.zero_re, sub_zero, hmul0,
      dotProduct_zero, Complex.zero_re, sub_zero]; norm_num
  have hW_frob : ∑ i : Fin 2, ∑ j : Fin 2, ‖outerProd e₀ i j‖ ^ 2 = 1 := by
    simp [e₀, outerProd_apply, Fin.sum_univ_two]
  have hnorm_soc : ‖WithLp.toLp 2 (statSocVec (0 : Matrix (Fin 2) (Fin 2) ℂ) (outerProd e₀)
      e₁ e₁ (1 / 2) (1 / 2))‖ = 1 / 4 := by
    rw [norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
      Matrix.zero_mulVec, hmul0, l2NormSq_zero, hW_frob]
    simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
    rw [show (1 / 2 : ℝ) ^ 4 * 1 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpsd_blk : ((1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) +
      statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) (outerProd e₀) (1 / 2) (1 / 2)).PosSemidef := by
    have hdiag_eq : (1 : ℝ) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) +
          statBMat (0 : Matrix (Fin 2) (Fin 2) ℂ) (outerProd e₀) (1 / 2) (1 / 2) =
          Matrix.diagonal (Sum.elim (fun _ : Fin 2 ↦ (1 : ℂ)) ![3 / 4, 1]) := by
      ext i j; rcases i with i | i <;> rcases j with j | j
      · fin_cases i <;> fin_cases j <;> simp [statBMat_apply_inl_inl]
      · simp
      · simp
      · fin_cases i <;> fin_cases j <;> simp [statBMat_apply_inr_inr, e₀, outerProd_apply]
        norm_num
    rw [hdiag_eq, Matrix.posSemidef_diagonal_iff]; rintro (i | i); · simp
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Sum.elim_inr, Matrix.cons_val_zero]
        rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.zero_le_real]; norm_num
      · simp
  have hlin_ok : 0 ≤ -(1 / 4 : ℝ) - √(2 * Real.log (1 / (1 / 2 : ℝ))) * 2 +
      Real.log (1 / 2 : ℝ) * 1 + 100 := by
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    nlinarith
  have hc1 : ConstraintC2Bw1 ch nc pt εg εh ρ e f (outerProd e₀) e₀ := fun q ↦ by
    rw [bMatW_def, bScalW_def, hjw_eq]
    dsimp only [εg, εh, ρ, e, f, ch, nc, pt]; rw [htr_w, hscal_w]; exact hlin_ok
  have hc2 : ConstraintC2Bw2New ch nc pt εg εh e (outerProd e₀) e₀ := fun q ↦ by
    rw [hjw_eq]; dsimp only [ch, εg, εh, e]; rw [hnorm_soc]; norm_num
  have hc3 : ConstraintC2Bw3 ch nc pt εg εh f (outerProd e₀) e₀ := fun q ↦
    ⟨by simpa [bMatW_def, hjw_eq, εg, εh, f] using hpsd_blk, by norm_num [f]⟩
  exact ⟨hc1, hc2, hc3,
    (constraintC2Bw1_outerProd_iff_c21FirstCorr ch nc pt εg εh ρ e f e₀ e₀).mp hc1,
    (constraintC2Bw2New_outerProd_iff_c21SecondCorr ch nc pt εg εh e e₀ e₀).mp hc2,
    (constraintC2Bw3_outerProd_iff_c21ThirdCorr ch nc pt εg εh f e₀ e₀).mp hc3⟩

private lemma norm_re_star_dotProduct_mulVec_le_frob {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    |(star z ⬝ᵥ (A *ᵥ z)).re| ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) * ∑ i, ‖z i‖ ^ 2 := by
  have hre : |(star z ⬝ᵥ (A *ᵥ z)).re| ≤ ∑ i, ∑ j, ‖A i j‖ * ‖z i‖ * ‖z j‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_; rw [dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star, Matrix.mulVec, dotProduct]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by rw [norm_mul]; exact le_of_eq (by ring)
  have hcs : (∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖z i‖ * ‖z j‖) ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ‖z i‖ ^ 2) ^ 2 := by
    have hsum_eq : ∑ i : ι, ∑ j : ι, ‖A i j‖ * ‖z i‖ * ‖z j‖ =
        ∑ p : ι × ι, ‖A p.1 p.2‖ * (‖z p.1‖ * ‖z p.2‖) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hz_eq : (∑ i : ι, ‖z i‖ ^ 2) ^ 2 = ∑ p : ι × ι, (‖z p.1‖ * ‖z p.2‖) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hA_eq : ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 = ∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
    rw [hsum_eq, hz_eq, hA_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : ι × ι ↦ ‖A p.1 p.2‖) (fun p : ι × ι ↦ ‖z p.1‖ * ‖z p.2‖)
  refine hre.trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by positivity) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hcs

private lemma posSemidef_smul_one_add_of_frob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {f : ℝ} (hf : 0 ≤ f)
    (hfrob : ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ f ^ 2) : (f • (1 : Matrix ι ι ℂ) + B).PosSemidef := by
  have h1 : (f • (1 : Matrix ι ι ℂ)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.conjTranspose_apply, eq_comm]
  have hsum_herm : (f • (1 : Matrix ι ι ℂ) + B).IsHermitian := h1.add hB
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsum_herm fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hsum_herm.star_dotProduct_mulVec_comm z z)⟩
  change 0 ≤ (star z ⬝ᵥ ((f • (1 : Matrix ι ι ℂ) + B) *ᵥ z)).re
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, Complex.add_re, Complex.smul_re, smul_eq_mul]
  have h1z : (star z ⬝ᵥ z).re = ∑ i : ι, ‖z i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  have hle : |(star z ⬝ᵥ (B *ᵥ z)).re| ≤ f * ∑ i, ‖z i‖ ^ 2 :=
    (norm_re_star_dotProduct_mulVec_le_frob B z).trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_iff).mpr ⟨hf, hfrob⟩) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [h1z]; linarith [(neg_abs_le (star z ⬝ᵥ (B *ᵥ z)).re).trans' (neg_le_neg hle)]

/-- Non-degenerate counterexample (`N = 2, M = 2, K = 1, Q = 1`, `0 < εg, 0 < εh, 0 < ρ < 1`,
`1 < pt.η`, all noise and threshold parameters positive, `ConstraintC5`) showing
`ConstraintC21FirstPaper ∧ ConstraintC21SecondPaper ∧ ConstraintC21ThirdPaper` does not imply
`ConstraintC20` for `V = outerProd v`. -/
theorem exists_c21Paper_not_constraintC20 :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eTilde fTilde : Fin 1 → ℝ) (w v : Fin 2 → ℂ),
      (∀ q : Fin 1, 0 < εg q ∧ 0 < εh q ∧ 0 < ρ q ∧ ρ q < 1 ∧ 0 < nc.σeSq q) ∧
        (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ 0 < nc.σISq ∧
        0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.PSW ∧ 0 < pt.PDC ∧
        0 < pt.L ∧ ConstraintC5 pt.η v ∧ w ≠ 0 ∧ v ≠ 0 ∧
        ConstraintC21FirstPaper ch nc pt εg εh ρ eTilde fTilde w (outerProd v) ∧
        ConstraintC21SecondPaper ch nc pt εg εh eTilde w (outerProd v) ∧
        ConstraintC21ThirdPaper ch nc pt εg εh fTilde w (outerProd v) ∧
        ¬ ConstraintC20 (TauCeti.Probability.properComplexGaussianMeasure 0 1) ch nc pt ρ
            (isoErrH εh (fun _ z ↦ z)) (isoErrG εg (fun _ z ↦ z)) w v := by
  let w : Fin 2 → ℂ := ![4, 0]; let v : Fin 2 → ℂ := ![1, 1]; let gHat : Fin 2 → ℂ := ![1, 1]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ ![1, 0], hSU := ![1, 0], hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ ![1, 0], gSU := ![1, 0], gEveHat := fun _ ↦ gHat }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 13, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 4, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let qchi : ℝ := (TauCeti.Probability.chiSquaredMeasure (2 * (2 : ℝ))).quantile (3 / 4)
  let R0 : ℝ := √((1 / 2 : ℝ) * qchi) + 1; let ε0 : ℝ := 1 / (100 * R0)
  let εg : Fin 1 → ℝ := fun _ ↦ ε0; let εh : Fin 1 → ℝ := fun _ ↦ ε0
  let ρ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let eTilde : Fin 1 → ℝ := fun _ ↦ 1 / 4; let fTilde : Fin 1 → ℝ := fun _ ↦ 1 / 4
  have hR0_ge : 1 ≤ R0 := by dsimp [R0]; linarith [Real.sqrt_nonneg ((1 / 2 : ℝ) * qchi)]
  have hε0_pos : 0 < ε0 := by dsimp [ε0]; positivity
  have hε0_le : ε0 ≤ 1 / 100 := by
    dsimp [ε0]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε2 : ε0 ^ 2 ≤ 1 / 10000 := (pow_le_pow_left₀ hε0_pos.le hε0_le 2).trans (by norm_num)
  have hε4 : ε0 ^ 4 ≤ 1 / 100000000 :=
    (show ε0 ^ 4 = (ε0 ^ 2) ^ 2 by ring) ▸
      (pow_le_pow_left₀ (sq_nonneg _) hε2 2).trans (by norm_num)
  have hw0 : w ≠ 0 := by intro h0; have := congrFun h0 0; norm_num [w] at this
  have hv0 : v ≠ 0 := by intro h0; have := congrFun h0 0; norm_num [v] at this
  let μ : Measure (Fin 2 ⊕ Fin 2 → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 1
  have hJ_entries : jvPaper ch.G w (outerProd v) pt.γe nc.σISq =
      Matrix.of ![![15, -1], ![-1, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jvPaper_def, ch, w, v, pt, nc, outerProd_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hW_entries : outerProd w = Matrix.diagonal ![16, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w, outerProd_apply]; norm_num
  have htr : (bMatVPaper ch nc pt εg εh w (outerProd v) 0).trace.re = -(30 * ε0 ^ 2) := by
    rw [bMatVPaper_def, statBMat_trace_re, hJ_entries, hW_entries]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq, Complex.add_re,
      Complex.zero_re]
    norm_num [εg, εh]; ring
  have hscal : bScalVPaper ch nc pt w (outerProd v) 0 = 1 := by
    rw [bScalVPaper_def, statBScal_def, hJ_entries, hW_entries]
    simp [ch, gHat, pt, nc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hJ_frob : ∑ i : Fin 2, ∑ j : Fin 2,
      ‖jvPaper ch.G w (outerProd v) pt.γe nc.σISq i j‖ ^ 2 = 228 := by
    rw [hJ_entries]; simp [Fin.sum_univ_two, Matrix.of_apply]; norm_num
  have hW_frob : ∑ i : Fin 2, ∑ j : Fin 2, ‖outerProd w i j‖ ^ 2 = 256 := by
    rw [hW_entries]; simp [Fin.sum_univ_two]; norm_num
  have hJg : l2NormSq (jvPaper ch.G w (outerProd v) pt.γe nc.σISq *ᵥ gHat) = 200 := by
    rw [hJ_entries, l2NormSq_eq_sum]
    simp [gHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hsoc_le : ‖WithLp.toLp 2 (statSocVec (jvPaper ch.G w (outerProd v) pt.γe nc.σISq)
      (outerProd w) gHat 0 ε0 ε0)‖ ≤ 1 / 4 := by
    rw [norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
      hJ_frob, hW_frob, hJg, Matrix.mulVec_zero, l2NormSq_zero]
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have hC5_v : ConstraintC5 pt.η v := by
    rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [v, pt]
  refine ⟨ch, nc, pt, εg, εh, ρ, eTilde, fTilde, w, v,
    fun _ ↦ ⟨hε0_pos, hε0_pos, by norm_num, by norm_num, by norm_num⟩,
    fun _ ↦ zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    by norm_num, zero_lt_one, zero_lt_one, by decide, hC5_v, hw0, hv0, ?_, ?_, ?_, ?_⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0; rw [htr, hscal]
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq2 : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    change 0 ≤ -(30 * ε0 ^ 2) - √(2 * Real.log (1 / (1 / 2 : ℝ))) * (1 / 4) +
      Real.log (1 / 2 : ℝ) * (1 / 4) + 1
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    nlinarith
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0; simpa [ch, εg, εh, eTilde] using hsoc_le
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    refine ⟨posSemidef_smul_one_add_of_frob_le
      (bMatVPaper_isHermitian ch nc pt εg εh w (outerProd_isHermitian v) 0)
      (by norm_num) ?_, by norm_num [fTilde]⟩
    have hsub : ∑ i, ∑ j, ‖bMatVPaper ch nc pt εg εh w (outerProd v) 0 i j‖ ^ 2 ≤
        ‖WithLp.toLp 2 (statSocVec (jvPaper ch.G w (outerProd v) pt.γe nc.σISq)
          (outerProd w) gHat 0 ε0 ε0)‖ ^ 2 := by
      rw [norm_statSocVec_eq_sqrt, Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) hsoc_le 2)
  · intro hc20; have hq := hc20 0
    have hlaw_g : HasLaw (isoErrG εg (fun _ z ↦ z) 0)
        (TauCeti.Probability.properComplexGaussianMeasure 0 (((ε0 ^ 2 : ℝ) : ℂ) • 1)) μ :=
      (hasStatisticalCsiLaw_isoErr εg εg (fun _ z ↦ z) (fun _ ↦ HasLaw.id) 0).2.2.2
    have hprob_g : μ.real {z | ‖WithLp.toLp 2 (isoErrG εg (fun _ z ↦ z) 0 z)‖ ≤
        boundedRadiusCalibrated 2 ε0 (1 / 4)} = 3 / 4 := by
      simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using
        prob_norm_le_boundedRadiusCalibrated_eq ε0 (1 / 4) (by norm_num) hε0_pos
          (by norm_num) (by norm_num) hlaw_g
    have hrad_lt : boundedRadiusCalibrated 2 ε0 (1 / 4) ≤ 1 / 100 := by
      rw [boundedRadiusCalibrated_def, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
        show (2 * (2 : ℕ) : ℝ) = 2 * (2 : ℝ) by norm_num]
      have hqchi0 : 0 ≤ qchi := by
        dsimp [qchi]; rw [TauCeti.Probability.quantile_chiSquaredMeasure (by norm_num)
          ⟨by norm_num, by norm_num⟩]
        exact mul_nonneg zero_le_two (TauCeti.inverseRegularizedGamma_nonneg _ _)
      have hR0_pos : 0 < R0 := by linarith
      have hmul_le : ε0 * √((1 / 2 : ℝ) * qchi) ≤ 1 / 100 := by
        have h1 : ε0 * √((1 / 2 : ℝ) * qchi) ≤ ε0 * R0 :=
          mul_le_mul_of_nonneg_left (by dsimp [R0]; linarith) hε0_pos.le
        have h2 : ε0 * R0 = 1 / 100 := by dsimp [ε0]; field_simp [hR0_pos.ne']
        linarith
      have hsq := pow_le_pow_left₀ (mul_nonneg hε0_pos.le (Real.sqrt_nonneg _)) hmul_le 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hqchi0)] at hsq
      change √(ε0 ^ 2 / 2 * qchi) ≤ 1 / 100; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    have hsub_disj : {z | ‖WithLp.toLp 2 (isoErrG εg (fun _ z ↦ z) 0 z)‖ ≤
          boundedRadiusCalibrated 2 ε0 (1 / 4)} ⊆
        {z | eveSnr ch nc (reflectionDiag v) w 0 (isoErrH εh (fun _ z ↦ z) 0 z)
          (isoErrG εg (fun _ z ↦ z) 0 z) ≤ pt.γe}ᶜ := by
      intro z hz hle; rw [Set.mem_ofPred_eq] at hz; have hnorm_le := hz.trans hrad_lt
      have hcoord_le (i : Fin 2) : ‖isoErrG εg (fun _ z ↦ z) 0 z i‖ ≤ 1 / 100 := by
        have hi : ‖isoErrG εg (fun _ z ↦ z) 0 z i‖ ^ 2 ≤
            ‖WithLp.toLp 2 (isoErrG εg (fun _ z ↦ z) 0 z)‖ ^ 2 := by
          rw [← l2NormSq_def, l2NormSq_eq_sum, Fin.sum_univ_two]
          fin_cases i <;> [exact le_add_of_nonneg_right (sq_nonneg _);
            exact le_add_of_nonneg_left (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
          (hi.trans ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm_le))
      have h10 : (99 / 100 : ℝ) ≤ ‖(1 : ℂ) + isoErrG εg (fun _ z ↦ z) 0 z 0‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-(isoErrG εg (fun _ z ↦ z) 0 z 0))
        rw [sub_neg_eq_add, norm_one, norm_neg] at htri; linarith [hcoord_le 0]
      have h11 : ‖(1 : ℂ) + isoErrG εg (fun _ z ↦ z) 0 z 1‖ ≤ 101 / 100 := by
        have htri := norm_add_le (1 : ℂ) (isoErrG εg (fun _ z ↦ z) 0 z 1)
        rw [norm_one] at htri; linarith [hcoord_le 1]
      change eveSnr ch nc (reflectionDiag v) w 0 (isoErrH εh (fun _ z ↦ z) 0 z)
        (isoErrG εg (fun _ z ↦ z) 0 z) ≤ pt.γe at hle
      rw [eveSnr_le_iff_jvCorr ch nc pt v w 0 (by norm_num [nc]) zero_le_one] at hle
      have hquad_pos : 0 ≤ (star (ch.hEveHat 0 + isoErrH εh (fun _ z ↦ z) 0 z) ⬝ᵥ
          (outerProd w *ᵥ (ch.hEveHat 0 + isoErrH εh (fun _ z ↦ z) 0 z))).re := by
        rw [re_dotProduct_outerProd_mulVec]; positivity
      have hjv_corr : (star (ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z) ⬝ᵥ
          (jvCorr ch.G w (outerProd v) pt.γe nc.σISq *ᵥ
            (ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z))).re =
          15 * ‖(1 : ℂ) + isoErrG εg (fun _ z ↦ z) 0 z 0‖ ^ 2 -
            ‖(1 : ℂ) + isoErrG εg (fun _ z ↦ z) 0 z 1‖ ^ 2 := by
        rw [re_quad_jvCorr_outerProd, l2NormSq_vecMul_reflectionDiag]
        have hgv : reflectionDiag v *ᵥ (ch.G *ᵥ w) = ![4, 0] := by
          ext i; fin_cases i <;> simp [ch, v, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have hd1 : star (ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z) ⬝ᵥ
            (reflectionDiag v *ᵥ (ch.G *ᵥ w)) =
            4 * star ((1 : ℂ) + isoErrG εg (fun _ z ↦ z) 0 z 0) := by
          rw [hgv, dotProduct, Fin.sum_univ_two]
          simp only [ch, gHat, Pi.star_apply, Pi.add_apply, Matrix.cons_val_zero, Fin.isValue,
            Matrix.cons_val_one, mul_zero, add_zero]; ring
        rw [hd1, norm_mul, Complex.norm_ofNat, norm_star, mul_pow]
        simp [ch, gHat, v, pt, nc, Fin.sum_univ_two]; ring
      change _ ≤ (1 : ℝ) * 13 at hle
      linarith [(sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr h10,
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h11]
    have hmeas_eve : MeasurableSet {z | eveSnr ch nc (reflectionDiag v) w 0
        (isoErrH εh (fun _ z ↦ z) 0 z) (isoErrG εg (fun _ z ↦ z) 0 z) ≤ pt.γe} := by
      have hcont_h : Continuous fun z : Fin 2 ⊕ Fin 2 → ℂ ↦ isoErrH εh (fun _ z ↦ z) 0 z :=
        continuous_pi fun n ↦ continuous_const.mul (continuous_apply (Sum.inr n))
      have hcont_g : Continuous fun z : Fin 2 ⊕ Fin 2 → ℂ ↦ isoErrG εg (fun _ z ↦ z) 0 z :=
        continuous_pi fun m ↦ continuous_const.mul (continuous_apply (Sum.inl m))
      have hcont : Continuous fun z : Fin 2 ⊕ Fin 2 → ℂ ↦
          eveSnr ch nc (reflectionDiag v) w 0 (isoErrH εh (fun _ z ↦ z) 0 z)
            (isoErrG εg (fun _ z ↦ z) 0 z) := by
        have heq : (fun z : Fin 2 ⊕ Fin 2 → ℂ ↦ eveSnr ch nc (reflectionDiag v) w 0
            (isoErrH εh (fun _ z ↦ z) 0 z) (isoErrG εg (fun _ z ↦ z) 0 z)) =
            fun z ↦ (‖star (ch.hEveHat 0 + isoErrH εh (fun _ z ↦ z) 0 z) ⬝ᵥ w‖ ^ 2 +
              ‖star (ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z) ⬝ᵥ
                (reflectionDiag v *ᵥ (ch.G *ᵥ w))‖ ^ 2) /
              (nc.σeSq 0 + nc.σISq * ∑ m : Fin 2,
                ‖(ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z) m‖ ^ 2 * ‖v m‖ ^ 2) := by
          ext z; rw [eveSnr_def, avgBpskSnr_eq_parallelogram, l2NormSq_vecMul_reflectionDiag]
        rw [heq]; refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
        have hnn : 0 ≤ nc.σISq * ∑ m : Fin 2,
            ‖(ch.gEveHat 0 + isoErrG εg (fun _ z ↦ z) 0 z) m‖ ^ 2 * ‖v m‖ ^ 2 :=
          mul_nonneg zero_le_one (Finset.sum_nonneg fun m _ ↦ by positivity)
        change (13 : ℝ) + _ ≠ 0; linarith
      exact measurableSet_le hcont.measurable measurable_const
    have hm := measureReal_mono hsub_disj (μ := μ)
    rw [measureReal_compl hmeas_eve, probReal_univ] at hm
    change (1 - (1 / 2 : ℝ)) ≤ _ at hq; linarith

/-! ### 3. Statistical-CSI Alternating Optimization Descent, Convergence, and Stopping -/

/-- One statistical-CSI alternating-optimization outer step via `(P8Relaxed, P9Corr)` preserves
`FeasibleP7` and the transmit BTI invariant while decreasing `totalPowerActive` monotonically. -/
theorem aoStepStat_monotone_descent {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (εg εh ρ : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
    (hη : 0 ≤ pt.η) (hi : ∀ q : Fin Q,
      HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    {w₀ w₁ : Fin N → ℂ} {v₀ v₁ : Fin M → ℂ} {e₀ f₀ : Fin Q → ℝ}
    (hC1_0 : ConstraintC1 ch nc pt w₀ v₀) (hC3_0 : ConstraintC3 ch nc pt w₀ v₀)
    (hC4_0 : ConstraintC4 ch nc pt w₀ v₀) (hC5_0 : ConstraintC5 pt.η v₀)
    (hb1_0 : ConstraintC2Bw1 ch nc pt εg εh ρ e₀ f₀ (outerProd w₀) v₀)
    (hb2_0 : ConstraintC2Bw2New ch nc pt εg εh e₀ (outerProd w₀) v₀)
    (hb3_0 : ConstraintC2Bw3 ch nc pt εg εh f₀ (outerProd w₀) v₀)
    {W₁ : Matrix (Fin N) (Fin N) ℂ} {e₁ f₁ : Fin Q → ℝ}
    (hP8_opt : IsOptimalP8Relaxed ch nc pt εg εh ρ v₀ W₁ e₁ f₁) (hW₁ : W₁ = outerProd w₁)
    {V₁ : Matrix (Fin M) (Fin M) ℂ} {eTilde₁ fTilde₁ : Fin Q → ℝ}
    (hP9_opt : IsOptimalP9Corr ch nc pt εg εh ρ w₁ V₁ eTilde₁ fTilde₁) (hV₁ : V₁ = outerProd v₁) :
    FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
        (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec) w₁ v₁ ∧
      ConstraintC2Bw1 ch nc pt εg εh ρ eTilde₁ fTilde₁ (outerProd w₁) v₁ ∧
      ConstraintC2Bw2New ch nc pt εg εh eTilde₁ (outerProd w₁) v₁ ∧
      ConstraintC2Bw3 ch nc pt εg εh fTilde₁ (outerProd w₁) v₁ ∧
      totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ∧
      totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
  have hP8_0 : FeasibleP8Relaxed ch nc pt εg εh ρ v₀ (outerProd w₀) e₀ f₀ :=
    ⟨(constraintC6_outerProd_iff ch nc pt w₀ v₀ hσp hσI).mpr hC1_0,
      (constraintC7_outerProd_iff ch nc pt w₀ v₀ hσs hσI).mpr hC3_0,
      (constraintC8_outerProd_iff ch nc pt w₀ v₀ hσs hσI).mpr hC4_0,
      outerProd_posSemidef w₀, hb1_0, hb3_0, hb2_0⟩
  have hP8_feas1 : FeasibleP8Relaxed ch nc pt εg εh ρ v₀ (outerProd w₁) e₁ f₁ := hW₁ ▸ hP8_opt.1
  obtain ⟨hC6_1, hC7_1, hC8_1, _, hb1_w1, hb3_w1, hb2_w1⟩ := hP8_feas1
  have hC1_w1 : ConstraintC1 ch nc pt w₁ v₀ :=
    (constraintC6_outerProd_iff ch nc pt w₁ v₀ hσp hσI).mp hC6_1
  have hC3_w1 : ConstraintC3 ch nc pt w₁ v₀ :=
    (constraintC7_outerProd_iff ch nc pt w₁ v₀ hσs hσI).mp hC7_1
  have hC4_w1 : ConstraintC4 ch nc pt w₁ v₀ :=
    (constraintC8_outerProd_iff ch nc pt w₁ v₀ hσs hσI).mp hC8_1
  have hc21_1_w1 : ConstraintC21FirstCorr ch nc pt εg εh ρ e₁ f₁ w₁ (outerProd v₀) :=
    (constraintC2Bw1_outerProd_iff_c21FirstCorr ch nc pt εg εh ρ e₁ f₁ w₁ v₀).mp hb1_w1
  have hc21_2_w1 : ConstraintC21SecondCorr ch nc pt εg εh e₁ w₁ (outerProd v₀) :=
    (constraintC2Bw2New_outerProd_iff_c21SecondCorr ch nc pt εg εh e₁ w₁ v₀).mp hb2_w1
  have hc21_3_w1 : ConstraintC21ThirdCorr ch nc pt εg εh f₁ w₁ (outerProd v₀) :=
    (constraintC2Bw3_outerProd_iff_c21ThirdCorr ch nc pt εg εh f₁ w₁ v₀).mp hb3_w1
  have hP9_desc : objectiveP4 ch nc w₁ V₁ ≤ objectiveP4 ch nc w₁ (outerProd v₀) :=
    objectiveP4_le_of_isOptimalP9Corr hη hσp hσs hσI hγc hC1_w1 hC3_w1 hC4_w1 hC5_0
      hc21_1_w1 hc21_2_w1 hc21_3_w1 hP9_opt
  have hobjP2 : objectiveP2 ch v₀ (outerProd w₁) ≤ objectiveP2 ch v₀ (outerProd w₀) := by
    rw [← hW₁]; exact hP8_opt.2 (outerProd w₀) e₀ f₀ hP8_0
  have hpow1 : totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ≤
      totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP2_add, totalPowerActive_eq_objectiveP2_add]; linarith
  have hpow2 : totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC ≤
      totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add, ← hV₁]; linarith
  obtain ⟨h12, h13, h14, _, _, h18, h21_1, h21_2, h21_3⟩ := hV₁ ▸ hP9_opt.1
  exact ⟨⟨hasStatisticalCsiLaw_isoErr εh εg iVec hi,
      (constraintC12Corr_outerProd_iff ch nc pt w₁ v₁ hσp hσI).mp h12,
      reflectionBeamStat_safe_of_C21Corr ch nc pt εg εh ρ eTilde₁ fTilde₁ iVec w₁ v₁
        hi hρ hσe hσI h21_1 h21_2 h21_3,
      (constraintC13Corr_outerProd_iff ch nc pt w₁ v₁ hσs hσI).mp h13,
      (constraintC14Corr_outerProd_iff ch nc pt w₁ v₁ hσs hσI).mp h14,
      (constraintC18_outerProd_iff hη v₁).mp h18⟩,
    (constraintC2Bw1_outerProd_iff_c21FirstCorr ch nc pt εg εh ρ eTilde₁ fTilde₁ w₁ v₁).mpr h21_1,
    (constraintC2Bw2New_outerProd_iff_c21SecondCorr ch nc pt εg εh eTilde₁ w₁ v₁).mpr h21_2,
    (constraintC2Bw3_outerProd_iff_c21ThirdCorr ch nc pt εg εh fTilde₁ w₁ v₁).mpr h21_3,
    hpow2, hpow1⟩

section AoTrajectory
variable {N M K Q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
  (εg εh ρ : Fin Q → ℝ) (iVec : Fin Q → Ω → (Fin M ⊕ Fin N → ℂ))
  (hη : 0 ≤ pt.η) (hi : ∀ q : Fin Q,
    HasLaw (iVec q) (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
  (hρ : ∀ q : Fin Q, 0 < ρ q ∧ ρ q ≤ 1) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
  (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
  (wSeq : ℕ → Fin N → ℂ) (vSeq : ℕ → Fin M → ℂ) (eSeq fSeq eTildeSeq fTildeSeq : ℕ → Fin Q → ℝ)
  (hinit : ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
    ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧
    ConstraintC5 pt.η (vSeq 0) ∧
    ConstraintC2Bw1 ch nc pt εg εh ρ (eTildeSeq 0) (fTildeSeq 0) (outerProd (wSeq 0)) (vSeq 0) ∧
    ConstraintC2Bw2New ch nc pt εg εh (eTildeSeq 0) (outerProd (wSeq 0)) (vSeq 0) ∧
    ConstraintC2Bw3 ch nc pt εg εh (fTildeSeq 0) (outerProd (wSeq 0)) (vSeq 0))
  (hstep : ∀ r : ℕ, IsOptimalP8Relaxed ch nc pt εg εh ρ (vSeq r) (outerProd (wSeq (r + 1)))
      (eSeq (r + 1)) (fSeq (r + 1)) ∧
    IsOptimalP9Corr ch nc pt εg εh ρ (wSeq (r + 1)) (outerProd (vSeq (r + 1)))
      (eTildeSeq (r + 1)) (fTildeSeq (r + 1)))

include hη hi hρ hσp hσs hσe hσI hγc hinit hstep in
/-- Multi-step `FeasibleP7` invariance and antitone total system power across any sequence of
alternating `(P8Relaxed, P9Corr)` updates. -/
theorem aoIterateStat_antitone_power :
    (∀ r : ℕ, FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
        (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec)
        (wSeq r) (vSeq r) ∧
      ConstraintC2Bw1 ch nc pt εg εh ρ (eTildeSeq r) (fTildeSeq r) (outerProd (wSeq r)) (vSeq r) ∧
      ConstraintC2Bw2New ch nc pt εg εh (eTildeSeq r) (outerProd (wSeq r)) (vSeq r) ∧
      ConstraintC2Bw3 ch nc pt εg εh (fTildeSeq r) (outerProd (wSeq r)) (vSeq r)) ∧
    Antitone (fun r ↦ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r)
      nc.σISq pt.PSW pt.PDC) := by
  have hinv : ∀ r : ℕ, FeasibleP7 P ch nc pt (fun q ↦ ((εh q ^ 2 : ℝ) : ℂ) • 1)
        (fun q ↦ ((εg q ^ 2 : ℝ) : ℂ) • 1) ρ (isoErrH εh iVec) (isoErrG εg iVec)
        (wSeq r) (vSeq r) ∧
      ConstraintC2Bw1 ch nc pt εg εh ρ (eTildeSeq r) (fTildeSeq r) (outerProd (wSeq r)) (vSeq r) ∧
      ConstraintC2Bw2New ch nc pt εg εh (eTildeSeq r) (outerProd (wSeq r)) (vSeq r) ∧
      ConstraintC2Bw3 ch nc pt εg εh (fTildeSeq r) (outerProd (wSeq r)) (vSeq r) := by
    intro r; induction r with
    | zero =>
        obtain ⟨h1, h3, h4, h5, hb1, hb2, hb3⟩ := hinit
        exact ⟨⟨hasStatisticalCsiLaw_isoErr εh εg iVec hi, h1,
          constraintC20_of_C2Bw ch nc pt εg εh ρ (eTildeSeq 0) (fTildeSeq 0) iVec
            (wSeq 0) (vSeq 0) hi hρ hσe hσI hb1 hb2 hb3, h3, h4, h5⟩, hb1, hb2, hb3⟩
    | succ r ih =>
        obtain ⟨⟨_, h1, _, h3, h4, h5⟩, hb1, hb2, hb3⟩ := ih; obtain ⟨hp8, hp9⟩ := hstep r
        obtain ⟨hp7, hb1', hb2', hb3', _, _⟩ := aoStepStat_monotone_descent ch nc pt εg εh ρ iVec
          hη hi hρ hσp hσs hσe hσI hγc h1 h3 h4 h5 hb1 hb2 hb3 hp8 rfl hp9 rfl
        exact ⟨hp7, hb1', hb2', hb3'⟩
  refine ⟨hinv, antitone_nat_of_succ_le fun r ↦ ?_⟩
  obtain ⟨⟨_, h1, _, h3, h4, h5⟩, hb1, hb2, hb3⟩ := hinv r; obtain ⟨hp8, hp9⟩ := hstep r
  obtain ⟨_, _, _, _, hpow2, hpow1⟩ := aoStepStat_monotone_descent ch nc pt εg εh ρ iVec
    hη hi hρ hσp hσs hσe hσI hγc h1 h3 h4 h5 hb1 hb2 hb3 hp8 rfl hp9 rfl
  exact hpow2.trans hpow1

include hη hi hρ hσp hσs hσe hσI hγc hinit hstep in
/-- Total system power along any alternating `(P8Relaxed, P9Corr)` trajectory converges to a finite
limit `pLim` bounded below by `risCircuitPower M pt.PSW pt.PDC`. -/
theorem aoIterateStat_tendsto_power :
    ∃ pLim : ℝ, risCircuitPower M pt.PSW pt.PDC ≤ pLim ∧
      Filter.Tendsto (fun r ↦ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r)
        nc.σISq pt.PSW pt.PDC) Filter.atTop (nhds pLim) := by
  let Pseq : ℕ → ℝ := fun r ↦
    totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC
  have hanti : Antitone Pseq :=
    (aoIterateStat_antitone_power ch nc pt εg εh ρ iVec hη hi hρ hσp hσs hσe hσI hγc
      wSeq vSeq eSeq fSeq eTildeSeq fTildeSeq hinit hstep).2
  have hlow : ∀ r : ℕ, risCircuitPower M pt.PSW pt.PDC ≤ Pseq r := fun r ↦
    totalPowerActive_ge_circuitPower ch.G (reflectionDiag (vSeq r)) (wSeq r) hσI pt.PSW pt.PDC
  have hbdd : BddBelow (Set.range Pseq) :=
    ⟨risCircuitPower M pt.PSW pt.PDC, by rintro _ ⟨r, rfl⟩; exact hlow r⟩
  exact ⟨⨅ r : ℕ, Pseq r, le_ciInf hlow, tendsto_atTop_ciInf hanti hbdd⟩

include hη hi hρ hσp hσs hσe hσI hγc hinit hstep in
/-- For every convergence tolerance `0 < ε`, any alternating `(P8Relaxed, P9Corr)` trajectory
reaches an iteration `r` where the consecutive power decrease lies in `[0, ε)`. -/
theorem aoIterateStat_exists_stopping_step {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ,
      0 ≤ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC -
          totalPowerActive ch.G (reflectionDiag (vSeq (r + 1))) (wSeq (r + 1))
            nc.σISq pt.PSW pt.PDC ∧
        totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC -
          totalPowerActive ch.G (reflectionDiag (vSeq (r + 1))) (wSeq (r + 1))
            nc.σISq pt.PSW pt.PDC < ε := by
  let Pseq : ℕ → ℝ := fun r ↦
    totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC
  have hanti : Antitone Pseq :=
    (aoIterateStat_antitone_power ch nc pt εg εh ρ iVec hη hi hρ hσp hσs hσe hσI hγc
      wSeq vSeq eSeq fSeq eTildeSeq fTildeSeq hinit hstep).2
  have hnn : ∀ r : ℕ, 0 ≤ Pseq r - Pseq (r + 1) := fun r ↦ sub_nonneg.mpr (hanti (Nat.le_succ r))
  by_contra hno
  have hge : ∀ r : ℕ, ε ≤ Pseq r - Pseq (r + 1) := fun r ↦
    le_of_not_gt fun hlt ↦ hno ⟨r, hnn r, hlt⟩
  have hdec : ∀ k : ℕ, Pseq k ≤ Pseq 0 - (k : ℝ) * ε := by
    intro k; induction k with
    | zero => simp
    | succ k ih => have hk := hge k; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((Pseq 0 - risCircuitPower M pt.PSW pt.PDC) / ε)
  have hmul : Pseq 0 - risCircuitPower M pt.PSW pt.PDC < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hlow := totalPowerActive_ge_circuitPower ch.G (reflectionDiag (vSeq k)) (wSeq k)
    hσI pt.PSW pt.PDC
  linarith [hdec k]
end AoTrajectory

private lemma statAoStepSample :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eBti fBti : Fin 1 → ℝ) (w₀ e₀ : Fin 2 → ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧
        (∀ q : Fin 1, 0 < εg q ∧ 0 < εh q ∧ 0 < ρ q ∧ ρ q < 1) ∧
        w₀ ≠ 0 ∧ e₀ ≠ 0 ∧
        ConstraintC1 ch nc pt w₀ e₀ ∧ ConstraintC3 ch nc pt w₀ e₀ ∧
        ConstraintC4 ch nc pt w₀ e₀ ∧ ConstraintC5 pt.η e₀ ∧
        ConstraintC2Bw1 ch nc pt εg εh ρ eBti fBti (outerProd w₀) e₀ ∧
        ConstraintC2Bw2New ch nc pt εg εh eBti (outerProd w₀) e₀ ∧
        ConstraintC2Bw3 ch nc pt εg εh fBti (outerProd w₀) e₀ ∧
        IsOptimalP8Relaxed ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti ∧
        IsOptimalP9Corr ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti ∧
        totalPowerActive ch.G (reflectionDiag e₀) e₀ nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag e₀) w₀ nc.σISq pt.PSW pt.PDC := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let w₀ : Fin 2 → ℂ := ![(3 / 2 : ℂ), 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 100, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 2 }
  let εg : Fin 1 → ℝ := fun _ ↦ 1 / 2; let εh : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ρ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let eBti : Fin 1 → ℝ := fun _ ↦ 2
  let fBti : Fin 1 → ℝ := fun _ ↦ 1
  have he0_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e₀] at this
  have hw0_ne : w₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w₀] at this
  have hnorm0 : l2NormSq (star e₀ ᵥ* reflectionDiag e₀) = 1 := by
    rw [l2NormSq_vecMul_reflectionDiag]; simp [e₀, Fin.sum_univ_two]
  have hC5_0 : ConstraintC5 pt.η e₀ := by
    rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [e₀, pt]
  have hfeas_scale : ∀ (c : ℝ), 1 ≤ c → c ^ 2 ≤ 5 / 2 →
      let wc : Fin 2 → ℂ := ![(c : ℂ), 0]
      ConstraintC1 ch nc pt wc e₀ ∧ ConstraintC3 ch nc pt wc e₀ ∧
        ConstraintC4 ch nc pt wc e₀ ∧
        ConstraintC2Bw1 ch nc pt εg εh ρ eBti fBti (outerProd wc) e₀ ∧
        ConstraintC2Bw2New ch nc pt εg εh eBti (outerProd wc) e₀ ∧
        ConstraintC2Bw3 ch nc pt εg εh fBti (outerProd wc) e₀ := by
    intro c hc1 hc2 wc
    have hc_nn : 0 ≤ c := by linarith
    have hw_dot : ‖star e₀ ⬝ᵥ wc‖ ^ 2 = c ^ 2 := by
      have hs : star e₀ ⬝ᵥ wc = (c : ℂ) := by simp [e₀, wc, dotProduct, Fin.sum_univ_two]
      rw [hs, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    have hw_ref : ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2 = c ^ 2 := by
      have hs : star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc)) = (c : ℂ) := by
        simp [ch, e₀, wc, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hs, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    let a : ℝ := c ^ 2 - 1; let b : ℝ := c ^ 2
    have hW_eq : outerProd wc = Matrix.diagonal ![(b : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [wc, b, outerProd_apply, sq]
    have hJ_eq : jwMat ch.G e₀ (outerProd wc) pt.γe nc.σISq = Matrix.diagonal ![(a : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [jwMat_def, ch, e₀, wc, a, pt, nc, reflectionDiag_def, outerProd_apply,
          Matrix.mul_apply, Fin.sum_univ_two, sq]
    have htr : (bMatW ch nc pt εg εh (outerProd wc) e₀ 0).trace.re =
        -(1 / 4 : ℝ) * (2 * c ^ 2 - 1) := by
      rw [bMatW_def, statBMat_trace_re, hJ_eq, hW_eq]
      simp [Matrix.trace, Fin.sum_univ_two, εg, εh]; dsimp [a, b]; ring
    have hscal : bScalW ch nc pt (outerProd wc) e₀ 0 = 100 := by
      rw [bScalW_def, statBScal_def]; simp [ch, pt, nc]
    have hJ_frob : ∑ i : Fin 2, ∑ j : Fin 2,
        ‖jwMat ch.G e₀ (outerProd wc) pt.γe nc.σISq i j‖ ^ 2 = (c ^ 2 - 1) ^ 2 := by
      rw [hJ_eq]; simp [Fin.sum_univ_two]; dsimp [a]
    have hW_frob : ∑ i : Fin 2, ∑ j : Fin 2, ‖outerProd wc i j‖ ^ 2 = c ^ 4 := by
      rw [hW_eq]; simp [Fin.sum_univ_two]; dsimp [b]; ring
    have hsoc1 : ‖WithLp.toLp 2 (statSocVec (jwMat ch.G e₀ (outerProd wc) pt.γe nc.σISq)
        (outerProd wc) 0 0 (1 / 2) (1 / 2))‖ ≤ 1 := by
      rw [norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
        hJ_frob, hW_frob]
      simp only [Matrix.mulVec_zero, l2NormSq_zero, mul_zero, add_zero]
      exact (Real.sqrt_le_iff).mpr ⟨zero_le_one, by nlinarith⟩
    have hB_frob : ∑ i, ∑ j, ‖bMatW ch nc pt εg εh (outerProd wc) e₀ 0 i j‖ ^ 2 ≤ 1 ^ 2 := by
      have hsub : ∑ i, ∑ j, ‖bMatW ch nc pt εg εh (outerProd wc) e₀ 0 i j‖ ^ 2 ≤
          ‖WithLp.toLp 2 (statSocVec (jwMat ch.G e₀ (outerProd wc) pt.γe nc.σISq)
            (outerProd wc) 0 0 (1 / 2) (1 / 2))‖ ^ 2 := by
        rw [bMatW_def, norm_statSocVec_eq_sqrt, Real.sq_sqrt (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
      exact hsub.trans (pow_le_pow_left₀ (norm_nonneg _) hsoc1 2)
    refine ⟨fun k ↦ ?_, ?_, ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · rw [puSnr_def, avgBpskSnr_eq_parallelogram, hw_dot, hw_ref, hnorm0]
      dsimp only [pt, nc]; nlinarith
    · rw [constraintC3_def, suPrimarySnr_def, avgBpskSnr_eq_parallelogram, hw_dot, hw_ref, hnorm0]
      dsimp only [pt, nc]; nlinarith
    · rw [constraintC4_def, suSecondarySnr_def, hw_ref, hnorm0]; dsimp only [pt, nc]; nlinarith
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [htr, hscal]; dsimp only [ρ, eBti, fBti]
      rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
      nlinarith
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      simpa [ch, εg, εh, eBti] using hsoc1.trans (by norm_num)
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      exact ⟨posSemidef_smul_one_add_of_frob_le
        (bMatW_isHermitian ch nc pt εg εh (outerProd_isHermitian wc) e₀ 0) zero_le_one hB_frob,
        zero_le_one⟩
  have hw0_eq : ![((3 / 2 : ℝ) : ℂ), 0] = w₀ := by ext i; fin_cases i <;> norm_num [w₀]
  have he0_eq : ![((1 : ℝ) : ℂ), 0] = e₀ := by ext i; fin_cases i <;> norm_num [e₀]
  obtain ⟨hC1_0, hC3_0, hC4_0, hb1_0, hb2_0, hb3_0⟩ :=
    hw0_eq ▸ hfeas_scale (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨hC1_1, hC3_1, hC4_1, hb1_1, hb2_1, hb3_1⟩ :=
    he0_eq ▸ hfeas_scale 1 le_rfl (by norm_num)
  have hP8_feas : FeasibleP8Relaxed ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti :=
    ⟨(constraintC6_outerProd_iff ch nc pt e₀ e₀ (fun _ ↦ zero_lt_one) zero_le_one).mpr hC1_1,
      (constraintC7_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC3_1,
      (constraintC8_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC4_1,
      outerProd_posSemidef e₀, hb1_1, hb3_1, hb2_1⟩
  have hups : upsilonMat ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upsilonMat_def, ch, e₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hgmat : gMat ch.gSU ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gMat_def, ch, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htr_e0 : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.hermTraceInner (outerProd e₀) W = (W 0 0).re := fun W ↦ by
    simp [Matrix.hermTraceInner_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, e₀]
  have hP8_opt : IsOptimalP8Relaxed ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti := by
    refine ⟨hP8_feas, fun W e f hfeas ↦ ?_⟩
    obtain ⟨_, _, hC8, hC11, _, _, _⟩ := hfeas
    rw [constraintC8_def, hgmat, htr_e0 W, kappaTerm_def, hnorm0] at hC8
    have h8 : (2 : ℝ) ≤ 2 * (W 0 0).re := by dsimp only [pt, nc] at hC8; push_cast at hC8; linarith
    have hdiag1 : 0 ≤ (W 1 1).re := (RCLike.nonneg_iff.mp (hC11.diag_nonneg (i := 1))).1
    have hobjW : objectiveP2 ch e₀ W = 2 * (W 0 0).re + (W 1 1).re := by
      rw [objectiveP2_def, hups, htr_e0 W, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
        Matrix.diag_apply, Complex.add_re]; ring
    have hobje0 : objectiveP2 ch e₀ (outerProd e₀) = 2 := by
      rw [objectiveP2_def, hups, htr_e0 (outerProd e₀), re_trace_outerProd, l2NormSq_eq_sum,
        Fin.sum_univ_two]; simp [e₀]; norm_num
    rw [hobje0, hobjW]; linarith
  have hP9_feas : FeasibleP9Corr ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti :=
    ⟨(constraintC12Corr_outerProd_iff ch nc pt e₀ e₀ (fun _ ↦ zero_lt_one) zero_le_one).mpr hC1_1,
      (constraintC13Corr_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC3_1,
      (constraintC14Corr_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC4_1,
      outerProd_rank_eq_one he0_ne, outerProd_posSemidef e₀,
      (constraintC18_outerProd_iff (by norm_num : (0 : ℝ) ≤ pt.η) e₀).mpr hC5_0,
      (constraintC2Bw1_outerProd_iff_c21FirstCorr ch nc pt εg εh ρ eBti fBti e₀ e₀).mp hb1_1,
      (constraintC2Bw2New_outerProd_iff_c21SecondCorr ch nc pt εg εh eBti e₀ e₀).mp hb2_1,
      (constraintC2Bw3_outerProd_iff_c21ThirdCorr ch nc pt εg εh fBti e₀ e₀).mp hb3_1⟩
  have hgtilde : gTildeMat ch.gSU ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gTildeMat_def, ch, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hupsbar : upsilonBarMat ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upsilonBarMat_def, ch, e₀]
  have hP9_opt : IsOptimalP9Corr ch nc pt εg εh ρ e₀ (outerProd e₀) eBti fBti := by
    refine ⟨hP9_feas, fun V e f hfeas ↦ ?_⟩
    obtain ⟨_, _, hC14, _, hC17, _, _, _, _⟩ := hfeas
    rw [constraintC14Corr_def, hgtilde, htr_e0 V] at hC14
    have hdiag_00 : 0 ≤ (V 0 0).re := (RCLike.nonneg_iff.mp (hC17.diag_nonneg (i := 0))).1
    have hdiag_11 : 0 ≤ (V 1 1).re := (RCLike.nonneg_iff.mp (hC17.diag_nonneg (i := 1))).1
    have hkap_V : kappaTildeCorr ch.gSU V nc.σISq = (V 0 0).re := by
      rw [kappaTildeCorr_def]
      simp [ch, e₀, nc, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_apply]
    have hV00 : 1 ≤ (V 0 0).re := by
      rw [hkap_V] at hC14; change (1 : ℝ) * 1 ≤ (2 : ℝ) * (V 0 0).re - (V 0 0).re * 1 at hC14
      linarith
    have hobjV : objectiveP4 ch nc e₀ V = 2 * (V 0 0).re + (V 1 1).re := by
      rw [objectiveP4_def, hupsbar, htr_e0 V, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
        Matrix.diag_apply, Complex.add_re]; dsimp only [nc]; ring
    have hobje0 : objectiveP4 ch nc e₀ (outerProd e₀) = 2 := by
      rw [objectiveP4_def, hupsbar, htr_e0 (outerProd e₀), re_trace_outerProd, l2NormSq_eq_sum,
        Fin.sum_univ_two]; simp [e₀, nc]; norm_num
    rw [hobje0, hobjV]; linarith
  have hpow_lt : totalPowerActive ch.G (reflectionDiag e₀) e₀ nc.σISq pt.PSW pt.PDC <
      totalPowerActive ch.G (reflectionDiag e₀) w₀ nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_def, totalPowerActive_def, ptPower_def, ptPower_def,
      risOutputPower_reflectionDiag, risOutputPower_reflectionDiag]
    have hl2_e0 : l2NormSq e₀ = 1 := by rw [l2NormSq_eq_sum, Fin.sum_univ_two]; simp [e₀]
    have hl2_w0 : l2NormSq w₀ = 9 / 4 := by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two]; simp [w₀]; norm_num
    have hl2_re0 : l2NormSq (reflectionDiag e₀ *ᵥ (ch.G *ᵥ e₀)) = 1 := by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two]; simp [ch, e₀, Matrix.mulVec, dotProduct]
    have hl2_rw0 : l2NormSq (reflectionDiag e₀ *ᵥ (ch.G *ᵥ w₀)) = 9 / 4 := by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two]; simp [ch, e₀, w₀, Matrix.mulVec, dotProduct]
      norm_num
    rw [hl2_e0, hl2_w0, hl2_re0, hl2_rw0]; linarith
  exact ⟨ch, nc, pt, εg, εh, ρ, eBti, fBti, w₀, e₀, fun _ ↦ zero_lt_one, zero_lt_one,
    fun _ ↦ by norm_num [nc], zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num [pt],
    zero_lt_one, zero_lt_one, by decide,
    fun _ ↦ ⟨by norm_num [εg], by norm_num [εh], by norm_num [ρ], by norm_num [ρ]⟩,
    hw0_ne, he0_ne, hC1_0, hC3_0, hC4_0, hC5_0, hb1_0, hb2_0, hb3_0, hP8_opt, hP9_opt, hpow_lt⟩

/-- Non-vacuity witness (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`, `0 < nc.σISq`) satisfying all
hypotheses of `aoStepStat_monotone_descent` (with `IsOptimalP9Corr`) and strict total-power
decrease. -/
theorem exists_aoStepStat_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ e₀ f₀ e₁ f₁ eTilde₁ fTilde₁ : Fin 1 → ℝ) (w₀ w₁ v₀ v₁ : Fin 2 → ℂ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        (∀ q : Fin 1, 0 < εg q ∧ 0 < εh q ∧ 0 < ρ q ∧ ρ q < 1) ∧
        w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧
        ConstraintC1 ch nc pt w₀ v₀ ∧ ConstraintC3 ch nc pt w₀ v₀ ∧
        ConstraintC4 ch nc pt w₀ v₀ ∧ ConstraintC5 pt.η v₀ ∧
        ConstraintC2Bw1 ch nc pt εg εh ρ e₀ f₀ (outerProd w₀) v₀ ∧
        ConstraintC2Bw2New ch nc pt εg εh e₀ (outerProd w₀) v₀ ∧
        ConstraintC2Bw3 ch nc pt εg εh f₀ (outerProd w₀) v₀ ∧
        IsOptimalP8Relaxed ch nc pt εg εh ρ v₀ (outerProd w₁) e₁ f₁ ∧
        IsOptimalP9Corr ch nc pt εg εh ρ w₁ (outerProd v₁) eTilde₁ fTilde₁ ∧
        totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
  obtain ⟨ch, nc, pt, εg, εh, ρ, eBti, fBti, w₀, e₀, hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, _,
    _, _, hpar, hw0, he0, hC1, hC3, hC4, hC5, hb1, hb2, hb3, hP8, hP9, hlt⟩ := statAoStepSample
  exact ⟨ch, nc, pt, εg, εh, ρ, eBti, fBti, eBti, fBti, eBti, fBti, w₀, e₀, e₀, e₀,
    hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, hpar, hw0, he0, he0, he0,
    hC1, hC3, hC4, hC5, hb1, hb2, hb3, hP8, hP9, hlt⟩

/-- Infinite-trajectory non-vacuity witness (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`,
`0 < nc.σISq`) jointly inhabiting all `hinit` and `∀ r : ℕ, hstep r` hypotheses of
`aoIterateStat_antitone_power`, `aoIterateStat_tendsto_power`, and
`aoIterateStat_exists_stopping_step`, with strict descent at `r = 0`. -/
theorem exists_aoIterateStat_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ : Fin 1 → ℝ) (wSeq vSeq : ℕ → Fin 2 → ℂ)
      (eSeq fSeq eTildeSeq fTildeSeq : ℕ → Fin 1 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.L ∧
        (∀ q : Fin 1, 0 < εg q ∧ 0 < εh q ∧ 0 < ρ q ∧ ρ q < 1) ∧
        (∀ r : ℕ, wSeq r ≠ 0 ∧ vSeq r ≠ 0) ∧
        (ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
          ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧
          ConstraintC5 pt.η (vSeq 0) ∧
          ConstraintC2Bw1 ch nc pt εg εh ρ (eTildeSeq 0) (fTildeSeq 0)
            (outerProd (wSeq 0)) (vSeq 0) ∧
          ConstraintC2Bw2New ch nc pt εg εh (eTildeSeq 0) (outerProd (wSeq 0)) (vSeq 0) ∧
          ConstraintC2Bw3 ch nc pt εg εh (fTildeSeq 0) (outerProd (wSeq 0)) (vSeq 0)) ∧
        (∀ r : ℕ, IsOptimalP8Relaxed ch nc pt εg εh ρ (vSeq r) (outerProd (wSeq (r + 1)))
            (eSeq (r + 1)) (fSeq (r + 1)) ∧
          IsOptimalP9Corr ch nc pt εg εh ρ (wSeq (r + 1)) (outerProd (vSeq (r + 1)))
            (eTildeSeq (r + 1)) (fTildeSeq (r + 1))) ∧
        totalPowerActive ch.G (reflectionDiag (vSeq 1)) (wSeq 1) nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag (vSeq 0)) (wSeq 0) nc.σISq pt.PSW pt.PDC := by
  obtain ⟨ch, nc, pt, εg, εh, ρ, eBti, fBti, w₀, e₀, hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, _, _,
    hL, hpar, hw0, he0, hC1, hC3, hC4, hC5, hb1, hb2, hb3, hP8, hP9, hlt⟩ := statAoStepSample
  let wSeq : ℕ → Fin 2 → ℂ := fun r ↦ if r = 0 then w₀ else e₀
  let vSeq : ℕ → Fin 2 → ℂ := fun _ ↦ e₀
  refine ⟨ch, nc, pt, εg, εh, ρ, wSeq, vSeq, fun _ ↦ eBti, fun _ ↦ fBti, fun _ ↦ eBti,
    fun _ ↦ fBti, hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, hL, hpar, ?_,
    ⟨hC1, hC3, hC4, hC5, hb1, hb2, hb3⟩, ?_, hlt⟩
  · intro r; rcases r with _ | r <;> simp [wSeq, vSeq, hw0, he0]
  · intro r; simp only [wSeq, vSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ⟨hP8, hP9⟩

private def p10SampleCh : ChannelWeights 1 1 1 1 :=
  { G := 1, hPU := fun _ ↦ 0, hSU := 0, hEveHat := fun _ ↦ 0,
    gPU := fun _ ↦ 1, gSU := 1, gEveHat := fun _ ↦ 0 }
private def p10SampleNc : NoiseVariances 1 1 :=
  { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 100, σISq := 1 }
private def p10SamplePt : PowerThresholds :=
  { γs := 1 / 2, γc := 1 / 2, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
private def p10SampleHalf : Fin 1 → ℝ := fun _ ↦ 1 / 2
private def p10SampleQuarter : Fin 1 → ℝ := fun _ ↦ 1 / 4
private def p10SampleV1 : Fin 1 → ℂ := fun _ ↦ 2
private def p10SampleAlpha1 : Fin 3 → ℝ := ![3 / 2, 3 / 2, 75 / 2]
private def p10SampleZeta1 : Fin 1 → ℝ :=
  fun _ ↦ 399 / 4 - √(2 * Real.log 2) * (1 / 4) - Real.log 2 * (1 / 4)

private lemma oneByOne_jvCorr_eq_zero (V : Matrix (Fin 1) (Fin 1) ℂ) :
    jvCorr p10SampleCh.G (1 : Fin 1 → ℂ) V p10SamplePt.γe p10SampleNc.σISq = 0 := by
  ext i j; fin_cases i; fin_cases j
  simp [jvCorr_def, p10SampleCh, p10SamplePt, p10SampleNc]

private lemma oneByOne_p10_eval (V : Matrix (Fin 1) (Fin 1) ℂ) :
    Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) V = (V 0 0).re ∧
      (V.trace).re = (V 0 0).re ∧
      objectiveP4 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) V = 2 * (V 0 0).re ∧
      Matrix.hermTraceInner (hMat (p10SampleCh.hPU 0)) (outerProd (1 : Fin 1 → ℂ)) +
        Matrix.hermTraceInner (gTildeMat (p10SampleCh.gPU 0) p10SampleCh.G (1 : Fin 1 → ℂ)) V -
        kappaTildeCorr (p10SampleCh.gPU 0) V p10SampleNc.σISq * p10SamplePt.γs =
          (1 / 2 : ℝ) * (V 0 0).re ∧
      Matrix.hermTraceInner (hMat p10SampleCh.hSU) (outerProd (1 : Fin 1 → ℂ)) +
        Matrix.hermTraceInner (gTildeMat p10SampleCh.gSU p10SampleCh.G (1 : Fin 1 → ℂ)) V -
        kappaTildeCorr p10SampleCh.gSU V p10SampleNc.σISq * p10SamplePt.γs =
          (1 / 2 : ℝ) * (V 0 0).re ∧
      (p10SamplePt.L : ℝ) *
        Matrix.hermTraceInner (gTildeMat p10SampleCh.gSU p10SampleCh.G (1 : Fin 1 → ℂ)) V -
        kappaTildeCorr p10SampleCh.gSU V p10SampleNc.σISq * p10SamplePt.γc =
          (19 / 2 : ℝ) * (V 0 0).re := by
  have h1 : Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) V = (V 0 0).re := by
    rw [Matrix.hermTraceInner_def, Matrix.one_mul, Matrix.trace, Fin.sum_univ_one]; rfl
  have htr : (V.trace).re = (V 0 0).re := by rw [Matrix.trace, Fin.sum_univ_one]; rfl
  have hgt : ∀ g : Fin 1 → ℂ, g = 1 →
      gTildeMat g p10SampleCh.G (1 : Fin 1 → ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro g hg; subst hg; ext i j; fin_cases i; fin_cases j
    simp [gTildeMat_def, p10SampleCh, outerProd_apply]
  have hups : upsilonBarMat p10SampleCh.G (1 : Fin 1 → ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [upsilonBarMat_def, p10SampleCh]
  have hkap : ∀ g : Fin 1 → ℂ, g = 1 →
      kappaTildeCorr g V p10SampleNc.σISq = (V 0 0).re := by
    intro g hg; subst hg; rw [kappaTildeCorr_def]
    simp [p10SampleNc, dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
  have hh0 : hMat (0 : Fin 1 → ℂ) = 0 := by ext i j; simp [hMat_def, outerProd_apply]
  refine ⟨h1, htr, ?_, ?_, ?_, ?_⟩
  · rw [objectiveP4_def, hups, h1, htr]; dsimp only [p10SampleNc]; ring
  · simp only [p10SampleCh] at *; rw [hh0, Matrix.hermTraceInner_zero_left, zero_add,
      hgt 1 rfl, h1, hkap 1 rfl]; dsimp only [p10SamplePt]; ring
  · simp only [p10SampleCh] at *; rw [hh0, Matrix.hermTraceInner_zero_left, zero_add,
      hgt 1 rfl, h1, hkap 1 rfl]; dsimp only [p10SamplePt]; ring
  · simp only [p10SampleCh] at *; rw [hgt 1 rfl, h1, hkap 1 rfl]
    dsimp only [p10SamplePt]; norm_num; ring

private lemma oneByOne_p10_bti_core (f : ℝ) (V : Matrix (Fin 1) (Fin 1) ℂ) :
    (bMatVCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
        (1 : Fin 1 → ℂ) V 0).trace.re = -(1 / 4) ∧
      bScalVCorr p10SampleCh p10SampleNc p10SamplePt (1 : Fin 1 → ℂ) V 0 = 100 ∧
      ‖WithLp.toLp 2 (statSocVec
        (jvCorr p10SampleCh.G (1 : Fin 1 → ℂ) V p10SamplePt.γe p10SampleNc.σISq)
        (outerProd (1 : Fin 1 → ℂ)) (p10SampleCh.gEveHat 0) (p10SampleCh.hEveHat 0)
        (p10SampleHalf 0) (p10SampleHalf 0))‖ = 1 / 4 ∧
      (p10SampleQuarter 0 • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) +
        bMatVCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          (1 : Fin 1 → ℂ) V 0).PosSemidef ∧
      ((f • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) +
        bMatVCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          (1 : Fin 1 → ℂ) V 0) (Sum.inr 0) (Sum.inr 0)).re = f - 1 / 4 := by
  have hjv := oneByOne_jvCorr_eq_zero V
  have hW_eq : outerProd (1 : Fin 1 → ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [outerProd_apply]
  have hW_frob : ∑ i : Fin 1, ∑ j : Fin 1, ‖outerProd (1 : Fin 1 → ℂ) i j‖ ^ 2 = 1 := by
    rw [hW_eq]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bMatVCorr_def, statBMat_trace_re, hjv, hW_eq, Matrix.trace_zero, Complex.zero_re]
    simp [Matrix.trace, p10SampleHalf]; norm_num
  · rw [bScalVCorr_def, statBScal_def, hjv, hW_eq]; simp [p10SampleCh, p10SamplePt, p10SampleNc]
  · rw [norm_statSocVec_eq_sqrt, frobenius_normSq_statBMat_add_two_normSq_statBVecCorr,
      hjv, hW_frob]
    simp only [p10SampleCh, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero, Matrix.mulVec_zero,
      l2NormSq_zero, zero_add, p10SampleHalf]
    rw [show (1 / 2 : ℝ) ^ 4 * 1 = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have hd : p10SampleQuarter 0 • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) +
          bMatVCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
            (1 : Fin 1 → ℂ) V 0 =
          Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 / 4 : ℂ)) (fun _ : Fin 1 ↦ (0 : ℂ))) := by
      ext (i | i) (j | j)
      · fin_cases i; fin_cases j
        simp [bMatVCorr_def, statBMat_apply_inl_inl, hjv, p10SampleQuarter]
      · simp [bMatVCorr_def]
      · simp [bMatVCorr_def]
      · fin_cases i; fin_cases j
        simp [bMatVCorr_def, statBMat_apply_inr_inr, hW_eq, p10SampleHalf, p10SampleQuarter]
        norm_num
    rw [hd, Matrix.posSemidef_diagonal_iff]; rintro (i | i)
    · simp only [Sum.elim_inl]
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, Complex.zero_le_real]; norm_num
    · simp
  · simp [bMatVCorr_def, statBMat_apply_inr_inr, hW_eq, p10SampleHalf]; norm_num; ring

private lemma oneByOne_p10_bti_bounds (V : Matrix (Fin 1) (Fin 1) ℂ) :
    ConstraintC21FirstCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
        p10SampleHalf p10SampleQuarter p10SampleQuarter (1 : Fin 1 → ℂ) V ∧
      ConstraintC21SecondCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
        p10SampleQuarter (1 : Fin 1 → ℂ) V ∧
      ConstraintC21ThirdCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
        p10SampleQuarter (1 : Fin 1 → ℂ) V := by
  obtain ⟨htr, hscal, hnorm, hpsd, _⟩ := oneByOne_p10_bti_core 1 V
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq2 : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  refine ⟨fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · obtain rfl : q = 0 := Subsingleton.elim q 0
    rw [htr, hscal]; dsimp only [p10SampleHalf, p10SampleQuarter]
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    nlinarith
  · obtain rfl : q = 0 := Subsingleton.elim q 0
    rw [hnorm]; dsimp only [p10SampleQuarter]; norm_num
  · obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨hpsd, by norm_num [p10SampleQuarter]⟩

private lemma oneByOne_p10_upper_core (V : Matrix (Fin 1) (Fin 1) ℂ) (e f : Fin 1 → ℝ)
    (α : Fin 3 → ℝ) (ς : Fin 1 → ℝ)
    (hc12 : (p10SamplePt.γs + α (Fin.castAdd 2 0)) * p10SampleNc.σpSq 0 ≤
      (1 / 2 : ℝ) * (V 0 0).re)
    (hc13 : (p10SamplePt.γs + α ⟨1, by omega⟩) * p10SampleNc.σsSq ≤ (1 / 2 : ℝ) * (V 0 0).re)
    (hc14 : (p10SamplePt.γc + α ⟨1 + 1, by omega⟩) * p10SampleNc.σsSq ≤
      (19 / 2 : ℝ) * (V 0 0).re)
    (h18 : ConstraintC18 p10SamplePt.η V)
    (he : 1 / 4 ≤ e 0) (hf : 1 / 4 ≤ f 0)
    (hupd : ς 0 ≤ -(1 / 4 : ℝ) - √(2 * Real.log (1 / p10SampleHalf 0)) * e 0 +
      Real.log (p10SampleHalf 0) * f 0 + 100) :
    objectiveP10 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) V α ς ≤
      objectiveP10 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) (outerProd p10SampleV1)
        p10SampleAlpha1 p10SampleZeta1 := by
  have hV_le : (V 0 0).re ≤ 4 := by have h0 := h18 0; dsimp only [p10SamplePt] at h0; linarith
  have hα0 : α (Fin.castAdd 2 0) ≤ (1 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
    have hnc0 : p10SampleNc.σpSq 0 = 1 := rfl; have hγs : p10SamplePt.γs = 1 / 2 := rfl
    rw [hnc0, hγs] at hc12; linarith
  have hα1 : α ⟨1, by omega⟩ ≤ (1 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
    have hncs : p10SampleNc.σsSq = 1 := rfl; have hγs : p10SamplePt.γs = 1 / 2 := rfl
    rw [hncs, hγs] at hc13; linarith
  have hα2 : α ⟨1 + 1, by omega⟩ ≤ (19 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
    have hncs : p10SampleNc.σsSq = 1 := rfl; have hγc : p10SamplePt.γc = 1 / 2 := rfl
    rw [hncs, hγc] at hc14; linarith
  have hς_le : ς 0 ≤ p10SampleZeta1 0 := by
    dsimp only [p10SampleHalf] at hupd
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      at hupd
    have hs1 : √(2 * Real.log 2) * (1 / 4) ≤ √(2 * Real.log 2) * e 0 :=
      mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)
    have hs2 : Real.log 2 * (1 / 4) ≤ Real.log 2 * f 0 :=
      mul_le_mul_of_nonneg_left hf (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    dsimp only [p10SampleZeta1]; linarith
  have hsum_α : ∑ i : Fin 3, α i = α (Fin.castAdd 2 0) + α ⟨1, by omega⟩ + α ⟨1 + 1, by omega⟩ :=
    Fin.sum_univ_three α
  have hsum_α1 : ∑ i : Fin 3, p10SampleAlpha1 i = 81 / 2 := by
    rw [Fin.sum_univ_three]
    have ha0 : p10SampleAlpha1 0 = 3 / 2 := rfl; have ha1 : p10SampleAlpha1 1 = 3 / 2 := rfl
    have ha2 : p10SampleAlpha1 2 = 75 / 2 := rfl; rw [ha0, ha1, ha2]; norm_num
  have hsum_ς : ∑ q : Fin 1, ς q = ς 0 := Fin.sum_univ_one ς
  have hsum_ς1 : ∑ q : Fin 1, p10SampleZeta1 q = p10SampleZeta1 0 := Fin.sum_univ_one _
  have h1 := (oneByOne_p10_eval V).1; have htr := (oneByOne_p10_eval V).2.1
  have hups : upsilonBarMat p10SampleCh.G (1 : Fin 1 → ℂ) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [upsilonBarMat_def, p10SampleCh]
  have hv1_00 : (outerProd p10SampleV1 0 0).re = 4 := by
    simp [p10SampleV1, outerProd_apply]; norm_num
  rw [objectiveP10_def, objectiveP10_def, hups, h1, htr,
    (oneByOne_p10_eval (outerProd p10SampleV1)).1,
    (oneByOne_p10_eval (outerProd p10SampleV1)).2.1, hv1_00, hsum_α, hsum_α1, hsum_ς, hsum_ς1]
  have hncI : p10SampleNc.σISq = 1 := rfl; rw [hncI]
  linarith

/-- Non-descent counterexample for corrected **P10** (`N = 1, M = 1, K = 1, Q = 1`, all parameters
strictly positive, `1 < pt.η`, `FeasibleP9Corr` at `v₀`): maximizing `objectiveP10` over
`FeasibleP10Corr` strictly increases `objectiveP4` and `totalPowerActive` relative to `v₀`. -/
theorem exists_isOptimalP10Corr_strictly_increases_power :
    ∃ (ch : ChannelWeights 1 1 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eT₀ fT₀ eT₁ fT₁ ς₁ : Fin 1 → ℝ) (w v₀ v₁ ϑ : Fin 1 → ℂ) (α₁ : Fin 3 → ℝ),
      0 < εg 0 ∧ 0 < εh 0 ∧ 0 < ρ 0 ∧ ρ 0 < 1 ∧ 0 < nc.σpSq 0 ∧ 0 < nc.σsSq ∧
        0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧ w ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ l2NormSq ϑ = 1 ∧
        FeasibleP9Corr ch nc pt εg εh ρ w (outerProd v₀) eT₀ fT₀ ∧
        IsOptimalP10Corr ch nc pt εg εh ρ w ϑ 1 (outerProd v₁) eT₁ fT₁ α₁ ς₁ ∧
        objectiveP4 ch nc w (outerProd v₀) < objectiveP4 ch nc w (outerProd v₁) ∧
        totalPowerActive ch.G (reflectionDiag v₀) w nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₁) w nc.σISq pt.PSW pt.PDC := by
  have hw_ne : (1 : Fin 1 → ℂ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv1_ne : p10SampleV1 ≠ 0 := fun h ↦ by simpa [p10SampleV1] using congrFun h 0
  have hv0_00 : (outerProd (1 : Fin 1 → ℂ) 0 0).re = 1 := by simp [outerProd_apply]
  have hv1_00 : (outerProd p10SampleV1 0 0).re = 4 := by
    simp [p10SampleV1, outerProd_apply]; norm_num
  have h18_v0 : ConstraintC18 p10SamplePt.η (outerProd (1 : Fin 1 → ℂ)) := fun m ↦ by
    obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv0_00]; dsimp only [p10SamplePt]; norm_num
  have h18_v1 : ConstraintC18 p10SamplePt.η (outerProd p10SampleV1) := fun m ↦ by
    obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv1_00]; dsimp only [p10SamplePt]; norm_num
  obtain ⟨hb0_1, hb0_2, hb0_3⟩ := oneByOne_p10_bti_bounds (outerProd (1 : Fin 1 → ℂ))
  obtain ⟨_, hb1_2, hb1_3⟩ := oneByOne_p10_bti_bounds (outerProd p10SampleV1)
  have hP9_v0 : FeasibleP9Corr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (outerProd (1 : Fin 1 → ℂ))
      p10SampleQuarter p10SampleQuarter := by
    refine ⟨fun k ↦ ?_, ?_, ?_, outerProd_rank_eq_one hw_ne, outerProd_posSemidef 1,
      h18_v0, hb0_1, hb0_2, hb0_3⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [(oneByOne_p10_eval _).2.2.2.1, hv0_00]; dsimp only [p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC13Corr_def, (oneByOne_p10_eval _).2.2.2.2.1, hv0_00]
      dsimp only [p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC14Corr_def, (oneByOne_p10_eval _).2.2.2.2.2, hv0_00]
      dsimp only [p10SampleNc, p10SamplePt]; norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq2 : √(2 * Real.log 2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hς1_nn : ∀ q : Fin 1, 0 ≤ p10SampleZeta1 q := fun _ ↦ by
    dsimp [p10SampleZeta1]; linarith
  have hupd_v1 : ConstraintC21UpdatedCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf
      p10SampleHalf p10SampleHalf p10SampleQuarter p10SampleQuarter p10SampleZeta1
      (1 : Fin 1 → ℂ) (outerProd p10SampleV1) := by
    intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    obtain ⟨htr, hscal, _, _, _⟩ := oneByOne_p10_bti_core 1 (outerProd p10SampleV1)
    rw [htr, hscal]; dsimp [p10SampleZeta1, p10SampleHalf, p10SampleQuarter]
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    linarith
  have hc19_v1 : ConstraintC19 (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1) := by
    rw [constraintC19_def, one_mul, re_trace_outerProd, re_dotProduct_outerProd_mulVec]
    simp [p10SampleV1, l2NormSq_eq_sum, dotProduct]
  have hP10_v1 : FeasibleP10Corr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1)
      p10SampleQuarter p10SampleQuarter p10SampleAlpha1 p10SampleZeta1 := by
    refine ⟨fun k ↦ ?_, ?_, ?_, outerProd_posSemidef p10SampleV1, h18_v1, hc19_v1, hb1_2, hb1_3,
      hς1_nn, hupd_v1⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      refine ⟨by norm_num [p10SampleAlpha1], ?_⟩
      rw [(oneByOne_p10_eval _).2.2.2.1, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
    · refine ⟨by norm_num [p10SampleAlpha1], ?_⟩
      rw [(oneByOne_p10_eval _).2.2.2.2.1, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
    · refine ⟨by norm_num [p10SampleAlpha1], ?_⟩
      rw [(oneByOne_p10_eval _).2.2.2.2.2, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
  have hoptP10 : IsOptimalP10Corr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1)
      p10SampleQuarter p10SampleQuarter p10SampleAlpha1 p10SampleZeta1 := by
    refine ⟨hP10_v1, fun V e f α ς hf ↦ ?_⟩
    obtain ⟨h12, h13, h14, _, h18, _, h21_2, h21_3, _, hupd⟩ := hf
    obtain ⟨htrV, hscalV, _, _, hvalV⟩ := oneByOne_p10_bti_core (f 0) V
    have hc12 := (h12 0).2; rw [(oneByOne_p10_eval V).2.2.2.1] at hc12
    have hc13 := h13.2; rw [(oneByOne_p10_eval V).2.2.2.2.1] at hc13
    have hc14 := h14.2; rw [(oneByOne_p10_eval V).2.2.2.2.2] at hc14
    have he : 1 / 4 ≤ e 0 := by have h0 := h21_2 0; linarith
    have hf0 : 1 / 4 ≤ f 0 := by
      have hdiag := (RCLike.nonneg_iff.mp ((h21_3 0).1.diag_nonneg (i := Sum.inr 0))).1
      rw [RCLike.re_to_complex, hvalV] at hdiag; linarith
    have hu := hupd 0; rw [htrV, hscalV] at hu
    exact oneByOne_p10_upper_core V e f α ς hc12 hc13 hc14 h18 he hf0 hu
  have hobj_inc : objectiveP4 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) (outerProd 1) <
      objectiveP4 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) (outerProd p10SampleV1) := by
    rw [(oneByOne_p10_eval _).2.2.1, (oneByOne_p10_eval _).2.2.1, hv0_00, hv1_00]; norm_num
  have hpow_inc : totalPowerActive p10SampleCh.G (reflectionDiag (1 : Fin 1 → ℂ)) 1
        p10SampleNc.σISq p10SamplePt.PSW p10SamplePt.PDC <
      totalPowerActive p10SampleCh.G (reflectionDiag p10SampleV1) 1
        p10SampleNc.σISq p10SamplePt.PSW p10SamplePt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add]; linarith
  have hnorm1 : l2NormSq (1 : Fin 1 → ℂ) = 1 := by
    rw [l2NormSq_eq_sum, Fin.sum_univ_one]; simp
  exact ⟨p10SampleCh, p10SampleNc, p10SamplePt, p10SampleHalf, p10SampleHalf, p10SampleHalf,
    p10SampleQuarter, p10SampleQuarter, p10SampleQuarter, p10SampleQuarter, p10SampleZeta1, 1, 1,
    p10SampleV1, 1, p10SampleAlpha1, by norm_num [p10SampleHalf], by norm_num [p10SampleHalf],
    by norm_num [p10SampleHalf], by norm_num [p10SampleHalf], zero_lt_one, zero_lt_one,
    by norm_num [p10SampleNc], zero_lt_one, by norm_num [p10SamplePt], by norm_num [p10SamplePt],
    zero_lt_one, by norm_num [p10SamplePt], zero_lt_one, zero_lt_one, by decide, hw_ne, hw_ne,
    hv1_ne, hnorm1, hP9_v0, hoptP10, hobj_inc, hpow_inc⟩

/-- Non-descent counterexample for literal **P9**/**P10** (`N = 1, M = 1, K = 1, Q = 1`, all
parameters strictly positive, `1 < pt.η`): an `IsOptimalP9Paper` point `v₀` stays strictly below an
`IsOptimalP10Paper` solution `v₁` in `objectiveP4` and active power. -/
theorem exists_isOptimalP9P10Paper_strictly_increases_power :
    ∃ (ch : ChannelWeights 1 1 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (εg εh ρ eT₀ fT₀ eT₁ fT₁ ς₁ : Fin 1 → ℝ) (w v₀ v₁ ϑ : Fin 1 → ℂ) (α₁ : Fin 3 → ℝ),
      0 < εg 0 ∧ 0 < εh 0 ∧ 0 < ρ 0 ∧ ρ 0 < 1 ∧ 0 < nc.σpSq 0 ∧ 0 < nc.σsSq ∧
        0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < pt.PSW ∧ 0 < pt.PDC ∧ 0 < pt.L ∧ w ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ l2NormSq ϑ = 1 ∧
        IsOptimalP9Paper ch nc pt εg εh ρ w (outerProd v₀) eT₀ fT₀ ∧
        IsOptimalP10Paper ch nc pt εg εh ρ w ϑ 1 (outerProd v₁) eT₁ fT₁ α₁ ς₁ ∧
        objectiveP4 ch nc w (outerProd v₀) < objectiveP4 ch nc w (outerProd v₁) ∧
        totalPowerActive ch.G (reflectionDiag v₀) w nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₁) w nc.σISq pt.PSW pt.PDC := by
  have hw_ne : (1 : Fin 1 → ℂ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv1_ne : p10SampleV1 ≠ 0 := fun h ↦ by simpa [p10SampleV1] using congrFun h 0
  have hdiag1 (V : Matrix (Fin 1) (Fin 1) ℂ) : Matrix.diagonal (Matrix.diag V) = V := by
    ext i j; fin_cases i; fin_cases j; simp
  have hkap_eq (g : Fin 1 → ℂ) (V : Matrix (Fin 1) (Fin 1) ℂ) :
      kappaTildePaper g V p10SampleNc.σISq = kappaTildeCorr g V p10SampleNc.σISq := by
    rw [kappaTildePaper_def, kappaTildeCorr_def, hdiag1]
  have hjv_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      jvPaper p10SampleCh.G (1 : Fin 1 → ℂ) V p10SamplePt.γe p10SampleNc.σISq =
        jvCorr p10SampleCh.G (1 : Fin 1 → ℂ) V p10SamplePt.γe p10SampleNc.σISq := by
    rw [jvPaper_def, jvCorr_def, hdiag1]
  have hbmat_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      bMatVPaper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          (1 : Fin 1 → ℂ) V 0 =
        bMatVCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          (1 : Fin 1 → ℂ) V 0 := by
    rw [bMatVPaper_def, bMatVCorr_def, hjv_eq]
  have hbscal_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      bScalVPaper p10SampleCh p10SampleNc p10SamplePt (1 : Fin 1 → ℂ) V 0 =
        bScalVCorr p10SampleCh p10SampleNc p10SamplePt (1 : Fin 1 → ℂ) V 0 := by
    rw [bScalVPaper_def, bScalVCorr_def, hjv_eq]
  have hv0_00 : (outerProd (1 : Fin 1 → ℂ) 0 0).re = 1 := by simp [outerProd_apply]
  have hv1_00 : (outerProd p10SampleV1 0 0).re = 4 := by
    simp [p10SampleV1, outerProd_apply]; norm_num
  have h18_v0 : ConstraintC18 p10SamplePt.η (outerProd (1 : Fin 1 → ℂ)) := fun m ↦ by
    obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv0_00]; dsimp only [p10SamplePt]; norm_num
  have h18_v1 : ConstraintC18 p10SamplePt.η (outerProd p10SampleV1) := fun m ↦ by
    obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv1_00]; dsimp only [p10SamplePt]; norm_num
  obtain ⟨hb0_1, hb0_2, hb0_3⟩ := oneByOne_p10_bti_bounds (outerProd (1 : Fin 1 → ℂ))
  obtain ⟨_, hb1_2, hb1_3⟩ := oneByOne_p10_bti_bounds (outerProd p10SampleV1)
  have hbti_p {V : Matrix (Fin 1) (Fin 1) ℂ} :
      (ConstraintC21FirstCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleHalf p10SampleQuarter p10SampleQuarter (1 : Fin 1 → ℂ) V →
        ConstraintC21FirstPaper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleHalf p10SampleQuarter p10SampleQuarter (1 : Fin 1 → ℂ) V) ∧
      (ConstraintC21SecondCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleQuarter (1 : Fin 1 → ℂ) V →
        ConstraintC21SecondPaper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleQuarter (1 : Fin 1 → ℂ) V) ∧
      (ConstraintC21ThirdCorr p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleQuarter (1 : Fin 1 → ℂ) V →
        ConstraintC21ThirdPaper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
          p10SampleQuarter (1 : Fin 1 → ℂ) V) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h q; obtain rfl : q = 0 := Subsingleton.elim q 0
      have h0 := h 0; rwa [hbmat_eq, hbscal_eq]
    · intro h q; have h0 := h q; rw [hjv_eq]; exact h0
    · intro h q; obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [hbmat_eq]; exact h 0
  have hP9_v0 : FeasibleP9Paper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (outerProd (1 : Fin 1 → ℂ))
      p10SampleQuarter p10SampleQuarter := by
    refine ⟨fun k ↦ ?_, ?_, ?_, outerProd_rank_eq_one hw_ne, outerProd_posSemidef 1,
      h18_v0, hbti_p.1 hb0_1, hbti_p.2.1 hb0_2, hbti_p.2.2 hb0_3⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [hkap_eq, (oneByOne_p10_eval _).2.2.2.1, hv0_00]
      dsimp only [p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC13Paper_def, hkap_eq, (oneByOne_p10_eval _).2.2.2.2.1, hv0_00]
      dsimp only [p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC14Paper_def, hkap_eq, (oneByOne_p10_eval _).2.2.2.2.2, hv0_00]
      dsimp only [p10SampleNc, p10SamplePt]; norm_num
  have hoptP9 : IsOptimalP9Paper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (outerProd (1 : Fin 1 → ℂ))
      p10SampleQuarter p10SampleQuarter := by
    refine ⟨hP9_v0, fun V _ _ hf ↦ ?_⟩
    have h12 := hf.1 0; rw [hkap_eq, (oneByOne_p10_eval V).2.2.2.1] at h12
    have hV1 : 1 ≤ (V 0 0).re := by
      have hnc0 : p10SampleNc.σpSq 0 = 1 := rfl; have hγs : p10SamplePt.γs = 1 / 2 := rfl
      rw [hnc0, hγs] at h12; linarith
    rw [(oneByOne_p10_eval _).2.2.1, (oneByOne_p10_eval V).2.2.1, hv0_00]; linarith
  have hupd_v1 : ConstraintC21UpdatedPaper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf
      p10SampleHalf p10SampleHalf p10SampleQuarter p10SampleQuarter p10SampleZeta1
      (1 : Fin 1 → ℂ) (outerProd p10SampleV1) := by
    intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    obtain ⟨htr, hscal, _, _, _⟩ := oneByOne_p10_bti_core 1 (outerProd p10SampleV1)
    rw [hbmat_eq, hbscal_eq, htr, hscal]; dsimp [p10SampleZeta1, p10SampleHalf, p10SampleQuarter]
    rw [one_div_one_div, show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
    linarith
  have hc19_v1 : ConstraintC19 (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1) := by
    rw [constraintC19_def, one_mul, re_trace_outerProd, re_dotProduct_outerProd_mulVec]
    simp [p10SampleV1, l2NormSq_eq_sum, dotProduct]
  have hP10_v1 : FeasibleP10Paper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1)
      p10SampleQuarter p10SampleQuarter p10SampleAlpha1 p10SampleZeta1 := by
    refine ⟨fun k ↦ ?_, ?_, ?_, outerProd_posSemidef p10SampleV1, h18_v1, hc19_v1,
      hbti_p.2.1 hb1_2, hbti_p.2.2 hb1_3, hupd_v1⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [hkap_eq, (oneByOne_p10_eval _).2.2.2.1, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC13BarPaper_def, hkap_eq, (oneByOne_p10_eval _).2.2.2.2.1, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
    · rw [constraintC14BarPaper_def, hkap_eq, (oneByOne_p10_eval _).2.2.2.2.2, hv1_00]
      dsimp [p10SampleAlpha1, p10SampleNc, p10SamplePt]; norm_num
  have hoptP10 : IsOptimalP10Paper p10SampleCh p10SampleNc p10SamplePt p10SampleHalf p10SampleHalf
      p10SampleHalf (1 : Fin 1 → ℂ) (1 : Fin 1 → ℂ) 1 (outerProd p10SampleV1)
      p10SampleQuarter p10SampleQuarter p10SampleAlpha1 p10SampleZeta1 := by
    refine ⟨hP10_v1, fun V e f α ς hf ↦ ?_⟩
    obtain ⟨h12, h13, h14, _, h18, _, h21_2, h21_3, hupd⟩ := hf
    obtain ⟨htrV, hscalV, _, _, hvalV⟩ := oneByOne_p10_bti_core (f 0) V
    have hc12 := h12 0; rw [hkap_eq, (oneByOne_p10_eval V).2.2.2.1] at hc12
    rw [constraintC13BarPaper_def, hkap_eq, (oneByOne_p10_eval V).2.2.2.2.1] at h13
    rw [constraintC14BarPaper_def, hkap_eq, (oneByOne_p10_eval V).2.2.2.2.2] at h14
    have he : 1 / 4 ≤ e 0 := by have h0 := h21_2 0; rw [hjv_eq] at h0; linarith
    have hf0 : 1 / 4 ≤ f 0 := by
      have hdiag := (RCLike.nonneg_iff.mp ((h21_3 0).1.diag_nonneg (i := Sum.inr 0))).1
      rw [hbmat_eq, RCLike.re_to_complex, hvalV] at hdiag; linarith
    have hu := hupd 0; rw [hbmat_eq, hbscal_eq, htrV, hscalV] at hu
    exact oneByOne_p10_upper_core V e f α ς hc12 h13 h14 h18 he hf0 hu
  have hobj_inc : objectiveP4 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) (outerProd 1) <
      objectiveP4 p10SampleCh p10SampleNc (1 : Fin 1 → ℂ) (outerProd p10SampleV1) := by
    rw [(oneByOne_p10_eval _).2.2.1, (oneByOne_p10_eval _).2.2.1, hv0_00, hv1_00]; norm_num
  have hpow_inc : totalPowerActive p10SampleCh.G (reflectionDiag (1 : Fin 1 → ℂ)) 1
        p10SampleNc.σISq p10SamplePt.PSW p10SamplePt.PDC <
      totalPowerActive p10SampleCh.G (reflectionDiag p10SampleV1) 1
        p10SampleNc.σISq p10SamplePt.PSW p10SamplePt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add]; linarith
  have hnorm1 : l2NormSq (1 : Fin 1 → ℂ) = 1 := by
    rw [l2NormSq_eq_sum, Fin.sum_univ_one]; simp
  exact ⟨p10SampleCh, p10SampleNc, p10SamplePt, p10SampleHalf, p10SampleHalf, p10SampleHalf,
    p10SampleQuarter, p10SampleQuarter, p10SampleQuarter, p10SampleQuarter, p10SampleZeta1, 1, 1,
    p10SampleV1, 1, p10SampleAlpha1, by norm_num [p10SampleHalf], by norm_num [p10SampleHalf],
    by norm_num [p10SampleHalf], by norm_num [p10SampleHalf], zero_lt_one, zero_lt_one,
    by norm_num [p10SampleNc], zero_lt_one, by norm_num [p10SamplePt], by norm_num [p10SamplePt],
    zero_lt_one, by norm_num [p10SamplePt], zero_lt_one, zero_lt_one, by decide, hw_ne, hw_ne,
    hv1_ne, hnorm1, hoptP9, hoptP10, hobj_inc, hpow_inc⟩

end Papers.arxiv_2304_02398
