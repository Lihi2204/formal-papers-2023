module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Lyu, Chao Zhou, Shimin Gong, Dinh Thai
   Hoang, Ying-chang Liang, "Robust Secure Transmission for Active RIS Enabled Symbiotic Radio
   Multicast Communications", arXiv:2304.02398 (v2), https://arxiv.org/abs/2304.02398. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02398.BoundedReflection

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Reflection Sub-Problem Counterexamples and Bounded-CSI AO Algorithm (`Algorithm 1`)

Section 3.2 erratum counterexamples (including literal **P4** and **P5** feasibility violations and
strict `objectiveP4` / `totalPowerActive` increases under optimal corrected **P5** and **P6**
updates) and Section 3.3 Algorithm 1 (`\label{AlgorithmA}`: single-step descent under **P3** and
corrected **P4**, antitone power invariance, monotone convergence, finite-iteration
$\varepsilon$-stopping, and full-trajectory non-vacuity) of Bin Lyu, Chao Zhou, Shimin Gong, Dinh
Thai Hoang, and Ying-Chang Liang, *Robust Secure Transmission for Active RIS Enabled Symbiotic
Radio Multicast Communications*, `arXiv:2304.02398v2` (`FINAL_VERSION.tex`), formalized under
standard Lean axioms.

## Main declarations

- **Section 3.2 erratum counterexamples**: `exists_feasibleP4Paper_not_feasibleP1`,
  `exists_feasibleP5Paper_not_feasibleP4Paper`, `exists_isOptimalP6Corr_strictly_increases_power`,
  `exists_isOptimalP4P5P6Paper_strictly_increases_power`.
- **Section 3.3 alternating optimization**: `aoStepBounded_monotone_descent`,
  `aoIterate_antitone_power`, `aoIterate_tendsto_power`, `aoIterate_exists_stopping_step`,
  `exists_aoStepBounded_nontrivial`, `exists_aoIterate_nontrivial`.

## Source correspondence

- Section 3.2 (`\label{PassiveBeamBounded}`, `FINAL_VERSION.tex` lines 413–484): counterexamples to
  literal **P4**, literal **P5**, and slack-augmented **P5**/**P6** power descent.
- Section 3.3, Algorithm 1 (`\label{AlgorithmA}`, `FINAL_VERSION.tex` lines 493–520):
  `aoStepBounded_monotone_descent`, `aoIterate_antitone_power`, `aoIterate_tendsto_power`,
  `aoIterate_exists_stopping_step`, `exists_aoStepBounded_nontrivial`,
  `exists_aoIterate_nontrivial`.

## Formalization Notes

- **Section 3.2–3.3 (`FINAL_VERSION.tex` lines 414–520)**: (1) $\bm{g}_{p,k}^H \bm{V} \bm{g}_{p,k}$
  in `C12` underestimates active-RIS thermal noise at $\bm{V} = \bm{v}\bm{v}^H$
  (`exists_feasibleP4Paper_not_feasibleP1`). (2) Problem **P5** omits $\alpha_k \ge 0$ in
  $\bar{\mathrm{C12}}$–$\bar{\mathrm{C14}}$ (`exists_feasibleP5Paper_not_feasibleP4Paper`).
  (3) Even with $\alpha_k \ge 0$, maximizing the slack-augmented objective `objectiveP5` over
  **P5** or **P6** can strictly increase `objectiveP4` and `totalPowerActive` relative to the
  previous iterate (`exists_isOptimalP6Corr_strictly_increases_power`). Monotone power descent in
  Algorithm 1 holds when the reflection update solves `IsOptimalP4Corr`
  (`objectiveP4_le_of_isOptimalP4Corr`, `aoStepBounded_monotone_descent`).
-/

@[expose] public section
noncomputable section
open scoped ComplexOrder ComplexConjugate Matrix MatrixOrder

namespace Papers.arxiv_2304_02398

/-! ### 1. Erratum Counterexamples for Literal Sub-Problems `P4` and `P5` -/

private lemma exists_omega_c15Paper_zero_eve {ch : ChannelWeights 2 2 1 1}
    {nc : NoiseVariances 1 1} {pt : PowerThresholds} {v : Fin 2 → ℂ}
    (hG : ch.G = 1) (hhE : ch.hEveHat = fun _ ↦ 0) (hgE : ch.gEveHat = fun _ ↦ 0)
    (hγe : pt.γe = 1) (hσe : nc.σeSq 0 = 4) (hσI : nc.σISq = 1) (hv0 : ‖v 0‖ ≤ 1) :
    ∃ omega : Fin 1 → ℝ,
      ConstraintC15Paper ch nc pt (![1, 0]) (outerProd v) (fun _ ↦ 1) (fun _ ↦ 1) omega := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have hJ : (jvPaper ch.G e₀ (outerProd v) pt.γe nc.σISq).IsHermitian :=
    jvPaper_isHermitian ch.G e₀ (outerProd_isHermitian v) pt.γe nc.σISq
  have hquad : ∀ (Δh Δg : Fin 2 → ℂ), l2NormSq Δh + l2NormSq Δg ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 →
      (star (ch.hEveHat 0 + Δh) ⬝ᵥ (outerProd e₀ *ᵥ (ch.hEveHat 0 + Δh))).re +
        (star (ch.gEveHat 0 + Δg) ⬝ᵥ
          (jvPaper ch.G e₀ (outerProd v) pt.γe nc.σISq *ᵥ (ch.gEveHat 0 + Δg))).re ≤
        pt.γe * nc.σeSq 0 := by
    intro Δh Δg hball
    rw [hhE, hgE]; dsimp only
    rw [zero_add, zero_add, re_dotProduct_outerProd_mulVec, re_quad_jvPaper_outerProd,
      hG, hγe, hσI, hσe]
    have hd1 : star e₀ ⬝ᵥ Δh = Δh 0 := by simp [e₀, dotProduct, Fin.sum_univ_two]
    have hd2 : star Δg ⬝ᵥ (reflectionDiag v *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e₀)) =
        star (Δg 0) * v 0 := by
      simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hle_h : ‖Δh 0‖ ^ 2 ≤ l2NormSq Δh := by
      rw [l2NormSq_eq_sum, Fin.sum_univ_two]; linarith [sq_nonneg ‖Δh 1‖]
    have hle_g : ‖star (Δg 0) * v 0‖ ^ 2 ≤ l2NormSq Δg := by
      rw [norm_mul, norm_star, mul_pow, l2NormSq_eq_sum, Fin.sum_univ_two]
      have hv0_sq : ‖v 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v 0)]
      nlinarith [sq_nonneg ‖Δg 0‖, sq_nonneg ‖Δg 1‖]
    have hnn : 0 ≤ ‖star Δg ⬝ᵥ v‖ ^ 2 := sq_nonneg _
    rw [hd1, hd2]; linarith
  obtain ⟨om₀, _, hom₀⟩ := (eveLmiBlock_slater_iff hJ (outerProd_isHermitian e₀)
    (ch.gEveHat 0) (ch.hEveHat 0) pt.γe (nc.σeSq 0) 1 1 (by norm_num)).mp hquad
  refine ⟨fun _ ↦ om₀, fun q ↦ ?_⟩
  fin_cases q; exact hom₀

/-- Non-degenerate active-RIS configuration (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`,
`0 < nc.σISq`) where `FeasibleP4Paper` holds at `V = outerProd v`, yet `ConstraintC1` and
`FeasibleP1` fail because `kappaTildePaper` vanishes whereas `kappaTildeCorr = 2 * nc.σISq`. -/
theorem exists_feasibleP4Paper_not_feasibleP1 :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v : Fin 2 → ℂ) (omega : Fin 1 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v ≠ 0 ∧
        FeasibleP4Paper ch nc pt ξh ξg w (outerProd v) omega ∧
        ¬ ConstraintC1 ch nc pt w v ∧ ¬ FeasibleP1 ch nc pt ξh ξg w v := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let gP : Fin 2 → ℂ := ![1, 1]
  let v : Fin 2 → ℂ := ![1, -1]
  let hS : Fin 2 → ℂ := ![2, 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := hS, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ gP, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 4, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1
  let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have he0_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e₀] at this
  have hv_ne : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
  obtain ⟨omega, hC15⟩ := exists_omega_c15Paper_zero_eve (ch := ch) (nc := nc) (pt := pt) (v := v)
    rfl rfl rfl rfl rfl rfl (by simp [v])
  have hrefl : reflectionDiag v *ᵥ (ch.G *ᵥ e₀) = e₀ := by
    ext i; fin_cases i <;> simp [ch, v, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hhPU : Matrix.hermTraceInner (hMat e₀) (outerProd e₀) = 1 := by
    rw [hermTraceInner_hMat_outerProd]; simp [e₀, dotProduct, Fin.sum_univ_two]
  have hhSU : Matrix.hermTraceInner (hMat hS) (outerProd e₀) = 4 := by
    rw [hermTraceInner_hMat_outerProd]; simp [hS, e₀, dotProduct, Fin.sum_univ_two]; norm_num
  have hgPU : Matrix.hermTraceInner (gTildeMat gP ch.G e₀) (outerProd v) = 1 := by
    rw [hermTraceInner_gTildeMat_outerProd, hrefl]; simp [gP, e₀, dotProduct, Fin.sum_univ_two]
  have hgSU : Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd v) = 1 := by
    rw [hermTraceInner_gTildeMat_outerProd, hrefl]; simp [e₀, dotProduct, Fin.sum_univ_two]
  have hkapP : kappaTildePaper gP (outerProd v) nc.σISq = 0 := by
    rw [kappaTildePaper_outerProd]; simp [nc, gP, v, dotProduct, Fin.sum_univ_two]
  have hkapS : kappaTildePaper e₀ (outerProd v) nc.σISq = 1 := by
    rw [kappaTildePaper_outerProd]; simp [nc, e₀, v, dotProduct, Fin.sum_univ_two]
  have hP4 : FeasibleP4Paper ch nc pt ξh ξg e₀ (outerProd v) omega := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hC15, outerProd_rank_eq_one hv_ne, outerProd_posSemidef v, ?_⟩
    · change (1 : ℝ) * 1 ≤ Matrix.hermTraceInner (hMat e₀) (outerProd e₀) +
        Matrix.hermTraceInner (gTildeMat gP ch.G e₀) (outerProd v) -
        kappaTildePaper gP (outerProd v) nc.σISq * 1
      rw [hhPU, hgPU, hkapP]; norm_num
    · rw [constraintC13Paper_def]
      change (1 : ℝ) * 1 ≤ Matrix.hermTraceInner (hMat hS) (outerProd e₀) +
        Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd v) -
        kappaTildePaper e₀ (outerProd v) nc.σISq * 1
      rw [hhSU, hgSU, hkapS]; norm_num
    · rw [constraintC14Paper_def]
      change (1 : ℝ) * 1 ≤ (10 : ℝ) * Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd v) -
        kappaTildePaper e₀ (outerProd v) nc.σISq * 1
      rw [hgSU, hkapS]; norm_num
    · rw [constraintC18_outerProd_iff (by norm_num : (0 : ℝ) ≤ pt.η) v,
        constraintC5_iff_risNormBound]
      intro m; fin_cases m <;> simp [v, pt]
  have hnotC1 : ¬ ConstraintC1 ch nc pt e₀ v := by
    intro hC1
    have h0 := hC1 0
    rw [puSnr_def, avgBpskSnr_eq_parallelogram, hrefl, l2NormSq_vecMul_reflectionDiag] at h0
    have hd1 : ‖star (ch.hPU 0) ⬝ᵥ e₀‖ ^ 2 = 1 := by
      simp [ch, e₀, dotProduct, Fin.sum_univ_two]
    have hd2 : ‖star (ch.gPU 0) ⬝ᵥ e₀‖ ^ 2 = 1 := by
      simp [ch, gP, e₀, dotProduct, Fin.sum_univ_two]
    have hd3 : (∑ m : Fin 2, ‖ch.gPU 0 m‖ ^ 2 * ‖v m‖ ^ 2) = 2 := by
      simp [ch, gP, v, Fin.sum_univ_two]; norm_num
    rw [hd1, hd2, hd3] at h0
    norm_num [pt, nc] at h0
  exact ⟨ch, nc, pt, ξh, ξg, e₀, v, omega, fun _ ↦ zero_lt_one, zero_lt_one,
    fun _ ↦ by norm_num [nc], zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num [pt], zero_lt_one, zero_lt_one, he0_ne, hv_ne, hP4, hnotC1, fun hP1 ↦ hnotC1 hP1.1⟩

/-- Non-degenerate active-RIS configuration (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`,
`0 < nc.σISq`) with negative slack residuals `α i < 0` where `FeasibleP5Paper` holds at
`V = outerProd v`, yet `FeasibleP4Paper`, `FeasibleP4Corr`, and `FeasibleP1` all fail. -/
theorem exists_feasibleP5Paper_not_feasibleP4Paper :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v : Fin 2 → ℂ) (omega : Fin 1 → ℝ) (α : Fin 3 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v ≠ 0 ∧ (∀ i : Fin 3, α i < 0) ∧
        FeasibleP5Paper ch nc pt ξh ξg w (outerProd v) omega α ∧
        ¬ FeasibleP4Paper ch nc pt ξh ξg w (outerProd v) omega ∧
        ¬ FeasibleP4Corr ch nc pt ξh ξg w (outerProd v) omega ∧
        ¬ FeasibleP1 ch nc pt ξh ξg w v := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 4, σISq := 1 }
  let pt : PowerThresholds := { γs := 5, γc := 5, γe := 1, η := 2, PSW := 1, PDC := 1, L := 2 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1
  let ξg : Fin 1 → ℝ := fun _ ↦ 1
  let α : Fin 3 → ℝ := fun _ ↦ -10
  have he0_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e₀] at this
  obtain ⟨omega, hC15⟩ := exists_omega_c15Paper_zero_eve (ch := ch) (nc := nc) (pt := pt) (v := e₀)
    rfl rfl rfl rfl rfl rfl (by simp [e₀])
  have hh0 : Matrix.hermTraceInner (hMat e₀) (outerProd e₀) = 1 := by
    rw [hermTraceInner_hMat_outerProd]; simp [e₀, dotProduct, Fin.sum_univ_two]
  have hg0 : Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) = 1 := by
    rw [hermTraceInner_gTildeMat_outerProd]
    simp [ch, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hkapP : kappaTildePaper e₀ (outerProd e₀) nc.σISq = 1 := by
    rw [kappaTildePaper_outerProd]; simp [nc, e₀, dotProduct, Fin.sum_univ_two]
  have hkapC : kappaTildeCorr e₀ (outerProd e₀) nc.σISq = 1 := by
    rw [kappaTildeCorr_eq, l2NormSq_vecMul_reflectionDiag]; simp [nc, e₀, Fin.sum_univ_two]
  have hP5 : FeasibleP5Paper ch nc pt ξh ξg e₀ (outerProd e₀) omega α := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hC15, outerProd_rank_eq_one he0_ne, outerProd_posSemidef e₀, ?_⟩
    · change (5 + (-10 : ℝ)) * 1 ≤ Matrix.hermTraceInner (hMat e₀) (outerProd e₀) +
        Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) -
        kappaTildePaper e₀ (outerProd e₀) nc.σISq * 5
      rw [hh0, hg0, hkapP]; norm_num
    · rw [constraintC13BarPaper_def]
      change (5 + (-10 : ℝ)) * 1 ≤ Matrix.hermTraceInner (hMat e₀) (outerProd e₀) +
        Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) -
        kappaTildePaper e₀ (outerProd e₀) nc.σISq * 5
      rw [hh0, hg0, hkapP]; norm_num
    · rw [constraintC14BarPaper_def]
      change (5 + (-10 : ℝ)) * 1 ≤
        (2 : ℝ) * Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) -
          kappaTildePaper e₀ (outerProd e₀) nc.σISq * 5
      rw [hg0, hkapP]; norm_num
    · rw [constraintC18_outerProd_iff (by norm_num : (0 : ℝ) ≤ pt.η) e₀,
        constraintC5_iff_risNormBound]
      intro m; fin_cases m <;> simp [e₀, pt]
  have hnotP4P : ¬ FeasibleP4Paper ch nc pt ξh ξg e₀ (outerProd e₀) omega := by
    intro hP4; have h12 := hP4.1 0
    change (1 : ℝ) * 5 ≤ Matrix.hermTraceInner (hMat e₀) (outerProd e₀) +
      Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) -
      kappaTildePaper e₀ (outerProd e₀) nc.σISq * 5 at h12
    rw [hh0, hg0, hkapP] at h12; norm_num at h12
  have hnotC12C : ¬ ConstraintC12Corr ch nc pt e₀ (outerProd e₀) := by
    intro h12; have h0 := h12 0
    change (1 : ℝ) * 5 ≤ Matrix.hermTraceInner (hMat e₀) (outerProd e₀) +
      Matrix.hermTraceInner (gTildeMat e₀ ch.G e₀) (outerProd e₀) -
      kappaTildeCorr e₀ (outerProd e₀) nc.σISq * 5 at h0
    rw [hh0, hg0, hkapC] at h0; norm_num at h0
  have hnotP4C : ¬ FeasibleP4Corr ch nc pt ξh ξg e₀ (outerProd e₀) omega :=
    fun hP4 ↦ hnotC12C hP4.1
  have hnotP1 : ¬ FeasibleP1 ch nc pt ξh ξg e₀ e₀ := fun hP1 ↦
    hnotC12C ((constraintC12Corr_outerProd_iff ch nc pt e₀ e₀
      (fun _ ↦ zero_lt_one) zero_le_one).mpr hP1.1)
  exact ⟨ch, nc, pt, ξh, ξg, e₀, e₀, omega, α, fun _ ↦ zero_lt_one, zero_lt_one,
    fun _ ↦ by norm_num [nc], zero_lt_one, by norm_num [pt], by norm_num [pt], zero_lt_one,
    by norm_num [pt], zero_lt_one, zero_lt_one, he0_ne, he0_ne, fun _ ↦ by norm_num [α],
    hP5, hnotP4P, hnotP4C, hnotP1⟩

/-! ### 2. Alternating Optimization Descent, Convergence, and Stopping -/

/-- One alternating-optimization outer step from `(w₀, v₀)` via `(P3, P4Corr)` preserves
`FeasibleP1` and `ConstraintC2JointBall` and decreases `totalPowerActive` monotonically. -/
theorem aoStepBounded_monotone_descent {N M K Q : ℕ} (hN : 0 < N)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ξh ξg : Fin Q → ℝ) (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2) {w₀ w₁ : Fin N → ℂ} {v₀ v₁ : Fin M → ℂ}
    (hC1_0 : ConstraintC1 ch nc pt w₀ v₀) (hC2J_0 : ConstraintC2JointBall ch nc pt ξh ξg w₀ v₀)
    (hC3_0 : ConstraintC3 ch nc pt w₀ v₀) (hC4_0 : ConstraintC4 ch nc pt w₀ v₀)
    (hC5_0 : ConstraintC5 pt.η v₀)
    {W₁ : Matrix (Fin N) (Fin N) ℂ} {varpi₁ : Fin Q → ℝ}
    (hP3_opt : IsOptimalP3 ch nc pt ξh ξg v₀ W₁ varpi₁) (hW₁ : W₁ = outerProd w₁)
    {V₁ : Matrix (Fin M) (Fin M) ℂ} {omega₁ : Fin Q → ℝ}
    (hP4_opt : IsOptimalP4Corr ch nc pt ξh ξg w₁ V₁ omega₁) (hV₁ : V₁ = outerProd v₁) :
    FeasibleP1 ch nc pt ξh ξg w₁ v₁ ∧ ConstraintC2JointBall ch nc pt ξh ξg w₁ v₁ ∧
      totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ∧
      totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ≤
        totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
  obtain ⟨varpi₀, hC9_0⟩ :=
    (constraintC2JointBall_iff_constraintC9 ch nc pt hN ξh ξg w₀ v₀ hσe hσI hξ).mp hC2J_0
  have hP3_0 : FeasibleP3 ch nc pt ξh ξg v₀ (outerProd w₀) varpi₀ :=
    ⟨(constraintC6_outerProd_iff ch nc pt w₀ v₀ hσp hσI).mpr hC1_0,
      (constraintC7_outerProd_iff ch nc pt w₀ v₀ hσs hσI).mpr hC3_0,
      (constraintC8_outerProd_iff ch nc pt w₀ v₀ hσs hσI).mpr hC4_0,
      hC9_0, outerProd_posSemidef w₀⟩
  have hP3_feas1 : FeasibleP3 ch nc pt ξh ξg v₀ (outerProd w₁) varpi₁ := hW₁ ▸ hP3_opt.1
  obtain ⟨hC6_1, hC7_1, hC8_1, hC9_1, _⟩ := hP3_feas1
  have hC1_w1 : ConstraintC1 ch nc pt w₁ v₀ :=
    (constraintC6_outerProd_iff ch nc pt w₁ v₀ hσp hσI).mp hC6_1
  have hC2J_w1 : ConstraintC2JointBall ch nc pt ξh ξg w₁ v₀ :=
    (constraintC2JointBall_iff_constraintC9 ch nc pt hN ξh ξg w₁ v₀ hσe hσI hξ).mpr
      ⟨varpi₁, hC9_1⟩
  have hC3_w1 : ConstraintC3 ch nc pt w₁ v₀ :=
    (constraintC7_outerProd_iff ch nc pt w₁ v₀ hσs hσI).mp hC7_1
  have hC4_w1 : ConstraintC4 ch nc pt w₁ v₀ :=
    (constraintC8_outerProd_iff ch nc pt w₁ v₀ hσs hσI).mp hC8_1
  have hP4_desc : objectiveP4 ch nc w₁ V₁ ≤ objectiveP4 ch nc w₁ (outerProd v₀) :=
    objectiveP4_le_of_isOptimalP4Corr hN hη hσp hσs hσe hσI hγc hξ hC1_w1 hC2J_w1 hC3_w1 hC4_w1
      hC5_0 hP4_opt
  have hobjP2 : objectiveP2 ch v₀ (outerProd w₁) ≤ objectiveP2 ch v₀ (outerProd w₀) := by
    rw [← hW₁]; exact hP3_opt.2 (outerProd w₀) varpi₀ hP3_0
  have hpow1 : totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC ≤
      totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP2_add, totalPowerActive_eq_objectiveP2_add]; linarith
  have hpow2 : totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC ≤
      totalPowerActive ch.G (reflectionDiag v₀) w₁ nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add, ← hV₁]; linarith
  obtain ⟨h12, h13, h14, h15, _, _, h18⟩ := hV₁ ▸ hP4_opt.1
  have hC2J_1 : ConstraintC2JointBall ch nc pt ξh ξg w₁ v₁ :=
    (constraintC2JointBall_iff_constraintC15Corr ch nc pt w₁ ξh ξg hN v₁ hσe hσI hξ).mpr
      ⟨omega₁, h15⟩
  exact ⟨⟨(constraintC12Corr_outerProd_iff ch nc pt w₁ v₁ hσp hσI).mp h12,
    constraintC2JointBall_implies_constraintC2 ch nc pt ξh ξg hC2J_1,
    (constraintC13Corr_outerProd_iff ch nc pt w₁ v₁ hσs hσI).mp h13,
    (constraintC14Corr_outerProd_iff ch nc pt w₁ v₁ hσs hσI).mp h14,
    (constraintC18_outerProd_iff hη v₁).mp h18⟩, hC2J_1, hpow2, hpow1⟩

/-- Multi-step feasibility invariance and antitone total system power across any sequence of
alternating `(P3, P4Corr)` updates. -/
theorem aoIterate_antitone_power {N M K Q : ℕ} (hN : 0 < N)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ξh ξg : Fin Q → ℝ) (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2)
    (wSeq : ℕ → Fin N → ℂ) (vSeq : ℕ → Fin M → ℂ)
    (varpiSeq : ℕ → Fin Q → ℝ) (omegaSeq : ℕ → Fin Q → ℝ)
    (hinit : ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC2JointBall ch nc pt ξh ξg (wSeq 0) (vSeq 0) ∧
      ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC5 pt.η (vSeq 0))
    (hstep : ∀ r : ℕ, IsOptimalP3 ch nc pt ξh ξg (vSeq r) (outerProd (wSeq (r + 1)))
        (varpiSeq (r + 1)) ∧ IsOptimalP4Corr ch nc pt ξh ξg (wSeq (r + 1))
        (outerProd (vSeq (r + 1))) (omegaSeq (r + 1))) :
    (∀ r : ℕ, FeasibleP1 ch nc pt ξh ξg (wSeq r) (vSeq r) ∧
        ConstraintC2JointBall ch nc pt ξh ξg (wSeq r) (vSeq r)) ∧
      Antitone (fun r ↦ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r)
        nc.σISq pt.PSW pt.PDC) := by
  have hinv : ∀ r : ℕ, FeasibleP1 ch nc pt ξh ξg (wSeq r) (vSeq r) ∧
      ConstraintC2JointBall ch nc pt ξh ξg (wSeq r) (vSeq r) := by
    intro r; induction r with
    | zero =>
        obtain ⟨h1, h2j, h3, h4, h5⟩ := hinit
        exact ⟨⟨h1, constraintC2JointBall_implies_constraintC2 ch nc pt ξh ξg h2j, h3, h4, h5⟩, h2j⟩
    | succ r ih =>
        obtain ⟨⟨h1, _, h3, h4, h5⟩, h2j⟩ := ih; obtain ⟨hp3, hp4⟩ := hstep r
        have hs := aoStepBounded_monotone_descent hN ch nc pt ξh ξg hη hσp hσs hσe hσI hγc hξ
          h1 h2j h3 h4 h5 hp3 rfl hp4 rfl
        exact ⟨hs.1, hs.2.1⟩
  refine ⟨hinv, antitone_nat_of_succ_le fun r ↦ ?_⟩
  obtain ⟨⟨h1, _, h3, h4, h5⟩, h2j⟩ := hinv r; obtain ⟨hp3, hp4⟩ := hstep r
  obtain ⟨_, _, hpow2, hpow1⟩ := aoStepBounded_monotone_descent hN ch nc pt ξh ξg hη hσp hσs
    hσe hσI hγc hξ h1 h2j h3 h4 h5 hp3 rfl hp4 rfl
  exact hpow2.trans hpow1

/-- Total system power along any alternating `(P3, P4Corr)` trajectory converges to a finite limit
`pLim` bounded below by `risCircuitPower M pt.PSW pt.PDC`. -/
theorem aoIterate_tendsto_power {N M K Q : ℕ} (hN : 0 < N)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ξh ξg : Fin Q → ℝ) (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2)
    (wSeq : ℕ → Fin N → ℂ) (vSeq : ℕ → Fin M → ℂ)
    (varpiSeq : ℕ → Fin Q → ℝ) (omegaSeq : ℕ → Fin Q → ℝ)
    (hinit : ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC2JointBall ch nc pt ξh ξg (wSeq 0) (vSeq 0) ∧
      ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC5 pt.η (vSeq 0))
    (hstep : ∀ r : ℕ, IsOptimalP3 ch nc pt ξh ξg (vSeq r) (outerProd (wSeq (r + 1)))
        (varpiSeq (r + 1)) ∧ IsOptimalP4Corr ch nc pt ξh ξg (wSeq (r + 1))
        (outerProd (vSeq (r + 1))) (omegaSeq (r + 1))) :
    ∃ pLim : ℝ, risCircuitPower M pt.PSW pt.PDC ≤ pLim ∧
      Filter.Tendsto (fun r ↦ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r)
        nc.σISq pt.PSW pt.PDC) Filter.atTop (nhds pLim) := by
  let P : ℕ → ℝ := fun r ↦
    totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC
  have hanti : Antitone P :=
    (aoIterate_antitone_power hN ch nc pt ξh ξg hη hσp hσs hσe hσI hγc hξ wSeq vSeq varpiSeq
      omegaSeq hinit hstep).2
  have hlow : ∀ r : ℕ, risCircuitPower M pt.PSW pt.PDC ≤ P r := fun r ↦
    totalPowerActive_ge_circuitPower ch.G (reflectionDiag (vSeq r)) (wSeq r) hσI pt.PSW pt.PDC
  have hbdd : BddBelow (Set.range P) :=
    ⟨risCircuitPower M pt.PSW pt.PDC, by rintro _ ⟨r, rfl⟩; exact hlow r⟩
  exact ⟨⨅ r : ℕ, P r, le_ciInf hlow, tendsto_atTop_ciInf hanti hbdd⟩

/-- For every convergence tolerance `0 < ε`, any alternating `(P3, P4Corr)` trajectory reaches an
iteration `r` where the consecutive power decrease lies in `[0, ε)`. -/
theorem aoIterate_exists_stopping_step {N M K Q : ℕ} (hN : 0 < N)
    (ch : ChannelWeights N M K Q) (nc : NoiseVariances K Q) (pt : PowerThresholds)
    (ξh ξg : Fin Q → ℝ) (hη : 0 ≤ pt.η) (hσp : ∀ k : Fin K, 0 < nc.σpSq k) (hσs : 0 < nc.σsSq)
    (hσe : ∀ q : Fin Q, 0 < nc.σeSq q) (hσI : 0 ≤ nc.σISq) (hγc : 0 < pt.γc)
    (hξ : ∀ q : Fin Q, 0 < ξh q ^ 2 + ξg q ^ 2)
    (wSeq : ℕ → Fin N → ℂ) (vSeq : ℕ → Fin M → ℂ)
    (varpiSeq : ℕ → Fin Q → ℝ) (omegaSeq : ℕ → Fin Q → ℝ)
    (hinit : ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC2JointBall ch nc pt ξh ξg (wSeq 0) (vSeq 0) ∧
      ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧
      ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC5 pt.η (vSeq 0))
    (hstep : ∀ r : ℕ, IsOptimalP3 ch nc pt ξh ξg (vSeq r) (outerProd (wSeq (r + 1)))
        (varpiSeq (r + 1)) ∧ IsOptimalP4Corr ch nc pt ξh ξg (wSeq (r + 1))
        (outerProd (vSeq (r + 1))) (omegaSeq (r + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ,
      0 ≤ totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC -
          totalPowerActive ch.G (reflectionDiag (vSeq (r + 1))) (wSeq (r + 1))
            nc.σISq pt.PSW pt.PDC ∧
        totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC -
          totalPowerActive ch.G (reflectionDiag (vSeq (r + 1))) (wSeq (r + 1))
            nc.σISq pt.PSW pt.PDC < ε := by
  let P : ℕ → ℝ := fun r ↦
    totalPowerActive ch.G (reflectionDiag (vSeq r)) (wSeq r) nc.σISq pt.PSW pt.PDC
  have hanti : Antitone P :=
    (aoIterate_antitone_power hN ch nc pt ξh ξg hη hσp hσs hσe hσI hγc hξ wSeq vSeq varpiSeq
      omegaSeq hinit hstep).2
  have hnn : ∀ r : ℕ, 0 ≤ P r - P (r + 1) := fun r ↦ sub_nonneg.mpr (hanti (Nat.le_succ r))
  by_contra hno
  have hge : ∀ r : ℕ, ε ≤ P r - P (r + 1) := fun r ↦
    le_of_not_gt fun hlt ↦ hno ⟨r, hnn r, hlt⟩
  have hdec : ∀ k : ℕ, P k ≤ P 0 - (k : ℝ) * ε := by
    intro k; induction k with
    | zero => simp
    | succ k ih => have hk := hge k; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((P 0 - risCircuitPower M pt.PSW pt.PDC) / ε)
  have hmul : P 0 - risCircuitPower M pt.PSW pt.PDC < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hlow := totalPowerActive_ge_circuitPower ch.G (reflectionDiag (vSeq k)) (wSeq k)
    hσI pt.PSW pt.PDC
  linarith [hdec k]

private lemma boundedAoStepSample :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w₀ e₀ : Fin 2 → ℂ) (varpi₁ omega₁ : Fin 1 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.L ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w₀ ≠ 0 ∧ e₀ ≠ 0 ∧
        ConstraintC1 ch nc pt w₀ e₀ ∧ ConstraintC2JointBall ch nc pt ξh ξg w₀ e₀ ∧
        ConstraintC3 ch nc pt w₀ e₀ ∧ ConstraintC4 ch nc pt w₀ e₀ ∧ ConstraintC5 pt.η e₀ ∧
        IsOptimalP3 ch nc pt ξh ξg e₀ (outerProd e₀) varpi₁ ∧
        IsOptimalP4Corr ch nc pt ξh ξg e₀ (outerProd e₀) omega₁ ∧
        totalPowerActive ch.G (reflectionDiag e₀) e₀ nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag e₀) w₀ nc.σISq pt.PSW pt.PDC := by
  let e₀ : Fin 2 → ℂ := ![1, 0]
  let w₀ : Fin 2 → ℂ := ![(3 / 2 : ℂ), 0]
  let ch : ChannelWeights 2 2 1 1 :=
    { G := 1, hPU := fun _ ↦ e₀, hSU := e₀, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ e₀, gSU := e₀, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 5, σISq := 1 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 1, η := 2, PSW := 1, PDC := 1, L := 2 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1
  let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have he0_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [e₀] at this
  have hw0_ne : w₀ ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [w₀] at this
  have hnorm0 : l2NormSq (star e₀ ᵥ* reflectionDiag e₀) = 1 := by
    rw [l2NormSq_vecMul_reflectionDiag]; simp [e₀, Fin.sum_univ_two]
  have hC5_0 : ConstraintC5 pt.η e₀ := by
    rw [constraintC5_iff_risNormBound]; intro m; fin_cases m <;> simp [e₀, pt]
  have hfeas_scale : ∀ (c : ℝ), 1 ≤ c → c ^ 2 ≤ 5 / 2 →
      let wc : Fin 2 → ℂ := ![(c : ℂ), 0]
      ConstraintC1 ch nc pt wc e₀ ∧ ConstraintC3 ch nc pt wc e₀ ∧
        ConstraintC4 ch nc pt wc e₀ ∧ ConstraintC2JointBall ch nc pt ξh ξg wc e₀ := by
    intro c hc1 hc2 wc
    have hc_nn : 0 ≤ c := by linarith
    have hc_sq1 : 1 ≤ c ^ 2 := by nlinarith
    have hw_dot : ‖star e₀ ⬝ᵥ wc‖ ^ 2 = c ^ 2 := by
      have hs : star e₀ ⬝ᵥ wc = (c : ℂ) := by simp [e₀, wc, dotProduct, Fin.sum_univ_two]
      rw [hs, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    have hw_ref : ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2 = c ^ 2 := by
      have hs : star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc)) = (c : ℂ) := by
        simp [ch, e₀, wc, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hs, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    refine ⟨fun k ↦ ?_, ?_, ?_, fun q Δh Δg hball ↦ ?_⟩
    · rw [puSnr_def, avgBpskSnr_eq_parallelogram]
      change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ wc‖ ^ 2 +
        ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hw_dot, hw_ref, hnorm0]; linarith
    · rw [constraintC3_def, suPrimarySnr_def, avgBpskSnr_eq_parallelogram]
      change (1 : ℝ) ≤ (‖star e₀ ⬝ᵥ wc‖ ^ 2 +
        ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hw_dot, hw_ref, hnorm0]; linarith
    · rw [constraintC4_def, suSecondarySnr_def]
      change (1 : ℝ) ≤ ((2 : ℝ) * ‖star e₀ ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2) /
        (1 + 1 * l2NormSq (star e₀ ᵥ* reflectionDiag e₀))
      rw [hw_ref, hnorm0]; linarith
    · rw [eveSnr_le_iff_jwMat ch nc pt e₀ wc q (by norm_num [nc]) zero_le_one Δh Δg,
        re_dotProduct_outerProd_mulVec, re_quad_jwMat_outerProd]
      have hd1 : ‖star wc ⬝ᵥ (ch.hEveHat q + Δh)‖ ^ 2 = c ^ 2 * ‖Δh 0‖ ^ 2 := by
        have hs : star wc ⬝ᵥ (ch.hEveHat q + Δh) = (c : ℂ) * Δh 0 := by
          simp [ch, wc, dotProduct, Fin.sum_univ_two]
        rw [hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc_nn]
      have hd2 : ‖star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2 =
          c ^ 2 * ‖Δg 0‖ ^ 2 := by
        have hs : star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc)) =
            star (Δg 0) * (c : ℂ) := by
          simp [ch, e₀, wc, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        rw [hs, norm_mul, norm_star, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc_nn]; ring
      have hle_h : ‖Δh 0‖ ^ 2 ≤ l2NormSq Δh := by
        rw [l2NormSq_eq_sum, Fin.sum_univ_two]; linarith [sq_nonneg ‖Δh 1‖]
      have hle_g : ‖Δg 0‖ ^ 2 ≤ l2NormSq Δg := by
        rw [l2NormSq_eq_sum, Fin.sum_univ_two]; linarith [sq_nonneg ‖Δg 1‖]
      have hnn : 0 ≤ l2NormSq (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag e₀) := l2NormSq_nonneg _
      change ‖star wc ⬝ᵥ (ch.hEveHat q + Δh)‖ ^ 2 +
        (‖star (ch.gEveHat q + Δg) ⬝ᵥ (reflectionDiag e₀ *ᵥ (ch.G *ᵥ wc))‖ ^ 2 -
          1 * 1 * l2NormSq (star (ch.gEveHat q + Δg) ᵥ* reflectionDiag e₀)) ≤ 1 * 5
      rw [hd1, hd2]; change l2NormSq Δh + l2NormSq Δg ≤ 1 ^ 2 + 1 ^ 2 at hball
      nlinarith [l2NormSq_nonneg Δh, l2NormSq_nonneg Δg]
  have hw0_eq : ![((3 / 2 : ℝ) : ℂ), 0] = w₀ := by ext i; fin_cases i <;> norm_num [w₀]
  have he0_eq : ![((1 : ℝ) : ℂ), 0] = e₀ := by ext i; fin_cases i <;> norm_num [e₀]
  obtain ⟨hC1_0, hC3_0, hC4_0, hC2J_0⟩ :=
    hw0_eq ▸ hfeas_scale (3 / 2) (by norm_num) (by norm_num)
  obtain ⟨hC1_1, hC3_1, hC4_1, hC2J_1⟩ := he0_eq ▸ hfeas_scale 1 le_rfl (by norm_num)
  obtain ⟨varpi₁, hC9_1⟩ := (constraintC2JointBall_iff_constraintC9 ch nc pt (by norm_num)
    ξh ξg e₀ e₀ (fun _ ↦ by norm_num [nc]) zero_le_one (fun _ ↦ by norm_num [ξh, ξg])).mp hC2J_1
  obtain ⟨omega₁, hC15_1⟩ := (constraintC2JointBall_iff_constraintC15Corr ch nc pt e₀ ξh ξg
    (by norm_num) e₀ (fun _ ↦ by norm_num [nc]) zero_le_one
    (fun _ ↦ by norm_num [ξh, ξg])).mp hC2J_1
  have hP3_feas : FeasibleP3 ch nc pt ξh ξg e₀ (outerProd e₀) varpi₁ :=
    ⟨(constraintC6_outerProd_iff ch nc pt e₀ e₀ (fun _ ↦ zero_lt_one) zero_le_one).mpr hC1_1,
      (constraintC7_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC3_1,
      (constraintC8_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC4_1,
      hC9_1, outerProd_posSemidef e₀⟩
  have hups : upsilonMat ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upsilonMat_def, ch, e₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hgmat : gMat ch.gSU ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gMat_def, ch, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htr_e0 : ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.hermTraceInner (outerProd e₀) W = (W 0 0).re := fun W ↦ by
    simp [Matrix.hermTraceInner_def, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, e₀]
  have hP3_opt : IsOptimalP3 ch nc pt ξh ξg e₀ (outerProd e₀) varpi₁ := by
    refine ⟨hP3_feas, fun W vp hfeas ↦ ?_⟩
    obtain ⟨_, _, hC8, _, hC11⟩ := hfeas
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
  have hP4_feas : FeasibleP4Corr ch nc pt ξh ξg e₀ (outerProd e₀) omega₁ :=
    ⟨(constraintC12Corr_outerProd_iff ch nc pt e₀ e₀ (fun _ ↦ zero_lt_one) zero_le_one).mpr hC1_1,
      (constraintC13Corr_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC3_1,
      (constraintC14Corr_outerProd_iff ch nc pt e₀ e₀ zero_lt_one zero_le_one).mpr hC4_1,
      hC15_1, outerProd_rank_eq_one he0_ne, outerProd_posSemidef e₀,
      (constraintC18_outerProd_iff (by norm_num : (0 : ℝ) ≤ pt.η) e₀).mpr hC5_0⟩
  have hgtilde : gTildeMat ch.gSU ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gTildeMat_def, ch, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hupsbar : upsilonBarMat ch.G e₀ = outerProd e₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upsilonBarMat_def, ch, e₀]
  have hP4_opt : IsOptimalP4Corr ch nc pt ξh ξg e₀ (outerProd e₀) omega₁ := by
    refine ⟨hP4_feas, fun V om hfeas ↦ ?_⟩
    obtain ⟨_, _, hC14, _, _, hC17, _⟩ := hfeas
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
  exact ⟨ch, nc, pt, ξh, ξg, w₀, e₀, varpi₁, omega₁, fun _ ↦ zero_lt_one, zero_lt_one,
    fun _ ↦ by norm_num [nc], zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num [pt], by decide, zero_lt_one, zero_lt_one, hw0_ne, he0_ne,
    hC1_0, hC2J_0, hC3_0, hC4_0, hC5_0, hP3_opt, hP4_opt, hpow_lt⟩

/-- Non-vacuity witness (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`, `0 < nc.σISq`) satisfying all
hypotheses of `aoStepBounded_monotone_descent` (with `IsOptimalP4Corr`) and strict total-power
decrease. -/
theorem exists_aoStepBounded_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w₀ w₁ v₀ v₁ : Fin 2 → ℂ) (varpi₁ omega₁ : Fin 1 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < ξh 0 ∧ 0 < ξg 0 ∧ w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧
        ConstraintC1 ch nc pt w₀ v₀ ∧ ConstraintC2JointBall ch nc pt ξh ξg w₀ v₀ ∧
        ConstraintC3 ch nc pt w₀ v₀ ∧ ConstraintC4 ch nc pt w₀ v₀ ∧ ConstraintC5 pt.η v₀ ∧
        IsOptimalP3 ch nc pt ξh ξg v₀ (outerProd w₁) varpi₁ ∧
        IsOptimalP4Corr ch nc pt ξh ξg w₁ (outerProd v₁) omega₁ ∧
        totalPowerActive ch.G (reflectionDiag v₁) w₁ nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₀) w₀ nc.σISq pt.PSW pt.PDC := by
  obtain ⟨ch, nc, pt, ξh, ξg, w₀, e₀, varpi₁, omega₁, hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, _,
    hξh, hξg, hw0, he0, hC1, hC2J, hC3, hC4, hC5, hP3, hP4, hlt⟩ := boundedAoStepSample
  exact ⟨ch, nc, pt, ξh, ξg, w₀, e₀, e₀, e₀, varpi₁, omega₁, hσp, hσs, hσe, hσI, hγs, hγc, hγe,
    hη, hξh, hξg, hw0, he0, he0, he0, hC1, hC2J, hC3, hC4, hC5, hP3, hP4, hlt⟩

/-- Infinite-trajectory non-vacuity witness (`N = 2, M = 2, K = 1, Q = 1`, `1 < pt.η`,
`0 < nc.σISq`) jointly inhabiting all `hinit` and `∀ r : ℕ, hstep r` hypotheses of
`aoIterate_antitone_power`, `aoIterate_tendsto_power`, and `aoIterate_exists_stopping_step`, with
strict descent at `r = 0`. -/
theorem exists_aoIterate_nontrivial :
    ∃ (ch : ChannelWeights 2 2 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (wSeq vSeq : ℕ → Fin 2 → ℂ) (varpiSeq omegaSeq : ℕ → Fin 1 → ℝ),
      (∀ k : Fin 1, 0 < nc.σpSq k) ∧ 0 < nc.σsSq ∧ (∀ q : Fin 1, 0 < nc.σeSq q) ∧
        0 < nc.σISq ∧ 0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧
        0 < pt.L ∧ 0 < ξh 0 ∧ 0 < ξg 0 ∧ (∀ r : ℕ, wSeq r ≠ 0 ∧ vSeq r ≠ 0) ∧
        (ConstraintC1 ch nc pt (wSeq 0) (vSeq 0) ∧
          ConstraintC2JointBall ch nc pt ξh ξg (wSeq 0) (vSeq 0) ∧
          ConstraintC3 ch nc pt (wSeq 0) (vSeq 0) ∧
          ConstraintC4 ch nc pt (wSeq 0) (vSeq 0) ∧ ConstraintC5 pt.η (vSeq 0)) ∧
        (∀ r : ℕ, IsOptimalP3 ch nc pt ξh ξg (vSeq r) (outerProd (wSeq (r + 1)))
            (varpiSeq (r + 1)) ∧ IsOptimalP4Corr ch nc pt ξh ξg (wSeq (r + 1))
            (outerProd (vSeq (r + 1))) (omegaSeq (r + 1))) ∧
        totalPowerActive ch.G (reflectionDiag (vSeq 1)) (wSeq 1) nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag (vSeq 0)) (wSeq 0) nc.σISq pt.PSW pt.PDC := by
  obtain ⟨ch, nc, pt, ξh, ξg, w₀, e₀, varpi₁, omega₁, hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, hL,
    hξh, hξg, hw0, he0, hC1, hC2J, hC3, hC4, hC5, hP3, hP4, hlt⟩ := boundedAoStepSample
  let wSeq : ℕ → Fin 2 → ℂ := fun r ↦ if r = 0 then w₀ else e₀
  let vSeq : ℕ → Fin 2 → ℂ := fun _ ↦ e₀
  refine ⟨ch, nc, pt, ξh, ξg, wSeq, vSeq, fun _ ↦ varpi₁, fun _ ↦ omega₁,
    hσp, hσs, hσe, hσI, hγs, hγc, hγe, hη, hL, hξh, hξg, ?_, ⟨hC1, hC2J, hC3, hC4, hC5⟩, ?_, hlt⟩
  · intro r; rcases r with _ | r <;> simp [wSeq, vSeq, hw0, he0]
  · intro r; simp only [wSeq, vSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ⟨hP3, hP4⟩

/-- Non-descent counterexample for corrected **P5** and **P6** (`N = 1, M = 1, K = 1, Q = 1`, all
parameters strictly positive, `1 < pt.η`, feasible `v₀`): maximizing `objectiveP5` over
`FeasibleP5Corr` or `FeasibleP6Corr` strictly increases `objectiveP4` and `totalPowerActive`
relative to `v₀`. -/
theorem exists_isOptimalP6Corr_strictly_increases_power :
    ∃ (ch : ChannelWeights 1 1 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v₀ v₁ ϑ : Fin 1 → ℂ) (om₀ om₁ : Fin 1 → ℝ) (α₁ : Fin 3 → ℝ),
      0 < nc.σpSq 0 ∧ 0 < nc.σsSq ∧ 0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧
        0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.PSW ∧ 0 < pt.PDC ∧
        0 < pt.L ∧ 0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ l2NormSq ϑ = 1 ∧
        FeasibleP4Corr ch nc pt ξh ξg w (outerProd v₀) om₀ ∧
        IsOptimalP5Corr ch nc pt ξh ξg w (outerProd v₁) om₁ α₁ ∧
        IsOptimalP6Corr ch nc pt ξh ξg w ϑ 1 (outerProd v₁) om₁ α₁ ∧
        objectiveP4 ch nc w (outerProd v₀) < objectiveP4 ch nc w (outerProd v₁) ∧
        totalPowerActive ch.G (reflectionDiag v₀) w nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₁) w nc.σISq pt.PSW pt.PDC := by
  let oneV : Fin 1 → ℂ := fun _ ↦ 1
  let v₀ : Fin 1 → ℂ := fun _ ↦ ((√2 : ℝ) : ℂ)
  let v₁ : Fin 1 → ℂ := fun _ ↦ 2
  let ch : ChannelWeights 1 1 1 1 :=
    { G := 1, hPU := fun _ ↦ 0, hSU := 0, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ oneV, gSU := oneV, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 / 10 }
  let pt : PowerThresholds := { γs := 1, γc := 1, γe := 100, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1; let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have hw_ne : oneV ≠ 0 := fun h ↦ by simpa [oneV] using congrFun h 0
  have hv0_ne : v₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp only [v₀, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hv1_ne : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 0
  have hV_val (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) V = (V 0 0).re ∧
        (V.trace).re = (V 0 0).re := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.hermTraceInner_def, Matrix.one_mul, Matrix.trace, Fin.sum_univ_one]
      rfl
    · rw [Matrix.trace, Fin.sum_univ_one]; rfl
  have hgtilde_one : ∀ g : Fin 1 → ℂ, g = oneV →
      gTildeMat g ch.G oneV = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro g hg; subst hg; ext i j; fin_cases i; fin_cases j
    simp [gTildeMat_def, ch, oneV, outerProd_apply]
  have hups_one : upsilonBarMat ch.G oneV = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [upsilonBarMat_def, ch, oneV]
  have hkap_V (V : Matrix (Fin 1) (Fin 1) ℂ) :
      kappaTildeCorr oneV V nc.σISq = (1 / 10 : ℝ) * (V 0 0).re := by
    rw [kappaTildeCorr_def]
    simp [oneV, nc, dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
  have hjv_V (V : Matrix (Fin 1) (Fin 1) ℂ) :
      jvCorr ch.G oneV V pt.γe nc.σISq = (-9 : ℂ) • V := by
    ext i j; fin_cases i; fin_cases j
    simp [jvCorr_def, ch, oneV, pt, nc]; ring
  have hc15_all (V : Matrix (Fin 1) (Fin 1) ℂ) (hpsd : V.PosSemidef) :
      ConstraintC15Corr ch nc pt oneV V ξh ξg (fun _ ↦ 2) := by
    intro q; fin_cases q; rw [vHatMatCorr_def, hjv_V]
    have hV00_nn : 0 ≤ (V 0 0).re := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    have hV00_im : (V 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hpsd.isHermitian.apply 0 0)
    have hV_eq : V = Matrix.diagonal (fun _ ↦ ((V 0 0).re : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.ext_iff, hV00_im]
    have hW1 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - outerProd oneV) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [oneV, outerProd_apply]; norm_num
    have hJ : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (-9 : ℂ) • V) =
        Matrix.diagonal (fun _ ↦ ((2 + 9 * (V 0 0).re : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; rw [hV_eq]; simp
    have hblock : eveLmiBlock ((-9 : ℂ) • V) (outerProd oneV) (ch.gEveHat 0) (ch.hEveHat 0)
        pt.γe (nc.σeSq 0) (ξh 0) (ξg 0) 2 =
        Matrix.fromBlocks (Matrix.fromBlocks ((2 : ℂ) • 1 - (-9 : ℂ) • V) 0 0
          ((2 : ℂ) • 1 - outerProd oneV)) 0 0
          (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rcases i with i | i <;> rcases j with j | j <;>
          fin_cases i <;> fin_cases j <;> simp [eveLmiBlock_def, tildeBlockMat_def, ch, oneV]
      · rcases i with i | i <;> simp [eveLmiBlock_def, ch, oneV, Matrix.mulVec, dotProduct]
      · rcases j with j | j <;> simp [eveLmiBlock_def, ch, oneV, Matrix.vecMul, dotProduct]
      · simp [eveLmiBlock_def, ch, pt, nc, ξh, ξg]; norm_num
    rw [hblock, hJ, hW1]
    have hH2 : (Matrix.fromBlocks (Matrix.fromBlocks
        (Matrix.diagonal fun _ : Fin 1 ↦ ((2 + 9 * (V 0 0).re : ℝ) : ℂ)) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ))).IsHermitian := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rcases i with i | i <;> rcases j with j | j <;>
          fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · rcases i with i | i <;> fin_cases i <;> simp [Matrix.conjTranspose_apply]
      · rcases j with j | j <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · simp
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2 fun x ↦ ?_
    refine RCLike.nonneg_iff.mpr
      ⟨?_, Complex.conj_eq_iff_im.mp (hH2.star_dotProduct_mulVec_comm x x)⟩
    let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Unit) ((Fin 1 ⊕ Fin 1) ⊕ Unit) ℂ :=
      Matrix.fromBlocks (Matrix.fromBlocks
        (Matrix.diagonal fun _ : Fin 1 ↦ ((2 + 9 * (V 0 0).re : ℝ) : ℂ)) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ))
    change 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re
    have hM1 : M *ᵥ x = Sum.elim (Sum.elim (fun _ : Fin 1 ↦ ((2 + 9 * (V 0 0).re : ℝ) : ℂ) *
        x (Sum.inl (Sum.inl 0))) (fun _ : Fin 1 ↦ x (Sum.inl (Sum.inr 0))))
        (fun _ : Unit ↦ (96 : ℂ) * x (Sum.inr ())) := by
      ext (i | ⟨⟩)
      · rcases i with i | i <;> fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hstar_mul : ∀ (r : ℝ) (z : ℂ), (star z * ((r : ℂ) * z)).re = r * ‖z‖ ^ 2 := fun r z ↦ by
      rw [← mul_assoc, mul_comm (star z) (r : ℂ), mul_assoc, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hstar_self : ∀ (z : ℂ), (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hM1, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Complex.add_re, Complex.add_re]
    simp only [Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hstar_mul (2 + 9 * (V 0 0).re), hstar_self,
      show (96 : ℂ) * x (Sum.inr ()) = ((96 : ℝ) : ℂ) * x (Sum.inr ()) from rfl, hstar_mul 96]
    positivity
  have hobjP4_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      objectiveP4 ch nc oneV V = (11 / 10 : ℝ) * (V 0 0).re := by
    rw [objectiveP4_def, hups_one, (hV_val V).1, (hV_val V).2]; dsimp only [nc]; ring
  have hc12_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (hMat (ch.hPU 0)) (outerProd oneV) +
        Matrix.hermTraceInner (gTildeMat (ch.gPU 0) ch.G oneV) V -
        kappaTildeCorr (ch.gPU 0) V nc.σISq * pt.γs = (9 / 10 : ℝ) * (V 0 0).re := by
    have hh0 : hMat (ch.hPU 0) = 0 := by ext i j; simp [hMat_def, ch, outerProd_apply]
    rw [hh0, Matrix.hermTraceInner_zero_left, zero_add, hgtilde_one (ch.gPU 0) rfl,
      (hV_val V).1, show ch.gPU 0 = oneV from rfl, hkap_V]; dsimp only [pt]; ring
  have hc13_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (hMat ch.hSU) (outerProd oneV) +
        Matrix.hermTraceInner (gTildeMat ch.gSU ch.G oneV) V -
        kappaTildeCorr ch.gSU V nc.σISq * pt.γs = (9 / 10 : ℝ) * (V 0 0).re := by
    have hh0 : hMat ch.hSU = 0 := by ext i j; simp [hMat_def, ch, outerProd_apply]
    rw [hh0, Matrix.hermTraceInner_zero_left, zero_add, hgtilde_one ch.gSU rfl,
      (hV_val V).1, show ch.gSU = oneV from rfl, hkap_V]; dsimp only [pt]; ring
  have hc14_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G oneV) V -
        kappaTildeCorr ch.gSU V nc.σISq * pt.γc = (99 / 10 : ℝ) * (V 0 0).re := by
    rw [hgtilde_one ch.gSU rfl, (hV_val V).1, show ch.gSU = oneV from rfl, hkap_V]
    dsimp only [pt]; norm_num; ring
  have hv0_00 : (outerProd v₀ 0 0).re = 2 := by
    simp [v₀, outerProd_apply]
  have hv1_00 : (outerProd v₁ 0 0).re = 4 := by
    simp [v₁, outerProd_apply]; norm_num
  have hP4_v0 : FeasibleP4Corr ch nc pt ξh ξg oneV (outerProd v₀) (fun _ ↦ 2) := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hc15_all (outerProd v₀) (outerProd_posSemidef v₀),
      outerProd_rank_eq_one hv0_ne, outerProd_posSemidef v₀, fun m ↦ ?_⟩
    · fin_cases k; rw [hc12_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC13Corr_def, hc13_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC14Corr_def, hc14_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · obtain rfl : m = 0 := Subsingleton.elim m 0
      rw [hv0_00]; dsimp only [pt]; norm_num
  let α₁ : Fin 3 → ℝ := ![13 / 5, 13 / 5, 193 / 5]
  have hP5_v1 : FeasibleP5Corr ch nc pt ξh ξg oneV (outerProd v₁) (fun _ ↦ 2) α₁ := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hc15_all (outerProd v₁) (outerProd_posSemidef v₁),
      outerProd_rank_eq_one hv1_ne, outerProd_posSemidef v₁, fun m ↦ ?_⟩
    · fin_cases k; dsimp [α₁]; rw [hc12_eq, hv1_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC13BarCorr_def]; dsimp [α₁]; rw [hc13_eq, hv1_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC14BarCorr_def]; dsimp [α₁]; rw [hc14_eq, hv1_00]; dsimp only [nc, pt]; norm_num
    · obtain rfl : m = 0 := Subsingleton.elim m 0
      rw [hv1_00]; dsimp only [pt]; norm_num
  have hc19_v1 : ConstraintC19 oneV 1 (outerProd v₁) := by
    rw [constraintC19_def, one_mul, re_trace_outerProd, re_dotProduct_outerProd_mulVec]
    simp [v₁, oneV, l2NormSq_eq_sum, dotProduct]
  have hP6_v1 : FeasibleP6Corr ch nc pt ξh ξg oneV oneV 1 (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP5_v1.1, hP5_v1.2.1, hP5_v1.2.2.1, hP5_v1.2.2.2.1, hP5_v1.2.2.2.2.2.1,
      hP5_v1.2.2.2.2.2.2, hc19_v1⟩
  have hval_a1 : objectiveP5 ch nc oneV (outerProd v₁) α₁ = 197 / 5 := by
    rw [objectiveP5_def, hups_one, (hV_val _).1, (hV_val _).2, hv1_00, Fin.sum_univ_three]
    dsimp only [nc]
    have ha0 : α₁ 0 = 13 / 5 := rfl
    have ha1 : α₁ 1 = 13 / 5 := rfl
    have ha2 : α₁ 2 = 193 / 5 := rfl
    rw [ha0, ha1, ha2]; linarith
  have hupper : ∀ V α, ConstraintC12BarCorr ch nc pt oneV V α →
      ConstraintC13BarCorr ch nc pt oneV V α → ConstraintC14BarCorr ch nc pt oneV V α →
      ConstraintC18 pt.η V → objectiveP5 ch nc oneV V α ≤ 197 / 5 := by
    intro V α h12 h13 h14 h18
    have h12' := (h12 0).2
    rw [hc12_eq] at h12'
    rw [constraintC13BarCorr_def, hc13_eq] at h13
    rw [constraintC14BarCorr_def, hc14_eq] at h14
    have hV_le : (V 0 0).re ≤ 4 := by
      have h0 := h18 0; dsimp only [pt] at h0; linarith
    have hα0 : α (Fin.castAdd 2 0) ≤ (9 / 10 : ℝ) * (V 0 0).re - 1 := by
      have hnc0 : nc.σpSq 0 = 1 := rfl; have hγs : pt.γs = 1 := rfl
      rw [hnc0, hγs] at h12'; linarith
    have hα1 : α ⟨1, by omega⟩ ≤ (9 / 10 : ℝ) * (V 0 0).re - 1 := by
      have hncs : nc.σsSq = 1 := rfl; have hγs : pt.γs = 1 := rfl
      have h13' := h13.2; rw [hncs, hγs] at h13'; linarith
    have hα2 : α ⟨1 + 1, by omega⟩ ≤ (99 / 10 : ℝ) * (V 0 0).re - 1 := by
      have hncs : nc.σsSq = 1 := rfl; have hγc : pt.γc = 1 := rfl
      have h14' := h14.2; rw [hncs, hγc] at h14'; linarith
    have hsum_eq : ∑ i : Fin 3, α i = α (Fin.castAdd 2 0) + α ⟨1, by omega⟩ + α ⟨1 + 1, by omega⟩ :=
      Fin.sum_univ_three α
    rw [objectiveP5_def, hups_one, (hV_val V).1, (hV_val V).2, hsum_eq]
    have hncI : nc.σISq = 1 / 10 := rfl; rw [hncI]; linarith
  have hoptP5 : IsOptimalP5Corr ch nc pt ξh ξg oneV (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP5_v1, fun V _ α hf ↦ (hupper V α hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.2.2.2).trans_eq
      hval_a1.symm⟩
  have hoptP6 : IsOptimalP6Corr ch nc pt ξh ξg oneV oneV 1 (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP6_v1, fun V _ α hf ↦ (hupper V α hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.2.2.1).trans_eq
      hval_a1.symm⟩
  have hobj_inc : objectiveP4 ch nc oneV (outerProd v₀) <
      objectiveP4 ch nc oneV (outerProd v₁) := by
    rw [hobjP4_eq, hobjP4_eq, hv0_00, hv1_00]; norm_num
  have hpow_inc : totalPowerActive ch.G (reflectionDiag v₀) oneV nc.σISq pt.PSW pt.PDC <
      totalPowerActive ch.G (reflectionDiag v₁) oneV nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add]; linarith
  have hnorm1 : l2NormSq oneV = 1 := by rw [l2NormSq_eq_sum, Fin.sum_univ_one]; simp [oneV]
  exact ⟨ch, nc, pt, ξh, ξg, oneV, v₀, v₁, oneV, fun _ ↦ 2, fun _ ↦ 2, α₁,
    zero_lt_one, zero_lt_one, zero_lt_one, by norm_num [nc], zero_lt_one, zero_lt_one,
    by norm_num [pt], by norm_num [pt], zero_lt_one, zero_lt_one, by decide, zero_lt_one,
    zero_lt_one, hw_ne, hv0_ne, hv1_ne, hnorm1, hP4_v0, hoptP5, hoptP6, hobj_inc, hpow_inc⟩

/-- Non-descent counterexample for literal **P4**/**P5**/**P6** (`N = 1, M = 1, K = 1, Q = 1`, all
parameters strictly positive, `1 < pt.η`): an `IsOptimalP4Paper` point `v₀` stays strictly below
optimal `IsOptimalP5Paper` and `IsOptimalP6Paper` solutions `v₁` in `objectiveP4` and active
power. -/
theorem exists_isOptimalP4P5P6Paper_strictly_increases_power :
    ∃ (ch : ChannelWeights 1 1 1 1) (nc : NoiseVariances 1 1) (pt : PowerThresholds)
      (ξh ξg : Fin 1 → ℝ) (w v₀ v₁ ϑ : Fin 1 → ℂ) (om₀ om₁ : Fin 1 → ℝ) (α₁ : Fin 3 → ℝ),
      0 < nc.σpSq 0 ∧ 0 < nc.σsSq ∧ 0 < nc.σeSq 0 ∧ 0 < nc.σISq ∧
        0 < pt.γs ∧ 0 < pt.γc ∧ 0 < pt.γe ∧ 1 < pt.η ∧ 0 < pt.PSW ∧ 0 < pt.PDC ∧
        0 < pt.L ∧ 0 < ξh 0 ∧ 0 < ξg 0 ∧ w ≠ 0 ∧ v₀ ≠ 0 ∧ v₁ ≠ 0 ∧ l2NormSq ϑ = 1 ∧
        IsOptimalP4Paper ch nc pt ξh ξg w (outerProd v₀) om₀ ∧
        IsOptimalP5Paper ch nc pt ξh ξg w (outerProd v₁) om₁ α₁ ∧
        IsOptimalP6Paper ch nc pt ξh ξg w ϑ 1 (outerProd v₁) om₁ α₁ ∧
        objectiveP4 ch nc w (outerProd v₀) < objectiveP4 ch nc w (outerProd v₁) ∧
        totalPowerActive ch.G (reflectionDiag v₀) w nc.σISq pt.PSW pt.PDC <
          totalPowerActive ch.G (reflectionDiag v₁) w nc.σISq pt.PSW pt.PDC := by
  let oneV : Fin 1 → ℂ := fun _ ↦ 1
  let v₁ : Fin 1 → ℂ := fun _ ↦ 2
  let ch : ChannelWeights 1 1 1 1 :=
    { G := 1, hPU := fun _ ↦ 0, hSU := 0, hEveHat := fun _ ↦ 0,
      gPU := fun _ ↦ oneV, gSU := oneV, gEveHat := fun _ ↦ 0 }
  let nc : NoiseVariances 1 1 := { σpSq := fun _ ↦ 1, σsSq := 1, σeSq := fun _ ↦ 1, σISq := 1 }
  let pt : PowerThresholds :=
    { γs := 1 / 2, γc := 1 / 2, γe := 100, η := 2, PSW := 1, PDC := 1, L := 10 }
  let ξh : Fin 1 → ℝ := fun _ ↦ 1; let ξg : Fin 1 → ℝ := fun _ ↦ 1
  have hw_ne : oneV ≠ 0 := fun h ↦ by simpa [oneV] using congrFun h 0
  have hv1_ne : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 0
  have hdiag1 (V : Matrix (Fin 1) (Fin 1) ℂ) : Matrix.diagonal (Matrix.diag V) = V := by
    ext i j; fin_cases i; fin_cases j; simp
  have hkap_eq (g : Fin 1 → ℂ) (V : Matrix (Fin 1) (Fin 1) ℂ) :
      kappaTildePaper g V nc.σISq = kappaTildeCorr g V nc.σISq := by
    rw [kappaTildePaper_def, kappaTildeCorr_def, hdiag1]
  have hjv_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      jvPaper ch.G oneV V pt.γe nc.σISq = jvCorr ch.G oneV V pt.γe nc.σISq := by
    rw [jvPaper_def, jvCorr_def, hdiag1]
  have hV_val (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (1 : Matrix (Fin 1) (Fin 1) ℂ) V = (V 0 0).re ∧
        (V.trace).re = (V 0 0).re := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.hermTraceInner_def, Matrix.one_mul, Matrix.trace, Fin.sum_univ_one]; rfl
    · rw [Matrix.trace, Fin.sum_univ_one]; rfl
  have hgtilde_one : ∀ g : Fin 1 → ℂ, g = oneV →
      gTildeMat g ch.G oneV = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro g hg; subst hg; ext i j; fin_cases i; fin_cases j
    simp [gTildeMat_def, ch, oneV, outerProd_apply]
  have hups_one : upsilonBarMat ch.G oneV = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [upsilonBarMat_def, ch, oneV]
  have hkap_V (V : Matrix (Fin 1) (Fin 1) ℂ) :
      kappaTildePaper oneV V nc.σISq = (V 0 0).re := by
    rw [hkap_eq, kappaTildeCorr_def]
    simp [oneV, nc, dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
  have hc15_all (V : Matrix (Fin 1) (Fin 1) ℂ) (hpsd : V.PosSemidef) :
      ConstraintC15Paper ch nc pt oneV V ξh ξg (fun _ ↦ 2) := by
    intro q; fin_cases q; rw [vHatMatPaper_def, hjv_eq]
    have hV00_nn : 0 ≤ (V 0 0).re := (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := 0))).1
    have hV00_im : (V 0 0).im = 0 := Complex.conj_eq_iff_im.mp (hpsd.isHermitian.apply 0 0)
    have hV_eq : V = Matrix.diagonal (fun _ ↦ ((V 0 0).re : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; simp [Complex.ext_iff, hV00_im]
    have hjv_V : jvCorr ch.G oneV V pt.γe nc.σISq = (-99 : ℂ) • V := by
      ext i j; fin_cases i; fin_cases j; simp [jvCorr_def, ch, oneV, pt, nc]; ring
    rw [hjv_V]
    have hW1 : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - outerProd oneV) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [oneV, outerProd_apply]; norm_num
    have hJ : ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (-99 : ℂ) • V) =
        Matrix.diagonal (fun _ ↦ ((2 + 99 * (V 0 0).re : ℝ) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; rw [hV_eq]; simp
    have hblock : eveLmiBlock ((-99 : ℂ) • V) (outerProd oneV) (ch.gEveHat 0) (ch.hEveHat 0)
        pt.γe (nc.σeSq 0) (ξh 0) (ξg 0) 2 =
        Matrix.fromBlocks (Matrix.fromBlocks ((2 : ℂ) • 1 - (-99 : ℂ) • V) 0 0
          ((2 : ℂ) • 1 - outerProd oneV)) 0 0
          (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ)) := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rcases i with i | i <;> rcases j with j | j <;>
          fin_cases i <;> fin_cases j <;> simp [eveLmiBlock_def, tildeBlockMat_def, ch, oneV]
      · rcases i with i | i <;> simp [eveLmiBlock_def, ch, oneV, Matrix.mulVec, dotProduct]
      · rcases j with j | j <;> simp [eveLmiBlock_def, ch, oneV, Matrix.vecMul, dotProduct]
      · simp [eveLmiBlock_def, ch, pt, nc, ξh, ξg]; norm_num
    rw [hblock, hJ, hW1]
    have hH2 : (Matrix.fromBlocks (Matrix.fromBlocks
        (Matrix.diagonal fun _ : Fin 1 ↦ ((2 + 99 * (V 0 0).re : ℝ) : ℂ)) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ))).IsHermitian := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · rcases i with i | i <;> rcases j with j | j <;>
          fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · rcases i with i | i <;> fin_cases i <;> simp [Matrix.conjTranspose_apply]
      · rcases j with j | j <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
      · simp
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2 fun x ↦ ?_
    refine RCLike.nonneg_iff.mpr
      ⟨?_, Complex.conj_eq_iff_im.mp (hH2.star_dotProduct_mulVec_comm x x)⟩
    let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ Unit) ((Fin 1 ⊕ Fin 1) ⊕ Unit) ℂ :=
      Matrix.fromBlocks (Matrix.fromBlocks
        (Matrix.diagonal fun _ : Fin 1 ↦ ((2 + 99 * (V 0 0).re : ℝ) : ℂ)) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0
        (Matrix.diagonal fun _ : Unit ↦ ((96 : ℝ) : ℂ))
    change 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re
    have hM1 : M *ᵥ x = Sum.elim (Sum.elim (fun _ : Fin 1 ↦ ((2 + 99 * (V 0 0).re : ℝ) : ℂ) *
        x (Sum.inl (Sum.inl 0))) (fun _ : Fin 1 ↦ x (Sum.inl (Sum.inr 0))))
        (fun _ : Unit ↦ (96 : ℂ) * x (Sum.inr ())) := by
      ext (i | ⟨⟩)
      · rcases i with i | i <;> fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hstar_mul : ∀ (r : ℝ) (z : ℂ), (star z * ((r : ℂ) * z)).re = r * ‖z‖ ^ 2 := fun r z ↦ by
      rw [← mul_assoc, mul_comm (star z) (r : ℂ), mul_assoc, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hstar_self : ∀ (z : ℂ), (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hM1, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one,
      Fin.sum_univ_one, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Complex.add_re, Complex.add_re]
    simp only [Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hstar_mul (2 + 99 * (V 0 0).re), hstar_self,
      show (96 : ℂ) * x (Sum.inr ()) = ((96 : ℝ) : ℂ) * x (Sum.inr ()) from rfl, hstar_mul 96]
    positivity
  have hobjP4_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      objectiveP4 ch nc oneV V = 2 * (V 0 0).re := by
    rw [objectiveP4_def, hups_one, (hV_val V).1, (hV_val V).2]; dsimp only [nc]; ring
  have hc12_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (hMat (ch.hPU 0)) (outerProd oneV) +
        Matrix.hermTraceInner (gTildeMat (ch.gPU 0) ch.G oneV) V -
        kappaTildePaper (ch.gPU 0) V nc.σISq * pt.γs = (1 / 2 : ℝ) * (V 0 0).re := by
    have hh0 : hMat (ch.hPU 0) = 0 := by ext i j; simp [hMat_def, ch, outerProd_apply]
    rw [hh0, Matrix.hermTraceInner_zero_left, zero_add, hgtilde_one (ch.gPU 0) rfl,
      (hV_val V).1, show ch.gPU 0 = oneV from rfl, hkap_V]; dsimp only [pt]; ring
  have hc13_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix.hermTraceInner (hMat ch.hSU) (outerProd oneV) +
        Matrix.hermTraceInner (gTildeMat ch.gSU ch.G oneV) V -
        kappaTildePaper ch.gSU V nc.σISq * pt.γs = (1 / 2 : ℝ) * (V 0 0).re := by
    have hh0 : hMat ch.hSU = 0 := by ext i j; simp [hMat_def, ch, outerProd_apply]
    rw [hh0, Matrix.hermTraceInner_zero_left, zero_add, hgtilde_one ch.gSU rfl,
      (hV_val V).1, show ch.gSU = oneV from rfl, hkap_V]; dsimp only [pt]; ring
  have hc14_eq (V : Matrix (Fin 1) (Fin 1) ℂ) :
      (pt.L : ℝ) * Matrix.hermTraceInner (gTildeMat ch.gSU ch.G oneV) V -
        kappaTildePaper ch.gSU V nc.σISq * pt.γc = (19 / 2 : ℝ) * (V 0 0).re := by
    rw [hgtilde_one ch.gSU rfl, (hV_val V).1, show ch.gSU = oneV from rfl, hkap_V]
    dsimp only [pt]; norm_num; ring
  have hv0_00 : (outerProd oneV 0 0).re = 1 := by simp [oneV, outerProd_apply]
  have hv1_00 : (outerProd v₁ 0 0).re = 4 := by simp [v₁, outerProd_apply]; norm_num
  have hP4_v0 : FeasibleP4Paper ch nc pt ξh ξg oneV (outerProd oneV) (fun _ ↦ 2) := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hc15_all (outerProd oneV) (outerProd_posSemidef oneV),
      outerProd_rank_eq_one hw_ne, outerProd_posSemidef oneV, fun m ↦ ?_⟩
    · fin_cases k; rw [hc12_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC13Paper_def, hc13_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC14Paper_def, hc14_eq, hv0_00]; dsimp only [nc, pt]; norm_num
    · obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv0_00]; dsimp only [pt]; norm_num
  have hoptP4 : IsOptimalP4Paper ch nc pt ξh ξg oneV (outerProd oneV) (fun _ ↦ 2) := by
    refine ⟨hP4_v0, fun V om hf ↦ ?_⟩
    have h12 := hf.1 0; rw [hc12_eq] at h12
    have hV1 : 1 ≤ (V 0 0).re := by
      have hnc0 : nc.σpSq 0 = 1 := rfl; have hγs : pt.γs = 1 / 2 := rfl
      rw [hnc0, hγs] at h12; linarith
    rw [hobjP4_eq, hobjP4_eq, hv0_00]; linarith
  let α₁ : Fin 3 → ℝ := ![3 / 2, 3 / 2, 75 / 2]
  have hP5_v1 : FeasibleP5Paper ch nc pt ξh ξg oneV (outerProd v₁) (fun _ ↦ 2) α₁ := by
    refine ⟨fun k ↦ ?_, ?_, ?_, hc15_all (outerProd v₁) (outerProd_posSemidef v₁),
      outerProd_rank_eq_one hv1_ne, outerProd_posSemidef v₁, fun m ↦ ?_⟩
    · fin_cases k; dsimp [α₁]; rw [hc12_eq, hv1_00]; dsimp only [nc, pt]; norm_num
    · rw [constraintC13BarPaper_def]; dsimp [α₁]; rw [hc13_eq, hv1_00]
      dsimp only [nc, pt]; norm_num
    · rw [constraintC14BarPaper_def]; dsimp [α₁]; rw [hc14_eq, hv1_00]
      dsimp only [nc, pt]; norm_num
    · obtain rfl : m = 0 := Subsingleton.elim m 0; rw [hv1_00]; dsimp only [pt]; norm_num
  have hc19_v1 : ConstraintC19 oneV 1 (outerProd v₁) := by
    rw [constraintC19_def, one_mul, re_trace_outerProd, re_dotProduct_outerProd_mulVec]
    simp [v₁, oneV, l2NormSq_eq_sum, dotProduct]
  have hP6_v1 : FeasibleP6Paper ch nc pt ξh ξg oneV oneV 1 (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP5_v1.1, hP5_v1.2.1, hP5_v1.2.2.1, hP5_v1.2.2.2.1, hP5_v1.2.2.2.2.2.1,
      hP5_v1.2.2.2.2.2.2, hc19_v1⟩
  have hval_a1 : objectiveP5 ch nc oneV (outerProd v₁) α₁ = 65 / 2 := by
    rw [objectiveP5_def, hups_one, (hV_val _).1, (hV_val _).2, hv1_00, Fin.sum_univ_three]
    dsimp only [nc]
    have ha0 : α₁ 0 = 3 / 2 := rfl; have ha1 : α₁ 1 = 3 / 2 := rfl
    have ha2 : α₁ 2 = 75 / 2 := rfl
    rw [ha0, ha1, ha2]; linarith
  have hupper : ∀ V α, ConstraintC12BarPaper ch nc pt oneV V α →
      ConstraintC13BarPaper ch nc pt oneV V α → ConstraintC14BarPaper ch nc pt oneV V α →
      ConstraintC18 pt.η V → objectiveP5 ch nc oneV V α ≤ 65 / 2 := by
    intro V α h12 h13 h14 h18
    have h12' := h12 0; rw [hc12_eq] at h12'
    rw [constraintC13BarPaper_def, hc13_eq] at h13
    rw [constraintC14BarPaper_def, hc14_eq] at h14
    have hV_le : (V 0 0).re ≤ 4 := by have h0 := h18 0; dsimp only [pt] at h0; linarith
    have hα0 : α (Fin.castAdd 2 0) ≤ (1 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
      have hnc0 : nc.σpSq 0 = 1 := rfl; have hγs : pt.γs = 1 / 2 := rfl
      rw [hnc0, hγs] at h12'; linarith
    have hα1 : α ⟨1, by omega⟩ ≤ (1 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
      have hncs : nc.σsSq = 1 := rfl; have hγs : pt.γs = 1 / 2 := rfl
      rw [hncs, hγs] at h13; linarith
    have hα2 : α ⟨1 + 1, by omega⟩ ≤ (19 / 2 : ℝ) * (V 0 0).re - 1 / 2 := by
      have hncs : nc.σsSq = 1 := rfl; have hγc : pt.γc = 1 / 2 := rfl
      rw [hncs, hγc] at h14; linarith
    have hsum_eq : ∑ i : Fin 3, α i = α (Fin.castAdd 2 0) + α ⟨1, by omega⟩ + α ⟨1 + 1, by omega⟩ :=
      Fin.sum_univ_three α
    rw [objectiveP5_def, hups_one, (hV_val V).1, (hV_val V).2, hsum_eq]
    have hncI : nc.σISq = 1 := rfl; rw [hncI]; linarith
  have hoptP5 : IsOptimalP5Paper ch nc pt ξh ξg oneV (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP5_v1, fun V _ α hf ↦ (hupper V α hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.2.2.2).trans_eq
      hval_a1.symm⟩
  have hoptP6 : IsOptimalP6Paper ch nc pt ξh ξg oneV oneV 1 (outerProd v₁) (fun _ ↦ 2) α₁ :=
    ⟨hP6_v1, fun V _ α hf ↦ (hupper V α hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.2.2.1).trans_eq
      hval_a1.symm⟩
  have hobj_inc : objectiveP4 ch nc oneV (outerProd oneV) <
      objectiveP4 ch nc oneV (outerProd v₁) := by
    rw [hobjP4_eq, hobjP4_eq, hv0_00, hv1_00]; norm_num
  have hpow_inc : totalPowerActive ch.G (reflectionDiag oneV) oneV nc.σISq pt.PSW pt.PDC <
      totalPowerActive ch.G (reflectionDiag v₁) oneV nc.σISq pt.PSW pt.PDC := by
    rw [totalPowerActive_eq_objectiveP4_add, totalPowerActive_eq_objectiveP4_add]; linarith
  have hnorm1 : l2NormSq oneV = 1 := by rw [l2NormSq_eq_sum, Fin.sum_univ_one]; simp [oneV]
  exact ⟨ch, nc, pt, ξh, ξg, oneV, oneV, v₁, oneV, fun _ ↦ 2, fun _ ↦ 2, α₁,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num [pt], by norm_num [pt],
    by norm_num [pt], by norm_num [pt], zero_lt_one, zero_lt_one, by decide, zero_lt_one,
    zero_lt_one, hw_ne, hw_ne, hv1_ne, hnorm1, hoptP4, hoptP5, hoptP6, hobj_inc, hpow_inc⟩

end Papers.arxiv_2304_02398
