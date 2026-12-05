module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_12235.SmallGainLyapunov

/-!
# Convergence Analysis of Distributed Conjugate Gradient (`DC-Grad`)

Repaired agreement and stationarity (Theorem 1 in Frobenius norm, spectral norm, per-agent
coordinates, and constant-step form), objective-value convergence (Theorem 2), subsequential and
unique-minimizer iterate convergence, exact characterization of `s`-consensus violation, and a
concrete multi-agent intended-domain witness on a non-complete 3-node path graph in `ℝ²`.

## Main declarations

* **Agreement and stationarity**: `dcGradIter_agreement_frobenius`,
  `dcGradIter_agreement_spectralNorm`, `dcGradIter_agreement_perAgent`, and
  `dcGradIter_agreement_constStep`.
* **Objective and iterate convergence**: `dcGradIter_bounded_rowMeanVec`,
  `dcGradIter_objective_convergence`, `gradient_globalObj_eq_zero_of_isMinOn`,
  `dcGradIter_exists_subseq_minimizer`, `dcGradIter_tendsto_unique_minimizer`,
  `dcGradIter_tendsto_consensusViolation_s_zero_iff`, and `eq_of_isMinOn_strictConvexOn`.
* **Intended-domain witness**: `pathGraph3` and `dcGradIter_non_vacuity_witness`.

## Source correspondence

* `sections/convergence_analysis.tex` (`arXiv:2309.12235v1`):
  Theorem `\label{thm:agreement}`, criticality relation
  `\label{eq:mean_gradient_direction_simplified}`, and Theorem `\label{thm:convergence}`.
* `sections/appendix.tex` (`arXiv:2309.12235v1`): Appendix B and Appendix C.

## Formalization Notes

* In `convergence_analysis.tex`, `‖s̃^{(k)}‖ → 0` fails when
  local gradients at the global optimum are nonzero and heterogeneous; `(st k).s` instead converges
  to `-((1 - b)⁻¹ • gradMatrix f (replicateRowVec N xStar))`, so `‖consensusViolation (st k).s‖ → 0`
  iff `∀ i, gradient (f i) xStar = 0` (`dcGradIter_tendsto_consensusViolation_s_zero_iff`).
* Matrix convergence limits are proved in Frobenius norm and transferred to `Matrix.spectralNorm`
  via `Matrix.spectralNorm_le_frobenius_norm`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_12235

/-! ### 1. Repaired Theorem 1: Agreement and Stationarity -/

section AgreementTheorem
variable {N n : ℕ}

private lemma tendsto_spectralNorm_zero_of_frobenius {M : ℕ → Matrix (Fin N) (Fin n) ℝ}
    (hM : Filter.Tendsto (fun k ↦ ‖M k‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (M k)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun k ↦ Matrix.spectralNorm_nonneg (M k))
    (fun k ↦ Matrix.spectralNorm_le_frobenius_norm (M k)) hM

/-- **Repaired Agreement and Stationarity Theorem (Frobenius Norm)**: under a mixing matrix `W`,
`L`-smooth local objectives with a global minimizer `xStar`, and `IsAdmissibleStep`, the consensus
violations of `x` and `z`, the mean primal step `rowMean (diag α * z)`, the mean momentum term
`rowMean (diag β * s)`, the mean directions `rowMean z` and `rowMean s`, the mean stacked gradient
`rowMean (gradMatrix f x)`, the direction increments `s_{k+1} - s_k`, and the global gradient
`gradient (globalObj f) (rowMeanVec x)` all converge to `0`. -/
theorem dcGradIter_agreement_frobenius [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).x‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).z‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (Matrix.diagonal (β k) * (st k).s)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (st k).z‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (st k).s‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (gradMatrix f (st k).x)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖(st (k + 1)).s - (st k).s‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ gradient (globalObj f) (rowMeanVec (st k).x))
      Filter.atTop (nhds 0) := by
  dsimp only; set st := dcGradIter f W α β X₀
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨hD_bdd, hX_bdd, hZ_bdd, hDs_bdd, _⟩ :=
    dcGradIter_l2PartialNorm_bdd hW hsmooth hmin α β X₀ hadm
  rcases hadm with ⟨hb0, _, hβ, hα_bar_min, hα_max, hα_bd, hmean_lo, _, _, _⟩
  have htD := tendsto_zero_of_l2PartialNorm_bdd (fun _ ↦ norm_nonneg _) hD_bdd
  have htX := tendsto_zero_of_l2PartialNorm_bdd (fun _ ↦ norm_nonneg _) hX_bdd
  have htZ := tendsto_zero_of_l2PartialNorm_bdd (fun _ ↦ norm_nonneg _) hZ_bdd
  have htDs := tendsto_zero_of_l2PartialNorm_bdd (fun _ ↦ norm_nonneg _) hDs_bdd
  have htMeanZ : Filter.Tendsto (fun k ↦ ‖rowMean (st k).z‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ α_bar_min⁻¹ * ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖ +
          (α_max / α_bar_min) * ‖consensusViolation (st k).z‖) Filter.atTop (nhds 0) by
        simpa using (htD.const_mul α_bar_min⁻¹).add (htZ.const_mul (α_max / α_bar_min)))
    have hrev := frobenius_norm_rowMean_diagonal_mul_ge (α k) (st k).z
    rw [abs_of_pos (lt_of_lt_of_le hα_bar_min (hmean_lo k))] at hrev
    have hdv := frobenius_norm_diagViolation_mul_le hα_max (hα_bd k) (consensusViolation (st k).z)
    have hmul := mul_le_mul_of_nonneg_left
      (show α_bar_min * ‖rowMean (st k).z‖ ≤
          ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖ + α_max * ‖consensusViolation (st k).z‖ by
        linarith [mul_le_mul_of_nonneg_right (hmean_lo k) (norm_nonneg (rowMean (st k).z))])
      (inv_nonneg.mpr hα_bar_min.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα_bar_min.ne', one_mul] at hmul
    linarith [show α_bar_min⁻¹ * (‖rowMean (Matrix.diagonal (α k) * (st k).z)‖ +
        α_max * ‖consensusViolation (st k).z‖) =
      α_bar_min⁻¹ * ‖rowMean (Matrix.diagonal (α k) * (st k).z)‖ +
        (α_max / α_bar_min) * ‖consensusViolation (st k).z‖ by ring]
  have htMeanS : Filter.Tendsto (fun k ↦ ‖rowMean (st k).s‖) Filter.atTop (nhds 0) :=
    htMeanZ.congr fun k ↦ by rw [rowMean_dcGradIter_z_eq_s hW.2.1]
  have htBetaS : Filter.Tendsto (fun k ↦ ‖rowMean (Matrix.diagonal (β k) * (st k).s)‖)
      Filter.atTop (nhds 0) := by
    have hcongr : ∀ k, ‖rowMean (Matrix.diagonal (β k) * (st k).s)‖ = b * ‖rowMean (st k).s‖ :=
      fun k ↦ by
        rw [show β k = fun _ ↦ b from funext (hβ k), diagonal_const_mul, rowMean_smul, norm_smul,
          Real.norm_of_nonneg hb0]
    simpa [hcongr] using htMeanS.const_mul b
  have htMeanG : Filter.Tendsto (fun k ↦ ‖rowMean (gradMatrix f (st k).x)‖)
      Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ ‖rowMean (st (k + 1)).s‖ + b * ‖rowMean (st k).s‖)
          Filter.atTop (nhds 0) by
        simpa using ((Filter.tendsto_add_atTop_iff_nat 1).mpr htMeanS).add (htMeanS.const_mul b))
    have hs := rowMean_dcGradIter_succ_s f W α β X₀ k; dsimp only at hs
    rw [show β k = fun _ ↦ b from funext (hβ k), diagonal_const_mul, rowMean_smul] at hs
    rw [show rowMean (gradMatrix f (st (k + 1)).x) =
        -rowMean (st (k + 1)).s + b • rowMean (st k).s by
      calc rowMean (gradMatrix f (st (k + 1)).x)
          = -rowMean (st (k + 1)).s + (rowMean (st (k + 1)).s +
              rowMean (gradMatrix f (st (k + 1)).x)) := by abel
        _ = -rowMean (st (k + 1)).s + b • rowMean (st k).s := by rw [hs]; abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hb0])
  have htGrad : Filter.Tendsto (fun k ↦ gradient (globalObj f) (rowMeanVec (st k).x))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ (Real.sqrt N)⁻¹ *
          (‖rowMean (gradMatrix f (st k).x)‖ + L * ‖consensusViolation (st k).x‖))
          Filter.atTop (nhds 0) by
        simpa using (htMeanG.add (htX.const_mul L)).const_mul (Real.sqrt N)⁻¹)
    have hnorm : Real.sqrt N * ‖gradient (globalObj f) (rowMeanVec (st k).x)‖ ≤
        ‖rowMean (gradMatrix f (st k).x)‖ + L * ‖consensusViolation (st k).x‖ := by
      rw [← frobenius_norm_replicateRowVec,
        show replicateRowVec N (gradient (globalObj f) (rowMeanVec (st k).x)) =
          rowMean (gradMatrix f (rowMean (st k).x)) by
          rw [rowMean_eq_replicateRowVec_rowMeanVec, rowMean_eq_replicateRowVec_rowMeanVec (st k).x,
            rowMeanVec_gradMatrix_replicateRowVec (fun i ↦ (hsmooth i).2.1)],
        show rowMean (gradMatrix f (rowMean (st k).x)) = rowMean (gradMatrix f (st k).x) +
          rowMean (gradMatrix f (rowMean (st k).x) - gradMatrix f (st k).x) by
          rw [rowMean_sub, add_sub_cancel]]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((frobenius_norm_rowMean_le _).trans
        ((frobenius_norm_gradMatrix_sub_le hL.le (fun i ↦ (hsmooth i).2.2) _ _).trans_eq
          (by rw [show rowMean (st k).x - (st k).x = -consensusViolation (st k).x by
            rw [consensusViolation_def]; abel, norm_neg]))))
    have hmul := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hsqrtN.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsqrtN.ne', one_mul] at hmul
  exact ⟨htX, htZ, htD, htBetaS, htMeanZ, htMeanS, htMeanG, htDs, htGrad⟩

/-- **Repaired Agreement and Stationarity Theorem (Spectral Norm)**: every matrix-norm convergence
statement in `dcGradIter_agreement_frobenius` holds in `Matrix.spectralNorm`. -/
theorem dcGradIter_agreement_spectralNorm [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).z))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (Matrix.diagonal (α k) * (st k).z)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (Matrix.diagonal (β k) * (st k).s)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (st k).z)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (st k).s)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix f (st k).x)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ Matrix.spectralNorm ((st (k + 1)).s - (st k).s))
      Filter.atTop (nhds 0) := by
  dsimp only
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    dcGradIter_agreement_frobenius hW hsmooth hmin α β X₀ hadm
  exact ⟨tendsto_spectralNorm_zero_of_frobenius h1, tendsto_spectralNorm_zero_of_frobenius h2,
    tendsto_spectralNorm_zero_of_frobenius h3, tendsto_spectralNorm_zero_of_frobenius h4,
    tendsto_spectralNorm_zero_of_frobenius h5, tendsto_spectralNorm_zero_of_frobenius h6,
    tendsto_spectralNorm_zero_of_frobenius h7, tendsto_spectralNorm_zero_of_frobenius h8⟩

private lemma norm_rowVec_le_frobenius (B : Matrix (Fin N) (Fin n) ℝ) (i : Fin N) :
    ‖rowVec B i‖ ≤ ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_rowVec_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖rowVec B j‖) (Finset.mem_univ i)

/-- **Per-Agent Consensus in `EuclideanSpace ℝ (Fin n)`**: under `IsAdmissibleStep`, every agent
`i` satisfies `rowVec (st k).x i - rowMeanVec (st k).x → 0` and `rowVec (st k).z i → 0`, while
`rowMeanVec (st k).s → 0` and `rowMeanVec (gradMatrix f (st k).x) → 0`. -/
theorem dcGradIter_agreement_perAgent [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    (∀ i : Fin N, Filter.Tendsto (fun k ↦ rowVec (st k).x i - rowMeanVec (st k).x)
      Filter.atTop (nhds 0)) ∧
    (∀ i : Fin N, Filter.Tendsto (fun k ↦ rowVec (st k).z i) Filter.atTop (nhds 0)) ∧
    Filter.Tendsto (fun k ↦ rowMeanVec (st k).s) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ rowMeanVec (gradMatrix f (st k).x)) Filter.atTop (nhds 0) := by
  dsimp only; set st := dcGradIter f W α β X₀
  obtain ⟨hX, hZ, _, _, hMZ, hMS, hMG, _, _⟩ :=
    dcGradIter_agreement_frobenius hW hsmooth hmin α β X₀ hadm
  have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hvec_of_mean : ∀ {M : ℕ → Matrix (Fin N) (Fin n) ℝ},
      Filter.Tendsto (fun k ↦ ‖rowMean (M k)‖) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun k ↦ rowMeanVec (M k)) Filter.atTop (nhds 0) := fun {M} hM ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : ∀ k, ‖rowMeanVec (M k)‖ = (Real.sqrt N)⁻¹ * ‖rowMean (M k)‖ := fun k ↦ by
      rw [rowMean_eq_replicateRowVec_rowMeanVec, frobenius_norm_replicateRowVec, ← mul_assoc,
        inv_mul_cancel₀ hsqrtN.ne', one_mul]
    simpa [heq] using hM.const_mul (Real.sqrt N)⁻¹
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, hvec_of_mean hMS, hvec_of_mean hMG⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hX
    rw [show rowVec (st k).x i - rowMeanVec (st k).x = rowVec (consensusViolation (st k).x) i by
      rw [consensusViolation_def, rowVec_sub, rowVec_rowMean]]
    exact norm_rowVec_le_frobenius _ i
  · have hcv : Filter.Tendsto (fun k ↦ rowVec (consensusViolation (st k).z) i)
        Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_rowVec_le_frobenius _ i) hZ)
    have heq : ∀ k, rowVec (st k).z i =
        rowVec (consensusViolation (st k).z) i + rowMeanVec (st k).z := fun k ↦ by
      rw [← rowVec_rowMean (st k).z i, ← rowVec_add, consensusViolation_add_rowMean]
    simpa [heq] using hcv.add (hvec_of_mean hMZ)

/-- **Agreement Corollary for Time-Invariant Uncoordinated Step-Sizes**: when `α k i = α₀ i` is
constant across iterations with `∀ i, 0 < α₀ i`, the spatial mean `diagMean α₀` is constant, so
the leading Lyapunov term reduces to `-(1 - b) / diagMean α₀` for any `b ∈ [0, 1)`. -/
theorem dcGradIter_agreement_constStep [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) {α₀ : Fin N → ℝ} (hα₀ : ∀ i, 0 < α₀ i)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hsg : smallGainLoop (Matrix.spectralNorm (W - avgMatrix N)) L b
      (Finset.univ.sup' Finset.univ_nonempty α₀)
      (Finset.univ.sup' Finset.univ_nonempty α₀ / diagMean α₀) < 1)
    (hlyap : lyapunovQuadCoeff (Matrix.spectralNorm (W - avgMatrix N)) L b
      (diagMean α₀) (diagMean α₀) (Finset.univ.sup' Finset.univ_nonempty α₀) < 0) :
    let st := dcGradIter f W (fun _ ↦ α₀) (fun _ _ ↦ b) X₀
    Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).x‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).z‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖rowMean (gradMatrix f (st k).x)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ gradient (globalObj f) (rowMeanVec (st k).x))
      Filter.atTop (nhds 0) := by
  dsimp only
  have hadm : IsAdmissibleStep W L (fun _ ↦ α₀) (fun _ _ ↦ b) b (diagMean α₀) (diagMean α₀)
      (Finset.univ.sup' Finset.univ_nonempty α₀) :=
    ⟨hb0, hb1, fun _ _ ↦ rfl, diagMean_pos_of_pos hα₀,
      (hα₀ ⟨0, NeZero.pos N⟩).le.trans (Finset.le_sup' α₀ (Finset.mem_univ ⟨0, NeZero.pos N⟩)),
      fun _ i ↦ ⟨(hα₀ i).le, Finset.le_sup' α₀ (Finset.mem_univ i)⟩,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, hsg, hlyap⟩
  obtain ⟨h1, h2, _, _, _, _, h7, _, h9⟩ :=
    dcGradIter_agreement_frobenius hW hsmooth hmin (fun _ ↦ α₀) (fun _ _ ↦ b) X₀ hadm
  exact ⟨h1, h2, h7, h9⟩

end AgreementTheorem

/-! ### 2. Repaired Theorem 2: Objective Convergence, Criticality, and Iterate Convergence -/

section ObjectiveAndIterateConvergence
variable {N n : ℕ}

private lemma tendsto_matrix_frobenius_iff_tendsto_zero {M : ℕ → Matrix (Fin N) (Fin n) ℝ}
    {L : Matrix (Fin N) (Fin n) ℝ} :
    Filter.Tendsto (fun k ↦ ‖M k - L‖) Filter.atTop (nhds 0) →
      Filter.Tendsto M Filter.atTop (nhds L) := by
  intro hnorm
  change Filter.Tendsto (fun k i j ↦ M k i j) Filter.atTop (nhds (fun i j ↦ L i j))
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm
  simpa [Matrix.sub_apply] using Matrix.norm_apply_le_frobenius_norm (M k - L) i j

/-- **Boundedness of Mean and Local Iterates**: under coercivity of every `f i` and
`IsAdmissibleStep`, the mean iterate `rowMeanVec (st k).x` and the full iterate matrix `(st k).x`
remain uniformly norm-bounded. -/
theorem dcGradIter_bounded_rowMeanVec [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hsmooth : ∀ i, IsLSmooth L (f i)) (hcoercive : ∀ i, IsCoercive (f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (globalObj f) Set.univ xStar)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    ∃ R ≥ 0, (∀ k, ‖rowMeanVec (st k).x‖ ≤ R) ∧ (∀ k, ‖(st k).x‖ ≤ R) := by
  dsimp only; set st := dcGradIter f W α β X₀
  obtain ⟨_, ⟨M_X, hX_bdd⟩, _, _, ⟨C, hC⟩⟩ :=
    dcGradIter_l2PartialNorm_bdd hW hsmooth hmin α β X₀ hadm
  have hC_vec : ∀ k, globalObj f (rowMeanVec (st k).x) ≤ C := fun k ↦ by
    rw [← aggObj_replicateRowVec, ← rowMean_eq_replicateRowVec_rowMeanVec]; exact hC k
  obtain ⟨R₀, hR₀⟩ := (isCoercive_globalObj hcoercive).exists_norm_le_of_le hC_vec
  have hM_X_nn : 0 ≤ M_X := le_trans (l2PartialNorm_nonneg _ 0) (hX_bdd 0)
  have huX_le : ∀ k, ‖consensusViolation (st k).x‖ ≤ M_X := fun k ↦ by
    have hsq : ‖consensusViolation (st k).x‖ ^ 2 ≤
        (l2PartialNorm (fun j ↦ ‖consensusViolation (st j).x‖) k) ^ 2 := by
      rw [l2PartialNorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖consensusViolation (st j).x‖)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact ((sq_le_sq₀ (norm_nonneg _) (l2PartialNorm_nonneg _ _)).mp hsq).trans (hX_bdd k)
  set R₁ := max R₀ 0; have hR₁ : 0 ≤ R₁ := le_max_right R₀ 0
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt N := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1
  refine ⟨Real.sqrt N * R₁ + M_X, by positivity, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h1 : ‖rowMeanVec (st k).x‖ ≤ R₁ := (hR₀ k).trans (le_max_left R₀ 0); nlinarith
  · calc
      ‖(st k).x‖ = ‖rowMean (st k).x + consensusViolation (st k).x‖ := by
        rw [rowMean_add_consensusViolation]
      _ ≤ ‖rowMean (st k).x‖ + ‖consensusViolation (st k).x‖ := norm_add_le _ _
      _ = Real.sqrt N * ‖rowMeanVec (st k).x‖ + ‖consensusViolation (st k).x‖ := by
        rw [rowMean_eq_replicateRowVec_rowMeanVec, frobenius_norm_replicateRowVec]
      _ ≤ Real.sqrt N * R₁ + M_X := add_le_add
        (mul_le_mul_of_nonneg_left ((hR₀ k).trans (le_max_left R₀ 0)) (Real.sqrt_nonneg _))
        (huX_le k)

/-- **Repaired Theorem 2 (Objective-Value Convergence)**: under convexity, `L`-smoothness, and
coercivity of every local objective `f i`, a global minimizer `xStar`, a mixing matrix `W`, and
`IsAdmissibleStep`, the objective values at both the mean iterate and the local iterates converge
to the optimal value `globalObj f xStar`. -/
theorem dcGradIter_objective_convergence [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hsmooth : ∀ i, IsLSmooth L (f i))
    (hcoercive : ∀ i, IsCoercive (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    Filter.Tendsto (fun k ↦ aggObj f (rowMean (st k).x)) Filter.atTop (nhds (globalObj f xStar)) ∧
    Filter.Tendsto (fun k ↦ globalObj f (rowMeanVec (st k).x)) Filter.atTop
      (nhds (globalObj f xStar)) ∧
    Filter.Tendsto (fun k ↦ aggObj f (st k).x) Filter.atTop (nhds (globalObj f xStar)) := by
  dsimp only; set st := dcGradIter f W α β X₀; set XStar := replicateRowVec N xStar
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  obtain ⟨htX, _, _, _, _, _, htMG, _, _⟩ :=
    dcGradIter_agreement_frobenius hW hsmooth hmin α β X₀ hadm
  obtain ⟨R, _, _, hRx⟩ := dcGradIter_bounded_rowMeanVec hW hsmooth hcoercive hmin α β X₀ hadm
  have hRmean : ∀ k, ‖rowMean (st k).x‖ ≤ R := fun k ↦
    (frobenius_norm_rowMean_le (st k).x).trans (hRx k)
  set B_x := R + ‖XStar‖
  have ht_mean_sub : Filter.Tendsto (fun k ↦ aggObj f (rowMean (st k).x) - globalObj f xStar)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ sub_nonneg.mpr ?_) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ (N : ℝ)⁻¹ * B_x *
          (‖rowMean (gradMatrix f (st k).x)‖ + L * ‖consensusViolation (st k).x‖))
          Filter.atTop (nhds 0) by
        simpa using (htMG.add (htX.const_mul L)).const_mul ((N : ℝ)⁻¹ * B_x))
    · rw [rowMean_eq_replicateRowVec_rowMeanVec, aggObj_replicateRowVec]
      exact hmin (Set.mem_univ _)
    · rw [← aggObj_replicateRowVec (N := N) f xStar]
      have hconv_bd := aggObj_sub_le_trace hconv (fun i ↦ (hsmooth i).2.1)
        (rowMean (st k).x) XStar
      have hdiff_rm : rowMean (st k).x - XStar = rowMean ((st k).x - XStar) := by
        rw [rowMean_sub, rowMean_replicateRowVec]
      have htr : ((gradMatrix f (rowMean (st k).x))ᵀ * (rowMean (st k).x - XStar)).trace ≤
          (‖rowMean (gradMatrix f (st k).x)‖ + L * ‖consensusViolation (st k).x‖) * B_x := by
        conv_lhs => rw [show gradMatrix f (rowMean (st k).x) = gradMatrix f (st k).x +
          (gradMatrix f (rowMean (st k).x) - gradMatrix f (st k).x) by abel,
          Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
        rw [hdiff_rm, trace_transpose_mul_rowMean (gradMatrix f (st k).x) ((st k).x - XStar),
          ← hdiff_rm]
        have h1 := (le_abs_self _).trans (abs_trace_transpose_mul_le
          (rowMean (gradMatrix f (st k).x)) (rowMean (st k).x - XStar))
        have h2 := trace_grad_diff_le hsmooth (st k).x (rowMean (st k).x - XStar) hL.le
        have hnorm_d : ‖rowMean (st k).x - XStar‖ ≤ B_x :=
          (norm_sub_le _ _).trans (add_le_add (hRmean k) le_rfl)
        have hmul := mul_le_mul_of_nonneg_left hnorm_d
          (add_nonneg (norm_nonneg (rowMean (gradMatrix f (st k).x)))
            (mul_nonneg hL.le (norm_nonneg (consensusViolation (st k).x))))
        linarith
      have hmul := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hN.le)
      linarith [show (N : ℝ)⁻¹ * ((‖rowMean (gradMatrix f (st k).x)‖ +
          L * ‖consensusViolation (st k).x‖) * B_x) =
          (N : ℝ)⁻¹ * B_x * (‖rowMean (gradMatrix f (st k).x)‖ +
          L * ‖consensusViolation (st k).x‖) by ring]
  have ht_mean : Filter.Tendsto (fun k ↦ aggObj f (rowMean (st k).x))
      Filter.atTop (nhds (globalObj f xStar)) := by
    simpa [sub_add_cancel] using ht_mean_sub.add_const (globalObj f xStar)
  have ht_vec : Filter.Tendsto (fun k ↦ globalObj f (rowMeanVec (st k).x))
      Filter.atTop (nhds (globalObj f xStar)) :=
    ht_mean.congr fun k ↦ by rw [rowMean_eq_replicateRowVec_rowMeanVec, aggObj_replicateRowVec]
  set B_g := ‖gradMatrix f 0‖ + L * R
  have hgrad_bd : ∀ Y : Matrix (Fin N) (Fin n) ℝ, ‖Y‖ ≤ R → ‖gradMatrix f Y‖ ≤ B_g :=
    fun Y hY ↦ by
      have h1 : ‖gradMatrix f Y‖ ≤ ‖gradMatrix f 0‖ + ‖gradMatrix f Y - gradMatrix f 0‖ := by
        conv_lhs => rw [show gradMatrix f Y = gradMatrix f 0 + (gradMatrix f Y - gradMatrix f 0)
          by abel]
        exact norm_add_le _ _
      have h2 : ‖gradMatrix f Y - gradMatrix f 0‖ ≤ L * ‖Y‖ := by
        simpa using frobenius_norm_gradMatrix_sub_le hL.le (fun i ↦ (hsmooth i).2.2) Y 0
      dsimp only [B_g]; linarith [mul_le_mul_of_nonneg_left hY hL.le]
  have ht_diff : Filter.Tendsto (fun k ↦ aggObj f (st k).x - aggObj f (rowMean (st k).x))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ (N : ℝ)⁻¹ * B_g * ‖consensusViolation (st k).x‖ +
          (N : ℝ)⁻¹ * (L / 2) * ‖consensusViolation (st k).x‖ ^ 2) Filter.atTop (nhds 0) by
        simpa using (htX.const_mul ((N : ℝ)⁻¹ * B_g)).add
          ((htX.pow 2).const_mul ((N : ℝ)⁻¹ * (L / 2))))
    rw [Real.norm_eq_abs, abs_le]
    have hup := aggObj_le_add_trace_add_half_mul_sq hsmooth (rowMean (st k).x) (st k).x
    rw [← consensusViolation_def] at hup
    have hlo := aggObj_le_add_trace_add_half_mul_sq hsmooth (st k).x (rowMean (st k).x)
    rw [show rowMean (st k).x - (st k).x = -consensusViolation (st k).x by
      rw [consensusViolation_def]; abel, norm_neg] at hlo
    have htr1 := ((le_abs_self _).trans (abs_trace_transpose_mul_le _ _)).trans
      (mul_le_mul_of_nonneg_right (hgrad_bd _ (hRmean k))
        (norm_nonneg (consensusViolation (st k).x)))
    have htr2 : ((gradMatrix f (st k).x)ᵀ * (-consensusViolation (st k).x)).trace ≤
        B_g * ‖consensusViolation (st k).x‖ := by
      calc _ ≤ |((gradMatrix f (st k).x)ᵀ * (-consensusViolation (st k).x)).trace| := le_abs_self _
        _ ≤ ‖gradMatrix f (st k).x‖ * ‖-consensusViolation (st k).x‖ :=
          abs_trace_transpose_mul_le _ _
        _ ≤ B_g * ‖consensusViolation (st k).x‖ := by
          rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hgrad_bd _ (hRx k))
            (norm_nonneg (consensusViolation (st k).x))
    have h1 := mul_le_mul_of_nonneg_left htr1 (inv_nonneg.mpr hN.le)
    have h2 := mul_le_mul_of_nonneg_left htr2 (inv_nonneg.mpr hN.le)
    constructor <;> linarith
  exact ⟨ht_mean, ht_vec, by simpa [sub_add_cancel] using ht_diff.add ht_mean⟩

/-- First-order criticality at any global minimizer of `globalObj f` when each `f i` is
`L`-smooth. -/
theorem gradient_globalObj_eq_zero_of_isMinOn [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hsmooth : ∀ i, IsLSmooth L (f i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (globalObj f) Set.univ xStar) :
    gradient (globalObj f) xStar = 0 := by
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hg := isLSmooth_globalObj hL hsmooth (fun _ ↦ le_rfl)
  let g := gradient (globalObj f) xStar
  have hdesc := hg.apply_le_add_inner_add_half_mul_sq xStar (xStar - L⁻¹ • g)
  have hle : globalObj f xStar ≤ globalObj f (xStar - L⁻¹ • g) := hmin (Set.mem_univ _)
  rw [show xStar - L⁻¹ • g - xStar = -(L⁻¹ • g) by abel, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    mul_pow] at hdesc
  have hsimp : -(L⁻¹ * ‖gradient (globalObj f) xStar‖ ^ 2) +
      L / 2 * ((L⁻¹) ^ 2 * ‖gradient (globalObj f) xStar‖ ^ 2) =
      -(1 / (2 * L)) * ‖gradient (globalObj f) xStar‖ ^ 2 := by field_simp [hL.ne']; ring
  have hpos : 0 < 1 / (2 * L) := by positivity
  have hnorm0 : ‖gradient (globalObj f) xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))

/-- **Existence and Optimality of Subsequential Limits**: under the hypotheses of Theorem 2, the
mean iterate sequence `rowMeanVec (st k).x` admits at least one convergent subsequence, and every
subsequential limit `xLim` is a global minimizer (`IsMinOn (globalObj f) Set.univ xLim`) and
critical point (`gradient (globalObj f) xLim = 0`). -/
theorem dcGradIter_exists_subseq_minimizer [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hsmooth : ∀ i, IsLSmooth L (f i))
    (hcoercive : ∀ i, IsCoercive (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar) (α β : ℕ → Fin N → ℝ)
    (X₀ : Matrix (Fin N) (Fin n) ℝ) {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    (∃ (xLim : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun m ↦ rowMeanVec (st (φ m)).x) Filter.atTop (nhds xLim) ∧
      IsMinOn (globalObj f) Set.univ xLim ∧ gradient (globalObj f) xLim = 0) ∧
    (∀ (xLim : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ), StrictMono φ →
      Filter.Tendsto (fun m ↦ rowMeanVec (st (φ m)).x) Filter.atTop (nhds xLim) →
      IsMinOn (globalObj f) Set.univ xLim ∧ gradient (globalObj f) xLim = 0) := by
  dsimp only; set st := dcGradIter f W α β X₀
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  have hg := isLSmooth_globalObj hL hsmooth (fun _ ↦ le_rfl)
  obtain ⟨_, ht_vec, _⟩ :=
    dcGradIter_objective_convergence hW hconv hsmooth hcoercive hmin α β X₀ hadm
  have hall : ∀ (xLim : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ), StrictMono φ →
      Filter.Tendsto (fun m ↦ rowMeanVec (st (φ m)).x) Filter.atTop (nhds xLim) →
      IsMinOn (globalObj f) Set.univ xLim ∧ gradient (globalObj f) xLim = 0 := by
    intro xLim φ hφ htφ
    have heq : globalObj f xLim = globalObj f xStar := tendsto_nhds_unique
      ((hg.continuous.tendsto xLim).comp htφ) (ht_vec.comp hφ.tendsto_atTop)
    have hminL : IsMinOn (globalObj f) Set.univ xLim := fun y hy ↦ by
      change globalObj f xLim ≤ globalObj f y; rw [heq]; exact hmin hy
    exact ⟨hminL, gradient_globalObj_eq_zero_of_isMinOn hsmooth hminL⟩
  obtain ⟨R, _, hRvec, _⟩ :=
    dcGradIter_bounded_rowMeanVec hW hsmooth hcoercive hmin α β X₀ hadm
  obtain ⟨xLim, _, φ, hφ, htφ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
      (fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hRvec k)
  obtain ⟨hminL, hgradL⟩ := hall xLim φ hφ htφ
  exact ⟨⟨xLim, φ, hφ, htφ, hminL, hgradL⟩, hall⟩

private lemma tendsto_zero_of_contraction_tendsto_zero {ν ω : ℕ → ℝ} {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hν : ∀ k, 0 ≤ ν k)
    (hrec : ∀ k, ν (k + 1) ≤ b * ν k + ω k)
    (hω : Filter.Tendsto ω Filter.atTop (nhds 0)) :
    Filter.Tendsto ν Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have h1mb : 0 < 1 - b := sub_pos.mpr hb1; set δ := (1 - b) * ε / 2
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hω) δ (by positivity)
  have hind : ∀ m : ℕ, ν (K + m) ≤ b ^ m * ν K + ε / 2 := fun m ↦ by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hω_le : ω (K + m) ≤ δ := by
        have := hK (K + m) (Nat.le_add_right K m)
        rw [Real.dist_eq, sub_zero] at this; exact (le_abs_self _).trans this.le
      have hstep := hrec (K + m); have hmul := mul_le_mul_of_nonneg_left ih hb0
      rw [← Nat.add_assoc]
      linarith [show b * (b ^ m * ν K) = b ^ (m + 1) * ν K by rw [pow_succ]; ring,
        show b * (ε / 2) + δ = ε / 2 by dsimp only [δ]; ring]
  have hpow0 : Filter.Tendsto (fun m ↦ b ^ m * ν K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).mul_const (ν K)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow0) (ε / 2) (half_pos hε)
  refine ⟨K + M, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right K M) hk)
  have hbm : b ^ m * ν K < ε / 2 := by
    have := hM m (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hb0 m) (hν K))] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hν (K + m))]; linarith [hind m]

/-- **Full Iterate and Fixed-Point Convergence under a Unique Minimizer**: if `xStar` is the unique
global minimizer of `globalObj f` (`∀ x, globalObj f x = globalObj f xStar → x = xStar`), then
`rowMeanVec (st k).x → xStar`, every agent `i`'s local iterate `rowVec (st k).x i → xStar`, the
stacked state converges to the exact fixed point
`(replicateRowVec N xStar, -((1 - b)⁻¹ • gradMatrix f (replicateRowVec N xStar)), 0)`, and
`‖consensusViolation (st k).s‖` converges to
`(1 - b)⁻¹ * ‖consensusViolation (gradMatrix f (replicateRowVec N xStar))‖`. -/
theorem dcGradIter_tendsto_unique_minimizer [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hsmooth : ∀ i, IsLSmooth L (f i))
    (hcoercive : ∀ i, IsCoercive (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar)
    (huniq : ∀ x, globalObj f x = globalObj f xStar → x = xStar)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    let st := dcGradIter f W α β X₀
    let sStar := -((1 - b)⁻¹ • gradMatrix f (replicateRowVec N xStar))
    Filter.Tendsto (fun k ↦ rowMeanVec (st k).x) Filter.atTop (nhds xStar) ∧
    (∀ i : Fin N, Filter.Tendsto (fun k ↦ rowVec (st k).x i) Filter.atTop (nhds xStar)) ∧
    Filter.Tendsto (fun k ↦ (st k).x) Filter.atTop (nhds (replicateRowVec N xStar)) ∧
    Filter.Tendsto (fun k ↦ (st k).z) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ (st k).s) Filter.atTop (nhds sStar) ∧
    Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).s‖) Filter.atTop
      (nhds ((1 - b)⁻¹ * ‖consensusViolation (gradMatrix f (replicateRowVec N xStar))‖)) := by
  dsimp only; set st := dcGradIter f W α β X₀
  set XStar := replicateRowVec N xStar; set sStar := -((1 - b)⁻¹ • gradMatrix f XStar)
  have hL : 0 < L := (hsmooth ⟨0, NeZero.pos N⟩).1
  obtain ⟨htX, htZ, _, _, htMZ, _, _, _, _⟩ :=
    dcGradIter_agreement_frobenius hW hsmooth hmin α β X₀ hadm
  obtain ⟨hperX, _, _, _⟩ := dcGradIter_agreement_perAgent hW hsmooth hmin α β X₀ hadm
  obtain ⟨R, _, hRvec, _⟩ := dcGradIter_bounded_rowMeanVec hW hsmooth hcoercive hmin α β X₀ hadm
  have hsub_opt :=
    (dcGradIter_exists_subseq_minimizer hW hconv hsmooth hcoercive hmin α β X₀ hadm).2
  rcases hadm with ⟨hb0, hb1, hβ, _, _, _, _, _, _, _⟩
  have h1mb : 0 < 1 - b := sub_pos.mpr hb1
  have ht_meanVec : Filter.Tendsto (fun k ↦ rowMeanVec (st k).x) Filter.atTop (nhds xStar) := by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, _, hfreq⟩ := hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
    obtain ⟨xLim, _, ψ, hψ_mono, htψ⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
        (fun m ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hRvec (φ m))
    have hminL := (hsub_opt xLim (φ ∘ ψ) (hφ_mono.comp hψ_mono) htψ).1
    have hx_eq := huniq xLim (le_antisymm (hminL (Set.mem_univ xStar)) (hmin (Set.mem_univ xLim)))
    have hdist_ge := ge_of_tendsto' (htψ.dist tendsto_const_nhds) fun m ↦ hφ_ge (ψ m)
    rw [hx_eq, dist_self] at hdist_ge; linarith
  have ht_agent : ∀ i : Fin N,
      Filter.Tendsto (fun k ↦ rowVec (st k).x i) Filter.atTop (nhds xStar) := fun i ↦ by
    have hsum : Filter.Tendsto
        (fun k ↦ (rowVec (st k).x i - rowMeanVec (st k).x) + rowMeanVec (st k).x)
        Filter.atTop (nhds (0 + xStar)) := (hperX i).add ht_meanVec
    rw [zero_add] at hsum; exact hsum.congr fun _ ↦ by abel
  have ht_X_norm : Filter.Tendsto (fun k ↦ ‖(st k).x - XStar‖) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ht_meanVec).const_mul
          (Real.sqrt N)).add htX)
    rw [show (st k).x - XStar =
        replicateRowVec N (rowMeanVec (st k).x - xStar) + consensusViolation (st k).x by
      rw [replicateRowVec_sub, ← rowMean_eq_replicateRowVec_rowMeanVec]
      calc (st k).x - XStar = (rowMean (st k).x + consensusViolation (st k).x) - XStar := by
            rw [rowMean_add_consensusViolation]
        _ = (rowMean (st k).x - XStar) + consensusViolation (st k).x := by abel]
    exact (norm_add_le _ _).trans_eq (by rw [frobenius_norm_replicateRowVec])
  have ht_X := tendsto_matrix_frobenius_iff_tendsto_zero ht_X_norm
  have ht_Z : Filter.Tendsto (fun k ↦ (st k).z) Filter.atTop (nhds 0) := by
    refine tendsto_matrix_frobenius_iff_tendsto_zero ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (show Filter.Tendsto (fun k ↦ ‖rowMean (st k).z‖ + ‖consensusViolation (st k).z‖)
          Filter.atTop (nhds 0) by simpa using htMZ.add htZ)
    rw [sub_zero]; conv_lhs => rw [← rowMean_add_consensusViolation (st k).z]
    exact norm_add_le _ _
  have ht_S_norm : Filter.Tendsto (fun k ↦ ‖(st k).s - sStar‖) Filter.atTop (nhds 0) := by
    have hsStar_fix : sStar = -gradMatrix f XStar + b • sStar := by
      dsimp only [sStar]; rw [smul_neg, smul_smul, ← neg_add, ← one_smul ℝ (gradMatrix f XStar),
        show (1 : ℝ) • gradMatrix f XStar + (b * (1 - b)⁻¹) • (1 : ℝ) • gradMatrix f XStar =
          (1 + b * (1 - b)⁻¹) • gradMatrix f XStar by simp [add_smul],
        show (1 - b)⁻¹ • (1 : ℝ) • gradMatrix f XStar = (1 - b)⁻¹ • gradMatrix f XStar by simp]
      congr 2; field_simp [h1mb.ne']; ring
    refine tendsto_zero_of_contraction_tendsto_zero hb0 hb1
      (fun k ↦ norm_nonneg ((st k).s - sStar)) (fun k ↦ ?_)
      (by simpa using ((Filter.tendsto_add_atTop_iff_nat 1).mpr ht_X_norm).const_mul L)
    rw [show (st (k + 1)).s - sStar =
        -(gradMatrix f (st (k + 1)).x - gradMatrix f XStar) + b • ((st k).s - sStar) by
      have h1 : (st (k + 1)).s = -gradMatrix f (st (k + 1)).x + b • (st k).s := by
        change (dcGradIter f W α β X₀ (k + 1)).s = _
        rw [dcGradIter_succ_s, show β k = fun _ ↦ b from funext (hβ k), diagonal_const_mul]
      rw [h1, smul_sub]; conv_lhs => rhs; rw [hsStar_fix]
      abel]
    exact (norm_add_le _ _).trans
      ((by rw [norm_neg, norm_smul, Real.norm_of_nonneg hb0] :
          ‖-(gradMatrix f (st (k + 1)).x - gradMatrix f XStar)‖ + ‖b • ((st k).s - sStar)‖ =
            ‖gradMatrix f (st (k + 1)).x - gradMatrix f XStar‖ + b * ‖(st k).s - sStar‖).trans_le
        ((add_le_add (frobenius_norm_gradMatrix_sub_le hL.le (fun i ↦ (hsmooth i).2.2) _ _)
          le_rfl).trans_eq (add_comm _ _)))
  have ht_S := tendsto_matrix_frobenius_iff_tendsto_zero ht_S_norm
  have ht_cvS : Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).s‖) Filter.atTop
      (nhds ((1 - b)⁻¹ * ‖consensusViolation (gradMatrix f XStar)‖)) := by
    rw [← show ‖consensusViolation sStar‖ =
        (1 - b)⁻¹ * ‖consensusViolation (gradMatrix f XStar)‖ by
      dsimp only [sStar]; rw [consensusViolation_neg, consensusViolation_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr h1mb.le)]]
    have hcv : Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).s - consensusViolation sStar‖)
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [← consensusViolation_sub]; exact frobenius_norm_consensusViolation_le _)
        ht_S_norm
    have hlim : Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).s‖ - ‖consensusViolation sStar‖)
        Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) hcv)
    simpa [sub_add_cancel] using hlim.add_const ‖consensusViolation sStar‖
  exact ⟨ht_meanVec, ht_agent, ht_X, ht_Z, ht_S, ht_cvS⟩

/-- **Exact Characterization of `s`-Consensus Violation**: under the hypotheses of
`dcGradIter_tendsto_unique_minimizer`, `‖consensusViolation (st k).s‖ → 0` holds if and only if
every agent's local gradient vanishes at the global minimizer `xStar`. -/
theorem dcGradIter_tendsto_consensusViolation_s_zero_iff [NeZero N] {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsMixingMatrix W) {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hsmooth : ∀ i, IsLSmooth L (f i))
    (hcoercive : ∀ i, IsCoercive (f i)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (globalObj f) Set.univ xStar)
    (huniq : ∀ x, globalObj f x = globalObj f xStar → x = xStar)
    (α β : ℕ → Fin N → ℝ) (X₀ : Matrix (Fin N) (Fin n) ℝ)
    {b α_bar_min α_bar_max α_max : ℝ}
    (hadm : IsAdmissibleStep W L α β b α_bar_min α_bar_max α_max) :
    Filter.Tendsto (fun k ↦ ‖consensusViolation (dcGradIter f W α β X₀ k).s‖)
      Filter.atTop (nhds 0) ↔ ∀ i : Fin N, gradient (f i) xStar = 0 := by
  have h1mb : 0 < 1 - b := sub_pos.mpr hadm.2.1
  have ht_cvS := (dcGradIter_tendsto_unique_minimizer hW hconv hsmooth hcoercive hmin huniq
    α β X₀ hadm).2.2.2.2.2
  have hrm0 : rowMean (gradMatrix f (replicateRowVec N xStar)) = 0 := by
    rw [rowMean_eq_replicateRowVec_rowMeanVec,
      rowMeanVec_gradMatrix_replicateRowVec (fun i ↦ (hsmooth i).2.1),
      gradient_globalObj_eq_zero_of_isMinOn hsmooth hmin, replicateRowVec_zero]
  rw [show consensusViolation (gradMatrix f (replicateRowVec N xStar)) =
      gradMatrix f (replicateRowVec N xStar) by rw [consensusViolation_def, hrm0, sub_zero]]
    at ht_cvS
  constructor
  · intro h0 i
    have hmat0 : gradMatrix f (replicateRowVec N xStar) = 0 := norm_eq_zero.mp
      ((mul_eq_zero.mp (tendsto_nhds_unique ht_cvS h0)).resolve_left (inv_ne_zero h1mb.ne'))
    simpa [rowVec_gradMatrix, rowVec_replicateRowVec] using congrArg (fun M ↦ rowVec M i) hmat0
  · intro hgrad0
    have hmat0 : gradMatrix f (replicateRowVec N xStar) = 0 := by
      rw [← ofRowVecs_rowVec (gradMatrix f (replicateRowVec N xStar))]
      ext i j; simp [ofRowVecs_apply, rowVec_gradMatrix, rowVec_replicateRowVec, hgrad0 i]
    simpa [hmat0] using ht_cvS

/-- Any minimizer of a strictly convex function on `Set.univ` is unique. -/
theorem eq_of_isMinOn_strictConvexOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hstrict : StrictConvexOn ℝ Set.univ g) {xStar x : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn g Set.univ xStar) (heq : g x = g xStar) : x = xStar := by
  by_contra hne
  have hmid := hstrict.2 (Set.mem_univ x) (Set.mem_univ xStar) hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle : g xStar ≤ g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xStar) := hmin (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid; linarith

end ObjectiveAndIterateConvergence

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness (`N = 3`, `n = 2`, Path Graph) -/

section NonVacuityWitness

/-- The 3-vertex path graph `0 — 1 — 2` (connected and non-complete, as `0` and `2` are not
adjacent). -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Definitional expansion of adjacency in `pathGraph3`. -/
theorem pathGraph3_adj_iff (i j : Fin 3) :
    pathGraph3.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Decidability of adjacency in `pathGraph3`. -/
instance instDecidableRelPathGraph3Adj : DecidableRel pathGraph3.Adj := fun i j ↦
  decidable_of_iff ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    (pathGraph3_adj_iff i j).symm

private lemma pathGraph3_connected : pathGraph3.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : pathGraph3.Adj 0 1 := by simp [pathGraph3_adj_iff]
  have h10 : pathGraph3.Adj 1 0 := by simp [pathGraph3_adj_iff]
  have h12 : pathGraph3.Adj 1 2 := by simp [pathGraph3_adj_iff]
  have h21 : pathGraph3.Adj 2 1 := by simp [pathGraph3_adj_iff]
  fin_cases i <;> fin_cases j
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil)⟩
  · exact ⟨SimpleGraph.Walk.cons h10 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.cons h21 (SimpleGraph.Walk.cons h10 SimpleGraph.Walk.nil)⟩
  · exact ⟨SimpleGraph.Walk.cons h21 SimpleGraph.Walk.nil⟩
  · exact ⟨SimpleGraph.Walk.nil⟩

private lemma hasGradientAt_half_norm_sub_sq {n : ℕ} (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖y - c‖ ^ 2) (x - c) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff : (1 / 2) * ‖x + h - c‖ ^ 2 - (1 / 2) * ‖x - c‖ ^ 2 - ⟪x - c, h⟫_ℝ =
      (1 / 2) * ‖h‖ ^ 2 := by rw [show x + h - c = (x - c) + h by abel, norm_add_sq_real]; ring
  rw [hdiff, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg h]

private lemma quad_props {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖y - c‖ ^ 2) ∧
    IsLSmooth 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖y - c‖ ^ 2) ∧
    IsCoercive (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2) * ‖y - c‖ ^ 2) := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    ⟨zero_lt_one, fun y ↦ (hasGradientAt_half_norm_sub_sq c y).differentiableAt, fun x y ↦ ?_⟩,
    (isCoercive_iff_forall_exists _).mpr fun M ↦
      ⟨‖c‖ + Real.sqrt (2 * max M 0) + 1, fun x hx ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    rw [show a • x + b • y - c = a • (x - c) + b • (y - c) by
      calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
        _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsq := (norm_sub_sq_real (x - c) (y - c)).symm
    have hid : a * ((1 / 2) * ‖x - c‖ ^ 2) + b * ((1 / 2) * ‖y - c‖ ^ 2) -
        (1 / 2) * ((a * ‖x - c‖) ^ 2 + 2 * (a * (b * ⟪x - c, y - c⟫_ℝ)) + (b * ‖y - c‖) ^ 2) =
        (1 / 2) * (a * b) * ‖(x - c) - (y - c)‖ ^ 2 := by
      rw [← hsq, show a = 1 - b by linarith]; ring
    have : 0 ≤ (1 / 2) * (a * b) * ‖(x - c) - (y - c)‖ ^ 2 := by positivity
    linarith
  · rw [(hasGradientAt_half_norm_sub_sq c x).gradient,
      (hasGradientAt_half_norm_sub_sq c y).gradient, one_mul,
      show (x - c) - (y - c) = x - y by abel]
  · have hrev : Real.sqrt (2 * max M 0) ≤ ‖x - c‖ := by linarith [norm_sub_norm_le x c]
    have hsq : 2 * max M 0 ≤ ‖x - c‖ ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hrev 2)
    linarith [le_max_left M 0]

/-- **Intended-Domain Joint Non-Vacuity Theorem**: on the non-complete connected 3-agent path graph
`pathGraph3` (`0 — 1 — 2`) in `ℝ²` with Metropolis–Hastings mixing matrix
`W = metropolisWeights pathGraph3 1`, distinct `1`-smooth convex coercive 2D quadratic local
objectives with heterogeneous nonzero gradients at the nonzero global minimizer `xStar = (1, 2)`,
uncoordinated distinct agent step-sizes (`α 0 0 ≠ α 0 1`), and nonzero uniform momentum `b = 1 / 4`,
all hypotheses of the repaired agreement, objective-convergence, and iterate-convergence theorems
hold simultaneously, and for every initial matrix `X₀` every agent converges to `xStar` while
`‖consensusViolation (st k).s‖` does not converge to `0`. -/
theorem dcGradIter_non_vacuity_witness :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (α β : ℕ → Fin 3 → ℝ) (α_bar_min α_max : ℝ),
      IsCompatibleMixingMatrix pathGraph3 W ∧ IsMixingMatrix W ∧
      0 < Matrix.spectralNorm (W - avgMatrix 3) ∧
      Matrix.spectralNorm (W - avgMatrix 3) < 1 ∧
      (∀ i, ConvexOn ℝ Set.univ (f i) ∧ IsLSmooth 1 (f i) ∧ IsCoercive (f i)) ∧
      IsMinOn (globalObj f) Set.univ xStar ∧ xStar ≠ 0 ∧
      (∀ i, gradient (f i) xStar ≠ 0) ∧ α 0 0 ≠ α 0 1 ∧
      IsAdmissibleStep W 1 α β (1 / 4) α_bar_min α_bar_min α_max ∧
      ∀ X₀ : Matrix (Fin 3) (Fin 2) ℝ,
        let st := dcGradIter f W α β X₀
        (∀ i : Fin 3, Filter.Tendsto (fun k ↦ rowVec (st k).x i) Filter.atTop (nhds xStar)) ∧
        Filter.Tendsto (fun k ↦ aggObj f (st k).x) Filter.atTop (nhds (globalObj f xStar)) ∧
        Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).x‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x))
          Filter.atTop (nhds 0) ∧
        ¬Filter.Tendsto (fun k ↦ ‖consensusViolation (st k).s‖) Filter.atTop (nhds 0) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := metropolisWeights pathGraph3 1
  have hcompat := isCompatibleMixingMatrix_metropolisWeights pathGraph3 1
  have hW := isMixingMatrix_metropolisWeights pathGraph3 pathGraph3_connected zero_lt_one
  have hlam_pos : 0 < Matrix.spectralNorm (W - avgMatrix 3) := by
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j : Fin 3 ↦ if j = 2 then 1 else 0)
    have he₂ : ‖e₂‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.norm_sq_eq]; simp [e₂])
    have hW02 : W 0 2 = 0 := hcompat 0 2 (by decide) (by simp [pathGraph3_adj_iff])
    have hc0 : ((W - avgMatrix 3).toEuclideanLin e₂).ofLp 0 = -(3 : ℝ)⁻¹ := by
      change ((W - avgMatrix 3) *ᵥ e₂.ofLp) 0 = -(3 : ℝ)⁻¹
      simp [Matrix.mulVec, dotProduct, e₂, hW02, avgMatrix_apply]
    have hsq : ((3 : ℝ)⁻¹) ^ 2 ≤ ‖(W - avgMatrix 3).toEuclideanLin e₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hc0, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      nlinarith [sq_nonneg ‖((W - avgMatrix 3).toEuclideanLin e₂).ofLp 1‖,
        sq_nonneg ‖((W - avgMatrix 3).toEuclideanLin e₂).ofLp 2‖]
    have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm (W - avgMatrix 3) e₂
    rw [he₂, mul_one] at hbd; nlinarith [norm_nonneg ((W - avgMatrix 3).toEuclideanLin e₂)]
  let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun a d ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then a else d)
  let c : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with | ⟨0, _⟩ => mk2 2 1 | ⟨1, _⟩ => mk2 0 4 | ⟨2, _⟩ => mk2 1 1
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i y ↦ (1 / 2) * ‖y - c i‖ ^ 2
  let xStar : EuclideanSpace ℝ (Fin 2) := mk2 1 2
  have hsum_c : ∑ i : Fin 3, (xStar - c i) = 0 := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three, c, xStar, mk2] <;> norm_num
  have hglobal_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      globalObj f x = globalObj f xStar + (1 / 2) * ‖x - xStar‖ ^ 2 := fun x ↦ by
    rw [globalObj_def, globalObj_def]
    have hterm : ∀ i : Fin 3, f i x = f i xStar + (1 / 2) * ‖x - xStar‖ ^ 2 +
        ⟪x - xStar, xStar - c i⟫_ℝ := fun i ↦ by
      dsimp only [f]
      rw [show x - c i = (x - xStar) + (xStar - c i) by abel, norm_add_sq_real]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← inner_sum, hsum_c, inner_zero_right, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmin : IsMinOn (globalObj f) Set.univ xStar := fun x _ ↦ by
    change globalObj f xStar ≤ globalObj f x; rw [hglobal_eq x]; linarith [sq_nonneg ‖x - xStar‖]
  have huniq : ∀ x, globalObj f x = globalObj f xStar → x = xStar := fun x hx ↦ by
    rw [hglobal_eq x] at hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
  have hx_ne : xStar ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [xStar, mk2] at hc
  have hgrad_ne : ∀ i : Fin 3, gradient (f i) xStar ≠ 0 := fun i h0 ↦ by
    rw [(hasGradientAt_half_norm_sub_sq (c i) xStar).gradient] at h0
    fin_cases i
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp [xStar, c, mk2] at hc; norm_num at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [xStar, c, mk2] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
      simp [xStar, c, mk2] at hc; norm_num at hc
  let α₀ : Fin 3 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3
  have hα₀ : ∀ i : Fin 3, 0 < α₀ i := fun i ↦ by fin_cases i <;> norm_num [α₀]
  obtain ⟨η₀, hη₀, hη_adm⟩ := exists_admissible_stepScale (Matrix.spectralNorm_nonneg _) hW.2.2
    zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) hα₀
  set η := η₀ / 2; have hη_pos : 0 < η := half_pos hη₀
  obtain ⟨hsg, hlyap⟩ := hη_adm η hη_pos (half_lt_self hη₀)
  let α : ℕ → Fin 3 → ℝ := fun _ i ↦ η * α₀ i; let β : ℕ → Fin 3 → ℝ := fun _ _ ↦ 1 / 4
  let M₀ := Finset.univ.sup' Finset.univ_nonempty α₀; let m₀ := diagMean α₀
  have hM₀ : 0 ≤ M₀ := (hα₀ 0).le.trans (Finset.le_sup' α₀ (Finset.mem_univ (0 : Fin 3)))
  have hm₀ := diagMean_pos_of_pos hα₀
  have hmean_eq : ∀ k, diagMean (α k) = η * m₀ := fun _ ↦ diagMean_const_mul η α₀
  rw [← mul_div_mul_left M₀ m₀ hη_pos.ne'] at hsg
  have hadm : IsAdmissibleStep W 1 α β (1 / 4) (η * m₀) (η * m₀) (η * M₀) :=
    ⟨by norm_num, by norm_num, fun _ _ ↦ rfl, mul_pos hη_pos hm₀, mul_nonneg hη_pos.le hM₀,
      fun _ i ↦ ⟨mul_nonneg hη_pos.le (hα₀ i).le,
        mul_le_mul_of_nonneg_left (Finset.le_sup' α₀ (Finset.mem_univ i)) hη_pos.le⟩,
      fun k ↦ (hmean_eq k).ge, fun k ↦ (hmean_eq k).le, hsg, hlyap⟩
  have hα_ne : α 0 0 ≠ α 0 1 := fun heq ↦ by
    have h12 : η * 1 = η * 2 := by simpa [α, α₀] using heq
    linarith
  have hconv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (quad_props (c i)).1
  have hsmooth : ∀ i, IsLSmooth 1 (f i) := fun i ↦ (quad_props (c i)).2.1
  have hcoercive : ∀ i, IsCoercive (f i) := fun i ↦ (quad_props (c i)).2.2
  refine ⟨W, f, xStar, α, β, η * m₀, η * M₀, hcompat, hW, hlam_pos, hW.2.2,
    fun i ↦ quad_props (c i), hmin, hx_ne, hgrad_ne, hα_ne, hadm, fun X₀ ↦ ?_⟩
  dsimp only
  have ht_uniq := dcGradIter_tendsto_unique_minimizer hW hconv hsmooth hcoercive hmin huniq
    α β X₀ hadm
  have ht_obj := (dcGradIter_objective_convergence hW hconv hsmooth hcoercive hmin α β X₀ hadm).2.2
  have ht_cvX := (dcGradIter_agreement_frobenius hW hsmooth hmin α β X₀ hadm).1
  have hnot_s : ¬Filter.Tendsto (fun k ↦ ‖consensusViolation (dcGradIter f W α β X₀ k).s‖)
      Filter.atTop (nhds 0) := fun hs0 ↦ hgrad_ne 0
    (((dcGradIter_tendsto_consensusViolation_s_zero_iff hW hconv hsmooth hcoercive hmin huniq
      α β X₀ hadm).mp hs0) 0)
  exact ⟨ht_uniq.2.1, ht_obj, ht_cvX, tendsto_spectralNorm_zero_of_frobenius ht_cvX, hnot_s⟩

end NonVacuityWitness

end Papers.arxiv_2309_12235
