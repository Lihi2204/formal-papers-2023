module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.SeralmSamplingSpace
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.RandomMatrix.BoundedEntryNorm

/-!
# Single-Block Joint Cardinality and Spectral Concentration for S-ERALM

Spectral concentration constant `seralmSpectralConst`, clamped Boole single-step probability
`seralmStepProb`, and the single-block joint sample-cardinality and `ℓ²` operator-norm
concentration inequality on `unifStepMeasure` under standard Lean axioms.

## Main declarations

* `seralmSpectralConst`: spectral concentration constant
  `c₃ = c₁ * (1 + ε + ζ) * (log (1 + ε)) ^ 2`.
* `seralmStepProb`: clamped Boole single-step probability lower bound
  `max 0 (1 - 2 * exp (-16 * ζ^2 * log^4 (m + n) / ε^4) - exp (-2 * ι^2 * m * n))`.
* `unifStepMeasure_goodSampling_prob_ge`: joint high-probability lower bound on `unifStepMeasure`
  for `|I| < n_s + ι m n` and `‖Ψ̂ - Ψ‖ / ‖Ψ‖ < c₃ / log^2 (m + n)`.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3 and Theorem 2, & Appendix B: `seralmSpectralConst`, `seralmStepProb`,
  `unifStepMeasure_goodSampling_prob_ge`.

## Formalization Notes

* In Section 4, Theorem 2, the single-step probability
  combines two coupled events on the same Poisson sample as a product rather than a clamped Boole
  union bound `seralmStepProb`, and the normalized Gibbs-kernel variance and interval-width bounds
  (Appendix B, lines 1581–1589) require nonnegative block gradients `C_{jk} ≥ 0` (counterexamples
  in `SeralmErrata`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2306_16763

/-- Spectral concentration constant `c₃ = c₁ * (1 + ε + ζ) * (log (1 + ε)) ^ 2`. -/
noncomputable def seralmSpectralConst (c1 eps zeta : ℝ) : ℝ :=
  c1 * (1 + eps + zeta) * (Real.log (1 + eps)) ^ 2

theorem seralmSpectralConst_def (c1 eps zeta : ℝ) :
    seralmSpectralConst c1 eps zeta = c1 * (1 + eps + zeta) * (Real.log (1 + eps)) ^ 2 := rfl

/-- Positivity of `seralmSpectralConst` when `0 < c1`, `0 < eps`, and `0 ≤ zeta`. -/
theorem seralmSpectralConst_pos {c1 eps zeta : ℝ} (hc1 : 0 < c1) (heps : 0 < eps)
    (hzeta : 0 ≤ zeta) : 0 < seralmSpectralConst c1 eps zeta :=
  mul_pos (mul_pos hc1 (by linarith)) (sq_pos_of_pos (Real.log_pos (by linarith)))

/-- Clamped Boole single-step high-probability bound
`max 0 (1 - 2 * exp (-16 * ζ^2 * log^4 (m + n) / ε^4) - exp (-2 * ι^2 * m * n))`. -/
noncomputable def seralmStepProb (m n : ℕ) (eps zeta iota : ℝ) : ℝ :=
  max 0 (1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((m + n : ℕ) : ℝ)) ^ 4 / eps ^ 4) -
    Real.exp (-2 * iota ^ 2 * ((m : ℝ) * (n : ℝ))))

theorem seralmStepProb_def (m n : ℕ) (eps zeta iota : ℝ) :
    seralmStepProb m n eps zeta iota =
      max 0 (1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((m + n : ℕ) : ℝ)) ^ 4 / eps ^ 4) -
        Real.exp (-2 * iota ^ 2 * ((m : ℝ) * (n : ℝ)))) := rfl

/-- Nonnegativity of `seralmStepProb`. -/
theorem seralmStepProb_nonneg (m n : ℕ) (eps zeta iota : ℝ) :
    0 ≤ seralmStepProb m n eps zeta iota := le_max_left 0 _

private lemma continuous_l2_opNorm_coords {m n : ℕ} :
    Continuous (fun z : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun j k ↦ z (j, k)‖) := by
  let e := EuclideanSpace.equiv (Fin m × Fin n) ℝ
  let g : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ ‖Matrix.of fun j k ↦ e u (j, k)‖
  have hlip : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, EuclideanSpace.norm_eq]
    refine (abs_norm_sub_norm_le _ _).trans ((l2_opNorm_le_matNorm _).trans_eq ?_)
    rw [matNorm_def, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ by simp [e, Real.norm_eq_abs, sq_abs]
  convert hlip.continuous.comp e.symm.continuous using 1; ext z; simp [g, e]

/-- **Single-block joint cardinality and spectral concentration on `unifStepMeasure m n`**:
for `152 ≤ m + n`, unit-mass transport iterate `X_i ∈ transportPolytope a b` (`∑ j, a j = 1`,
`0 < minMarginWeight a b`), nonnegative cost `C`,
`((m + n) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C lamHat‖` (`nu ≤ 1`), and sample budget `n_s`, the
joint event `{|I| < n_s + ι m n ∧ ‖Ψ̂ - Ψ‖ / ‖Ψ‖ < c₃ / log^2 (m + n)}` has probability at least
`seralmStepProb m n eps zeta iota`. -/
theorem unifStepMeasure_goodSampling_prob_ge {m n : ℕ} (hmn : 152 ≤ m + n)
    {a : Fin m → ℝ} {b : Fin n → ℝ} (ha1 : ∑ j, a j = 1) (hw : 0 < minMarginWeight a b)
    {lamHat nu c1 gamma eps zeta iota : ℝ} (hnu : nu ≤ 1) (hlam : 0 < lamHat) (hc1 : 0 < c1)
    (hgamma : 0 ≤ gamma ∧ gamma < 1) (heps : 0 < eps) (hzeta : 0 ≤ zeta) (hiota : 0 < iota)
    {X_i C : Matrix (Fin m) (Fin n) ℝ} (hX_i : X_i ∈ transportPolytope a b)
    (hC_nn : ∀ j k, 0 ≤ C j k) (hnorm : ((m + n : ℕ) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C lamHat‖)
    {n_s : ℕ} (hcap : ∀ j k, (n_s : ℝ) * samplingProb gamma a b X_i j k ≤ 1)
    (hns_lb : 8 * ((m + n : ℕ) : ℝ) ^ (1 - 2 * nu) * (Real.log ((m + n : ℕ) : ℝ)) ^ 4 /
      ((1 - gamma) * minMarginWeight a b * (Real.log (1 + eps)) ^ 4) ≤ (n_s : ℝ)) :
    let pStar := inclusionProb n_s (samplingProb gamma a b X_i)
    let Ψ := gibbsKernel C lamHat
    let c3 := seralmSpectralConst c1 eps zeta
    seralmStepProb m n eps zeta iota ≤
      (unifStepMeasure m n).real {u : Fin m × Fin n → ℝ |
        let I := unifSampledSupport pStar u
        ((I.card : ℝ) < (n_s : ℝ) + iota * ((m : ℝ) * (n : ℝ))) ∧
        ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ < c3 / (Real.log ((m + n : ℕ) : ℝ)) ^ 2} := by
  intro pStar Ψ c3
  have hmn_pos : 0 < m ∧ 0 < n := by by_contra hnot; simp [minMarginWeight_def, hnot] at hw
  have hab_den_pos : 0 < ∑ j : Fin m, ∑ k : Fin n, Real.sqrt (a j * b k) := by
    by_contra hle; push Not at hle
    have h0 := le_antisymm hle
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    simp [minMarginWeight_def, hmn_pos.1, hmn_pos.2, h0] at hw
  have hX_nn := (mem_transportPolytope_iff.1 hX_i).1
  have hX_sum : ∑ j, ∑ k, X_i j k = 1 := (mem_transportPolytope_iff.1 hX_i).2.sum_sum_eq.trans ha1
  let M : ℝ := ((m + n : ℕ) : ℝ)
  have hM_eq : M = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
  have hM_ge2 : (2 : ℝ) ≤ M := Nat.cast_le.2 (by omega : 2 ≤ m + n)
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlogEps_pos : 0 < Real.log (1 + eps) := Real.log_pos (by linarith)
  have hns_pos_r : (0 : ℝ) < (n_s : ℝ) := lt_of_lt_of_le (div_pos (mul_pos (mul_pos
    (by norm_num) (Real.rpow_pos_of_pos hM_pos _)) (pow_pos hlogM_pos 4))
    (mul_pos (mul_pos (sub_pos.2 hgamma.2) hw) (pow_pos hlogEps_pos 4))) hns_lb
  have hp_lb : ∀ j k, (1 - gamma) * minMarginWeight a b * (n_s : ℝ) ≤ pStar j k := fun j k ↦ by
    have h1 := one_sub_gamma_mul_minMarginWeight_le_samplingProb (a := a) (b := b)
      hgamma.1 hgamma.2.le hmn_pos.1 hmn_pos.2 hX_nn j k
    have heq : pStar j k = (n_s : ℝ) * samplingProb gamma a b X_i j k := by
      dsimp only [pStar]; rw [inclusionProb_def, min_eq_right (hcap j k)]
    rw [heq]; nlinarith [mul_le_mul_of_nonneg_left h1 hns_pos_r.le]
  have hp_Ioc : ∀ q : Fin m × Fin n, pStar q.1 q.2 ∈ Set.Ioc (0 : ℝ) 1 := fun q ↦
    ⟨lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.2 hgamma.2) hw) hns_pos_r) (hp_lb q.1 q.2),
      inclusionProb_le_one n_s _ q.1 q.2⟩
  have hp_Icc : ∀ j k, pStar j k ∈ Set.Icc (0 : ℝ) 1 :=
    fun j k ↦ ⟨(hp_Ioc (j, k)).1.le, (hp_Ioc (j, k)).2⟩
  have hcard_tail := unifSampledSupport_card_tail_le hmn_pos.1 hmn_pos.2 hiota hp_Icc
    (sum_inclusionProb_le n_s (sum_samplingProb_eq_one gamma hab_den_pos (by linarith)))
  have hΨ_pos : 0 < ‖Ψ‖ := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hM_pos nu) hc1) hnorm
  let Ψn : Matrix (Fin m) (Fin n) ℝ := (1 / ‖Ψ‖) • Ψ
  let σ : ℝ := c1 * (Real.log (1 + eps)) ^ 2 / (2 * Real.sqrt 2 * Real.sqrt M * (Real.log M) ^ 2)
  let D : ℝ := c1 * (Real.log (1 + eps)) ^ 4 / (8 * M ^ (1 - nu) * (Real.log M) ^ 4)
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_sq : σ ^ 2 = c1 ^ 2 * (Real.log (1 + eps)) ^ 4 / (8 * M * (Real.log M) ^ 4) := by
    simp only [σ, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hM_pos.le]; ring
  have hvw : ∀ q : Fin m × Fin n,
      (Ψn q.1 q.2) ^ 2 * (1 - pStar q.1 q.2) / pStar q.1 q.2 ≤ σ ^ 2 ∧
      |Ψn q.1 q.2| / pStar q.1 q.2 ≤ D := fun q ↦ by
    obtain ⟨hv, hw_bd⟩ := normalized_gibbsKernel_variance_and_width_le (by omega) hlam hc1 heps
      hgamma.2 hw (hC_nn q.1 q.2) (by simpa only [M, hM_eq] using hnorm) (hp_Ioc q)
      (hp_lb q.1 q.2) (by simpa only [M, hM_eq] using hns_lb)
    have hpull : (fun b ↦ (poissonKernelCenteredEntry Ψ pStar q b / ‖Ψ‖) ^ 2) =
        fun b ↦ (1 / ‖Ψ‖ ^ 2) * (poissonKernelCenteredEntry Ψ pStar q b) ^ 2 := by ext b; ring
    rw [hpull, integral_const_mul, integral_poissonKernelEntry_sub_sq Ψ (hp_Ioc q)] at hv
    have hv_eq : (Ψn q.1 q.2) ^ 2 * (1 - pStar q.1 q.2) / pStar q.1 q.2 =
        (1 / ‖Ψ‖ ^ 2) * ((Ψ q.1 q.2) ^ 2 * (1 - pStar q.1 q.2) / pStar q.1 q.2) := by
      simp only [Ψn, Matrix.smul_apply, smul_eq_mul]; ring
    have hv' : (1 / ‖Ψ‖ ^ 2) * ((Ψ q.1 q.2) ^ 2 * (1 - pStar q.1 q.2) / pStar q.1 q.2) ≤
        c1 ^ 2 * (Real.log (1 + eps)) ^ 4 / (8 * M * (Real.log M) ^ 4) := by
      simpa only [M, hM_eq] using hv
    refine ⟨hv_eq.trans_le (hv'.trans_eq hσ_sq.symm), ?_⟩
    have hΨn_eq : |Ψn q.1 q.2| / pStar q.1 q.2 = (Ψ q.1 q.2 / pStar q.1 q.2) / ‖Ψ‖ := by
      simp only [Ψn, Matrix.smul_apply, smul_eq_mul]
      rw [abs_of_nonneg (mul_nonneg (by positivity) (gibbsKernel_pos C lamHat q.1 q.2).le)]
      ring
    rw [hΨn_eq]
    simpa only [D, M, hM_eq] using hw_bd
  have hD_le : D ≤ (σ / (2 * Real.sqrt 2)) * Real.sqrt (m + n : ℝ) *
      (Real.log (1 + eps) / Real.log (m + n : ℝ)) ^ 2 := by
    have h1_le : (1 : ℝ) ≤ M ^ (1 - nu) := Real.one_le_rpow (by linarith) (sub_nonneg.2 hnu)
    have hD_ub : D ≤ c1 * (Real.log (1 + eps)) ^ 4 / (8 * (Real.log M) ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [pow_pos hlogM_pos 4])
    refine hD_ub.trans_eq ?_; rw [← hM_eq]; dsimp only [σ]
    field_simp [(Real.sqrt_pos.2 hM_pos).ne', (Real.sqrt_pos.2 zero_lt_two).ne', hlogM_pos.ne']
    rw [Real.sq_sqrt zero_le_two]; ring
  have hbern_tail := ProbabilityTheory.poissonSparsification_opNorm_tail hmn Ψn
    (fun q ↦ pStar q.1 q.2) hp_Ioc heps hσ_pos hzeta (fun q ↦ (hvw q).1)
    (fun q ↦ (hvw q).2) hD_le
  have hthresh_eq : 2 * Real.sqrt 2 * (1 + eps + zeta) * σ * Real.sqrt (m + n : ℝ) =
      c3 / (Real.log M) ^ 2 := by
    rw [← hM_eq]; dsimp only [σ, c3]; rw [seralmSpectralConst_def]
    field_simp [(Real.sqrt_pos.2 hM_pos).ne', (Real.sqrt_pos.2 zero_lt_two).ne', hlogM_pos.ne']
  have hmat_eq : ∀ x : Fin m × Fin n → ℝ,
      ‖Matrix.of fun j k ↦
        (if (1 / 2 : ℝ) < x (j, k) then Ψn j k / pStar j k else 0) - Ψn j k‖ =
      ‖sampledKernel Ψ pStar (sampledSupport x) - Ψ‖ / ‖Ψ‖ := fun x ↦ by
    have hm : (Matrix.of fun j k ↦
        (if (1 / 2 : ℝ) < x (j, k) then Ψn j k / pStar j k else 0) - Ψn j k) =
        (1 / ‖Ψ‖) • (sampledKernel Ψ pStar (sampledSupport x) - Ψ) := by
      ext j k; simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
        sampledKernel_sampledSupport_sub_apply, poissonKernelCenteredEntry_def, Ψn]
      split_ifs <;> ring
    rw [hm, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hΨ_pos), one_div_mul_eq_div]
  have hmp := measurePreserving_thresholdDraw hp_Icc
  let B_bern : Set (Fin m × Fin n → ℝ) := {x |
    c3 / (Real.log M) ^ 2 ≤ ‖sampledKernel Ψ pStar (sampledSupport x) - Ψ‖ / ‖Ψ‖}
  have hB_bern_meas : MeasurableSet B_bern := by
    let coordMap : (Fin m × Fin n → ℝ) → (Fin m × Fin n → ℝ) := fun x q ↦
      (if (1 / 2 : ℝ) < x q then Ψn q.1 q.2 / pStar q.1 q.2 else 0) - Ψn q.1 q.2
    have hcoord_meas : Measurable coordMap := measurable_pi_iff.2 fun q ↦
      (Measurable.ite (measurableSet_Ioi.preimage (measurable_pi_apply q))
        measurable_const measurable_const).sub measurable_const
    have hB_eq : B_bern =
        ((fun z : Fin m × Fin n → ℝ ↦ ‖Matrix.of fun j k ↦ z (j, k)‖) ∘ coordMap) ⁻¹'
          Set.Ici (c3 / (Real.log M) ^ 2) := by
      ext x; simp only [B_bern, coordMap, Function.comp_apply, Set.mem_ofPred, Set.mem_preimage,
        Set.mem_Ici, ← hmat_eq]
    rw [hB_eq]
    exact measurableSet_Ici.preimage (continuous_l2_opNorm_coords.measurable.comp hcoord_meas)
  let B_spec : Set (Fin m × Fin n → ℝ) := {u |
    c3 / (Real.log M) ^ 2 ≤ ‖sampledKernel Ψ pStar (unifSampledSupport pStar u) - Ψ‖ / ‖Ψ‖}
  have hspec_tail : (unifStepMeasure m n).real B_spec ≤
      2 * Real.exp (-16 * zeta ^ 2 * (Real.log M) ^ 4 / eps ^ 4) := by
    have hpre : (unifStepMeasure m n).real B_spec =
        (Measure.pi fun q : Fin m × Fin n ↦ bernoulli01Measure (pStar q.1 q.2)).real B_bern := by
      simp only [Measure.real, B_spec, B_bern, unifSampledSupport_def]
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable hB_bern_meas]; rfl
    rw [hpre]
    simpa only [B_bern, hthresh_eq, hmat_eq, M, hM_eq, bernoulli01Measure_def] using hbern_tail
  let G : Set (Fin m × Fin n → ℝ) := {u |
    let I := unifSampledSupport pStar u
    ((I.card : ℝ) < (n_s : ℝ) + iota * ((m : ℝ) * (n : ℝ))) ∧
    ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ < c3 / (Real.log M) ^ 2}
  have hG_meas : MeasurableSet G := measurableSet_unifSampledSupport_pred pStar fun I ↦
    ((I.card : ℝ) < (n_s : ℝ) + iota * ((m : ℝ) * (n : ℝ))) ∧
    ‖sampledKernel Ψ pStar I - Ψ‖ / ‖Ψ‖ < c3 / (Real.log M) ^ 2
  have hcompl_sub : Gᶜ ⊆ {u | (n_s : ℝ) + iota * ((m : ℝ) * (n : ℝ)) ≤
      ((unifSampledSupport pStar u).card : ℝ)} ∪ B_spec := fun u hu ↦ by
    simpa only [G, B_spec, Set.mem_compl_iff, Set.mem_ofPred, Set.mem_union, not_and_or,
      not_lt] using hu
  have hG_compl_le := ((measureReal_mono hcompl_sub).trans
    (measureReal_union_le (μ := unifStepMeasure m n) _ _)).trans (add_le_add hcard_tail hspec_tail)
  have hsum_one := measureReal_add_measureReal_compl (μ := unifStepMeasure m n) hG_meas
  rw [probReal_univ] at hsum_one
  rw [seralmStepProb_def]
  exact max_le measureReal_nonneg (by dsimp only [G, M] at hG_compl_le hsum_one ⊢; linarith)

end Papers.arxiv_2306_16763
