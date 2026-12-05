module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yashvanth, Chandra R. Murthy, "Does an
   IRS Degrade Out-of-Band Performance?", arXiv:2302.12616 (v1),
   https://arxiv.org/abs/2302.12616, DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12616.OutOfBandCCDF

/-!
# Exact Finite-$N$ Rayleigh Channel Stochastic Dominance and Section IV Benchmarks

This module proves **exact** (non-asymptotic, zero-Gaussian-approximation) stochastic dominance
results on the finite-$N$ Rayleigh fading channel model of Section II (`\label{sec:ch_model}`)
and Section III (`\label{eq:aux_RV_defn}`, `\label{eq:snr_offset}`,
`\label{prop:stochastic_dominance_sub_6}`), together with the Section IV
(`\label{sec:numerical_results}`) path-loss model and concrete cellular deployment benchmark of
L. Yashvanth and C. R. Murthy, *"Does an IRS Degrade Out-of-Band Performance?"*
(`arXiv:2302.12616v1`):

1. **Exact Conditional Gaussian Law Given $\mathbf{f}^Y$**:
   for any fixed $\mathbf{f} : \mathrm{Fin}\,N \to \mathbb{C}$, the reflected sum
   $\sum_{n=1}^N f_n g_n$ under $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$
   is exactly $\mathcal{CN}(0, \beta_g \sum_{n=1}^N \|f_n\|^2)$, so conditional on $\mathbf{f}$,
   the effective OOB channel $h_d + \sum_{n=1}^N f_n g_n$ is exactly
   $\mathcal{CN}(0, \beta_d + \beta_g \sum_{n=1}^N \|f_n\|^2)$ (`map_sum_mul_complexGaussianVecLaw`,
   `map_add_complexGaussianLaw`).
2. **Exact Finite-$N$ OOB Channel Power Gain Stochastic Dominance
   (`\label{prop:stochastic_dominance_sub_6}`, second sentence)**:
   for all $N \le M$ (including $N = 0$), $\beta_d > 0$, $\beta_f \ge 0$, $\beta_g \ge 0$, and all
   $z \in \mathbb{R}$, the exact finite-$M$ OOB channel power gain `oobGainWithIRS` stochastically
   dominates the exact finite-$N$ OOB channel power gain (`ccdf_oobGainWithIRS_le_of_le`,
   `ccdf_oobGainWithoutIRS_le_oobGainWithIRS`, `exists_isCoupling_oobGainWithIRS_of_le`).
3. **Exact Finite-$N$ Gain Offset $Z_N^{(Y)}$: Positive Half-Line Monotonicity & Exact $N = 0$
   Counterexample**:
   - On $[0, \infty)$, `ccdf` of the exact finite-$N$ gain offset `oobGainOffset` is monotonically
     increasing for $0 < N \le M$ (`ccdf_oobGainOffset_le_of_pos_le_nonneg`).
   - At $N = 0$ vs. any $M > 0$ ($\beta_d, \beta_f, \beta_g > 0$), for every $z \le 0$,
     $\mathbb{P}(Z_M^{(Y)} \ge z) < 1 = \mathbb{P}(Z_0^{(Y)} \ge z)$
     (`ccdf_oobGainOffset_lt_fin_zero`), confirming Erratum 1 directly on the exact finite-$N$
     Rayleigh channel model.
4. **Section IV (`\label{sec:numerical_results}`) Path-Loss Model and Benchmark Verification**:
   `pathLoss`, `pathLoss_pos`, `pathLoss_anti_exponent`, and `sectionIV_benchmark_verification`.

## Main declarations

- `Papers.«arxiv-2302.12616».map_sum_mul_complexGaussianVecLaw`,
  `Papers.«arxiv-2302.12616».map_add_complexGaussianLaw`
- `Papers.«arxiv-2302.12616».oobGainWithIRSLaw`,
  `Papers.«arxiv-2302.12616».ccdf_oobGainWithIRS_le_of_le`,
  `Papers.«arxiv-2302.12616».ccdf_oobGainWithoutIRS_le_oobGainWithIRS`,
  `Papers.«arxiv-2302.12616».exists_isCoupling_oobGainWithIRS_of_le`
- `Papers.«arxiv-2302.12616».oobGainOffsetExactLaw`,
  `Papers.«arxiv-2302.12616».ccdf_oobGainOffset_le_of_pos_le_nonneg`,
  `Papers.«arxiv-2302.12616».ccdf_oobGainOffset_lt_fin_zero`
- `Papers.«arxiv-2302.12616».pathLoss`,
  `Papers.«arxiv-2302.12616».sectionIV_benchmark_verification`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v1`):
  - Section III (`\label{sec:OOB_perf_analysis}`), Equations `\label{eq:aux_RV_defn}`,
    `\label{eq:snr_offset}`, and Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`):
    `ccdf_oobGainWithIRS_le_of_le`, `ccdf_oobGainWithoutIRS_le_oobGainWithIRS`,
    `exists_isCoupling_oobGainWithIRS_of_le`, `ccdf_oobGainOffset_le_of_pos_le_nonneg`,
    `ccdf_oobGainOffset_lt_fin_zero`.
  - Section IV (`\label{sec:numerical_results}`), line 215: `pathLoss`,
    `sectionIV_benchmark_verification`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2302_12616

/-! ### 1. Exact Conditional Gaussian Laws for Fixed $\mathbf{f}^Y$ -/

section ConditionalGaussian

/-- For any fixed vector $\mathbf{f} : \mathrm{Fin}\,N \to \mathbb{C}$ and $0 \le \beta_g$, the
linear combination $\mathbf{g} \mapsto \sum_{n=1}^N f_n g_n$ pushes
`complexGaussianVecLaw N β_g` forward to `complexGaussianLaw (β_g * ∑ n, ‖f n‖ ^ 2)`. -/
theorem map_sum_mul_complexGaussianVecLaw {N : ℕ} (f : Fin N → ℂ) {β_g : ℝ} (hβ_g : 0 ≤ β_g) :
    (complexGaussianVecLaw N β_g).map (fun g : Fin N → ℂ ↦ ∑ n : Fin N, f n * g n) =
      complexGaussianLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2) := by
  let A : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ n ↦ f n
  have hC := posSemidef_complex_smul_one (ι := Fin N) hβ_g
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC A 0
  have hcov : A * ((β_g : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Aᴴ =
      (((β_g * ∑ n : Fin N, ‖f n‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext i j
    fin_cases i
    fin_cases j
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
      Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rw [complexGaussianLaw_def, ← haff, complexGaussianVecLaw_def,
    Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
  congr 1
  funext g
  simp [A, Matrix.mulVec, dotProduct]

/-- The sum of independent $\mathcal{CN}(0, \sigma_1)$ and $\mathcal{CN}(0, \sigma_2)$ random
variables ($0 \le \sigma_1, \sigma_2$) has law $\mathcal{CN}(0, \sigma_1 + \sigma_2)$. -/
theorem map_add_complexGaussianLaw {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)).map (fun p : ℂ × ℂ ↦ p.1 + p.2) =
      complexGaussianLaw (σ₁ + σ₂) := by
  let μ2 : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1
  have hμ2_pi : μ2 = Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) :=
    properComplexGaussianMeasure_zero_one_eq_pi (Fin 2)
  let scalePair : (Fin 2 → ℂ) → ℂ × ℂ := fun z ↦
    ((Real.sqrt σ₁ : ℂ) * z 0, (Real.sqrt σ₂ : ℂ) * z 1)
  have hscale_map : μ2.map scalePair = (complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂) := by
    rw [complexGaussianLaw_eq_map_sqrt_mul hσ₁, complexGaussianLaw_eq_map_sqrt_mul hσ₂]
    have hind01 : IndepFun (fun z : Fin 2 → ℂ ↦ z 0) (fun z : Fin 2 → ℂ ↦ z 1) μ2 := by
      rw [hμ2_pi]
      exact (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)
    have h0 : HasLaw (fun z : Fin 2 → ℂ ↦ (Real.sqrt σ₁ : ℂ) * z 0)
        (stdComplexGaussianMeasure.map fun w ↦ (Real.sqrt σ₁ : ℂ) * w) μ2 := by
      have heval : HasLaw (fun z : Fin 2 → ℂ ↦ z 0) stdComplexGaussianMeasure μ2 := by
        rw [hμ2_pi]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 0).hasLaw
      exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ (Real.sqrt σ₁ : ℂ) * w).aemeasurable
        rfl).fun_comp heval
    have h1 : HasLaw (fun z : Fin 2 → ℂ ↦ (Real.sqrt σ₂ : ℂ) * z 1)
        (stdComplexGaussianMeasure.map fun w ↦ (Real.sqrt σ₂ : ℂ) * w) μ2 := by
      have heval : HasLaw (fun z : Fin 2 → ℂ ↦ z 1) stdComplexGaussianMeasure μ2 := by
        rw [hμ2_pi]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 1).hasLaw
      exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ (Real.sqrt σ₂ : ℂ) * w).aemeasurable
        rfl).fun_comp heval
    exact (hind01.comp (φ := fun w : ℂ ↦ (Real.sqrt σ₁ : ℂ) * w)
      (ψ := fun w : ℂ ↦ (Real.sqrt σ₂ : ℂ) * w) (by fun_prop) (by fun_prop)
      |>.hasLaw_prod h0 h1).map_eq
  rw [← hscale_map, Measure.map_map (by fun_prop) (by fun_prop)]
  let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(Real.sqrt σ₁ : ℂ), (Real.sqrt σ₂ : ℂ)]]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)) A 0
  have hcov : A * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Aᴴ =
      (((σ₁ + σ₂ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hσ₁, Real.mul_self_sqrt hσ₂]
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rw [complexGaussianLaw_def, ← haff, Measure.map_map (measurable_pi_apply 0) (by fun_prop)]
  congr 1
  funext z
  simp [A, scalePair, dotProduct, Fin.sum_univ_two]

/-- Conditional on a fixed BS-to-IRS vector $\mathbf{f} : \mathrm{Fin}\,N \to \mathbb{C}$, the
exact OOB channel power gain `(h_d, g) ↦ oobGainWithIRS h_d f g` has exponential law
`expMeasure (β_d + β_g * ∑ n, ‖f n‖ ^ 2)⁻¹` for $0 < \beta_d$ and $0 \le \beta_g$. -/
theorem map_oobGainWithIRS_of_fixed_f {N : ℕ} (f : Fin N → ℂ) {β_d β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_g : 0 ≤ β_g) :
    ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g)).map
      (fun p : ℂ × (Fin N → ℂ) ↦ oobGainWithIRS p.1 f p.2) =
      expMeasure (β_d + β_g * ∑ n : Fin N, ‖f n‖ ^ 2)⁻¹ := by
  let μ := (complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g)
  have hW : 0 ≤ β_g * ∑ n : Fin N, ‖f n‖ ^ 2 :=
    mul_nonneg hβ_g (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum_law : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ ∑ n : Fin N, f n * p.2 n)
      (complexGaussianLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2)) μ := by
    have h2 : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ p.2) (complexGaussianVecLaw N β_g) μ :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    have hmeas : Measurable fun g : Fin N → ℂ ↦ ∑ n : Fin N, f n * g n := by fun_prop
    exact (HasLaw.mk hmeas.aemeasurable
      (map_sum_mul_complexGaussianVecLaw f hβ_g)).fun_comp h2
  have hhd_law : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ p.1) (complexGaussianLaw β_d) μ :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hind : IndepFun (fun p : ℂ × (Fin N → ℂ) ↦ ∑ n : Fin N, f n * p.2 n)
      (fun p : ℂ × (Fin N → ℂ) ↦ p.1) μ := by
    have hfst_snd : IndepFun (fun p : ℂ × (Fin N → ℂ) ↦ p.1)
        (fun p : ℂ × (Fin N → ℂ) ↦ p.2) μ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
        measure_univ, measure_univ, one_smul, one_smul]
      exact Measure.map_id
    exact hfst_snd.symm.comp (φ := fun g : Fin N → ℂ ↦ ∑ n : Fin N, f n * g n) (ψ := id)
      (by fun_prop) measurable_id
  have hpair := hind.hasLaw_prod hsum_law hhd_law
  have hadd : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ (∑ n : Fin N, f n * p.2 n) + p.1)
      (complexGaussianLaw (β_g * (∑ n : Fin N, ‖f n‖ ^ 2) + β_d)) μ :=
    (HasLaw.mk (by fun_prop : Measurable fun q : ℂ × ℂ ↦ q.1 + q.2).aemeasurable
      (map_add_complexGaussianLaw hW hβ_d.le)).fun_comp hpair
  have hpos : 0 < β_g * (∑ n : Fin N, ‖f n‖ ^ 2) + β_d := add_pos_of_nonneg_of_pos hW hβ_d
  have hsq := hasLaw_norm_sq_complexGaussianLaw_of_pos hadd hpos
  simpa only [oobGainWithIRS_def, add_comm] using hsq.map_eq

/-- Conditional on a fixed BS-to-IRS vector $\mathbf{f} : \mathrm{Fin}\,N \to \mathbb{C}$ with
$0 < \beta_g \sum_{n=1}^N \|f_n\|^2$ and $0 < \beta_d$, the exact OOB gain difference
`(h_d, g) ↦ oobGainWithIRS h_d f g - oobGainWithoutIRS h_d` has law
`correlatedGainOffsetLaw (β_g * ∑ n, ‖f n‖ ^ 2) β_d`. -/
theorem map_oobGainDiff_of_fixed_f {N : ℕ} (f : Fin N → ℂ) {β_d β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_g : 0 ≤ β_g) (hW : 0 < β_g * ∑ n : Fin N, ‖f n‖ ^ 2) :
    ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g)).map
      (fun p : ℂ × (Fin N → ℂ) ↦ oobGainWithIRS p.1 f p.2 - oobGainWithoutIRS p.1) =
      correlatedGainOffsetLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2) β_d := by
  let μ := (complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g)
  have hsum_law : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ ∑ n : Fin N, f n * p.2 n)
      (complexGaussianLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2)) μ := by
    have h2 : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ p.2) (complexGaussianVecLaw N β_g) μ :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    have hmeas : Measurable fun g : Fin N → ℂ ↦ ∑ n : Fin N, f n * g n := by fun_prop
    exact (HasLaw.mk hmeas.aemeasurable
      (map_sum_mul_complexGaussianVecLaw f hβ_g)).fun_comp h2
  have hhd_law : HasLaw (fun p : ℂ × (Fin N → ℂ) ↦ p.1) (complexGaussianLaw β_d) μ :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hind : IndepFun (fun p : ℂ × (Fin N → ℂ) ↦ ∑ n : Fin N, f n * p.2 n)
      (fun p : ℂ × (Fin N → ℂ) ↦ p.1) μ := by
    have hfst_snd : IndepFun (fun p : ℂ × (Fin N → ℂ) ↦ p.1)
        (fun p : ℂ × (Fin N → ℂ) ↦ p.2) μ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
        measure_univ, measure_univ, one_smul, one_smul]
      exact Measure.map_id
    exact hfst_snd.symm.comp (φ := fun g : Fin N → ℂ ↦ ∑ n : Fin N, f n * g n) (ψ := id)
      (by fun_prop) measurable_id
  have hlaw := hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw hW hβ_d hsum_law hhd_law hind
  simpa only [oobGainWithIRS_def, oobGainWithoutIRS_def] using hlaw.map_eq

end ConditionalGaussian

/-! ### 2. Exact Finite-$N$ Stochastic Dominance of OOB Channel Power Gains -/

section ExactFiniteNDominance

/-- Exact finite-$N$ probability law of the OOB channel power gain `oobGainWithIRS` under
independent Rayleigh fading $h_{d,q} \sim \mathcal{CN}(0, \beta_d)$,
$\mathbf{f}^Y \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$, and
$\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$. -/
noncomputable def oobGainWithIRSLaw (N : ℕ) (β_d β_f β_g : ℝ) : Measure ℝ :=
  ((complexGaussianVecLaw N β_f).prod
    ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g))).map
      fun q ↦ oobGainWithIRS q.2.1 q.1 q.2.2

theorem oobGainWithIRSLaw_def (N : ℕ) (β_d β_f β_g : ℝ) :
    oobGainWithIRSLaw N β_d β_f β_g =
      ((complexGaussianVecLaw N β_f).prod
        ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g))).map
          fun q ↦ oobGainWithIRS q.2.1 q.1 q.2.2 := by rfl

instance isProbabilityMeasure_oobGainWithIRSLaw (N : ℕ) (β_d β_f β_g : ℝ) :
    IsProbabilityMeasure (oobGainWithIRSLaw N β_d β_f β_g) := by
  rw [oobGainWithIRSLaw_def]
  have hmeas : Measurable (fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
      oobGainWithIRS q.2.1 q.1 q.2.2) := by
    simp only [oobGainWithIRS_def]
    fun_prop
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma map_restrict_complexGaussianVecLaw {N M : ℕ} (hNM : N ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (complexGaussianVecLaw M β).map (fun z : Fin M → ℂ ↦ fun n : Fin N ↦ z (Fin.castLE hNM n)) =
      complexGaussianVecLaw N β := by
  have hC := posSemidef_complex_smul_one (ι := Fin M) hβ
  have hc := map_comp_properComplexGaussianMeasure (0 : Fin M → ℂ) hC (Fin.castLE hNM)
  have hsub : (((β : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).submatrix
      (Fin.castLE hNM) (Fin.castLE hNM) =
      (β : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.castLE_inj]
  rw [show (0 : Fin M → ℂ) ∘ Fin.castLE hNM = 0 from rfl, hsub] at hc
  simpa only [complexGaussianVecLaw_def, Function.comp_def] using hc

private lemma expMeasure_Ici_mono {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) (z : ℝ) :
    expMeasure μ₁⁻¹ (Set.Ici z) ≤ expMeasure μ₂⁻¹ (Set.Ici z) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hle
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hμ₁)
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hμ₂)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure μ₁⁻¹) (Set.Ici z)),
    ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure μ₂⁻¹) (Set.Ici z))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← measureReal_def, ← measureReal_def, ← measureCCDF_def, ← measureCCDF_def,
    measureCCDF_eq_one_sub_cdf, measureCCDF_eq_one_sub_cdf,
    cdf_expMeasure_eq (inv_pos.mpr hμ₁) z, cdf_expMeasure_eq (inv_pos.mpr hμ₂) z]
  split_ifs with hz
  · have hrate : μ₂⁻¹ ≤ μ₁⁻¹ := inv_anti₀ hμ₁ hle
    have hexp : Real.exp (-(μ₁⁻¹ * z)) ≤ Real.exp (-(μ₂⁻¹ * z)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hz))
    linarith
  · exact le_rfl

/-- **Exact Finite-$N$ Channel Gain Stochastic Dominance (Measure Form)**:
for all $N \le M$, $0 < \beta_d$, $0 \le \beta_f$, $0 \le \beta_g$, and every $z \in \mathbb{R}$,
`measureCCDF (oobGainWithIRSLaw N β_d β_f β_g) z ≤ measureCCDF (oobGainWithIRSLaw M β_d β_f β_g) z`.
-/
theorem measureCCDF_oobGainWithIRSLaw_le_of_le {N M : ℕ} (hNM : N ≤ M) {β_d β_f β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) (z : ℝ) :
    measureCCDF (oobGainWithIRSLaw N β_d β_f β_g) z ≤
      measureCCDF (oobGainWithIRSLaw M β_d β_f β_g) z := by
  rw [measureCCDF_def, measureCCDF_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hval (k : ℕ) : oobGainWithIRSLaw k β_d β_f β_g (Set.Ici z) =
      ∫⁻ f : Fin k → ℂ,
        expMeasure (β_d + β_g * ∑ n : Fin k, ‖f n‖ ^ 2)⁻¹ (Set.Ici z)
        ∂complexGaussianVecLaw k β_f := by
    rw [oobGainWithIRSLaw_def]
    have hmeas : Measurable (fun q : (Fin k → ℂ) × (ℂ × (Fin k → ℂ)) ↦
        oobGainWithIRS q.2.1 q.1 q.2.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    rw [Measure.map_apply hmeas measurableSet_Ici,
      Measure.prod_apply (hmeas measurableSet_Ici)]
    refine lintegral_congr fun f ↦ ?_
    have hfm : Measurable (fun p : ℂ × (Fin k → ℂ) ↦ oobGainWithIRS p.1 f p.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    rw [← map_oobGainWithIRS_of_fixed_f f hβ_d hβ_g, Measure.map_apply hfm measurableSet_Ici]
    rfl
  rw [hval N, hval M, ← map_restrict_complexGaussianVecLaw hNM hβ_f]
  have hmeas_int : Measurable (fun f : Fin N → ℂ ↦
      expMeasure (β_d + β_g * ∑ n : Fin N, ‖f n‖ ^ 2)⁻¹ (Set.Ici z)) := by
    have hmeas_set : MeasurableSet
        ((fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦ oobGainWithIRS q.2.1 q.1 q.2.2) ⁻¹'
          Set.Ici z) := by
      refine measurableSet_Ici.preimage ?_
      simp only [oobGainWithIRS_def]
      fun_prop
    have hprod := measurable_measure_prodMk_left
      (ν := (complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g)) hmeas_set
    have heq : (fun f : Fin N → ℂ ↦
        ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g))
          (Prod.mk f ⁻¹' ((fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
            oobGainWithIRS q.2.1 q.1 q.2.2) ⁻¹' Set.Ici z))) =
        fun f : Fin N → ℂ ↦
          expMeasure (β_d + β_g * ∑ n : Fin N, ‖f n‖ ^ 2)⁻¹ (Set.Ici z) := by
      funext f
      have hfm : Measurable (fun p : ℂ × (Fin N → ℂ) ↦ oobGainWithIRS p.1 f p.2) := by
        simp only [oobGainWithIRS_def]
        fun_prop
      rw [← map_oobGainWithIRS_of_fixed_f f hβ_d hβ_g, Measure.map_apply hfm measurableSet_Ici]
      rfl
    rwa [heq] at hprod
  rw [lintegral_map hmeas_int (by fun_prop)]
  refine lintegral_mono fun f ↦ ?_
  have hsum_le : ∑ n : Fin N, ‖f (Fin.castLE hNM n)‖ ^ 2 ≤ ∑ m : Fin M, ‖f m‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun m ↦ ‖f m‖ ^ 2) (g := Fin.castLE hNM)
      (fun a _ b _ h ↦ Fin.castLE_injective hNM h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ sq_nonneg ‖f m‖
  have hμ₁ : 0 < β_d + β_g * ∑ n : Fin N, ‖f (Fin.castLE hNM n)‖ ^ 2 :=
    add_pos_of_pos_of_nonneg hβ_d (mul_nonneg hβ_g (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact expMeasure_Ici_mono hμ₁ (by linarith [mul_le_mul_of_nonneg_left hsum_le hβ_g]) z

/-- **Exact Finite-$N$ OOB Channel Gain Stochastic Dominance (Random-Variable Form)**:
without any Gaussian approximation, for independent Rayleigh fading channels with $N \le M$,
$0 < \beta_d$, $0 \le \beta_f$, $0 \le \beta_g$, and every $z \in \mathbb{R}$,
$\mathbb{P}(|h_{1,q}^{(N)}|^2 \ge z) \le \mathbb{P}(|h_{1,q}^{(M)}|^2 \ge z)$. -/
theorem ccdf_oobGainWithIRS_le_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N M : ℕ} (hNM : N ≤ M) {β_d β_f β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g)
    {h_dN : Ω → ℂ} {fN gN : Ω → Fin N → ℂ}
    (hhN : HasLaw h_dN (complexGaussianLaw β_d) P)
    (hfN : HasLaw fN (complexGaussianVecLaw N β_f) P)
    (hgN : HasLaw gN (complexGaussianVecLaw N β_g) P)
    (hind_dgN : IndepFun h_dN gN P)
    (hind_fN : IndepFun fN (fun ω ↦ (h_dN ω, gN ω)) P)
    {h_dM : Ω → ℂ} {fM gM : Ω → Fin M → ℂ}
    (hhM : HasLaw h_dM (complexGaussianLaw β_d) P)
    (hfM : HasLaw fM (complexGaussianVecLaw M β_f) P)
    (hgM : HasLaw gM (complexGaussianVecLaw M β_g) P)
    (hind_dgM : IndepFun h_dM gM P)
    (hind_fM : IndepFun fM (fun ω ↦ (h_dM ω, gM ω)) P) (z : ℝ) :
    ccdf P (fun ω ↦ oobGainWithIRS (h_dN ω) (fN ω) (gN ω)) z ≤
      ccdf P (fun ω ↦ oobGainWithIRS (h_dM ω) (fM ω) (gM ω)) z := by
  let _ : IsProbabilityMeasure P := hhN.isProbabilityMeasure
  have hlawN : HasLaw (fun ω ↦ oobGainWithIRS (h_dN ω) (fN ω) (gN ω))
      (oobGainWithIRSLaw N β_d β_f β_g) P := by
    have hjoint := hind_fN.hasLaw_prod hfN (hind_dgN.hasLaw_prod hhN hgN)
    have hmeas : Measurable (fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
        oobGainWithIRS q.2.1 q.1 q.2.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  have hlawM : HasLaw (fun ω ↦ oobGainWithIRS (h_dM ω) (fM ω) (gM ω))
      (oobGainWithIRSLaw M β_d β_f β_g) P := by
    have hjoint := hind_fM.hasLaw_prod hfM (hind_dgM.hasLaw_prod hhM hgM)
    have hmeas : Measurable (fun q : (Fin M → ℂ) × (ℂ × (Fin M → ℂ)) ↦
        oobGainWithIRS q.2.1 q.1 q.2.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  rw [HasLaw.ccdf_eq_measureCCDF hlawN, HasLaw.ccdf_eq_measureCCDF hlawM]
  exact measureCCDF_oobGainWithIRSLaw_le_of_le hNM hβ_d hβ_f hβ_g z

private lemma map_proj_fin_zero_norm_sq {β_d β_f β_g : ℝ} (hβ_d : 0 < β_d) :
    ((complexGaussianVecLaw 0 β_f).prod
      ((complexGaussianLaw β_d).prod (complexGaussianVecLaw 0 β_g))).map
        (fun q ↦ ‖q.2.1‖ ^ 2) = expMeasure β_d⁻¹ := by
  have hcomp : (fun q : (Fin 0 → ℂ) × (ℂ × (Fin 0 → ℂ)) ↦ ‖q.2.1‖ ^ 2) =
      (fun w : ℂ ↦ ‖w‖ ^ 2) ∘ fun q ↦ q.2.1 := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hproj : ((complexGaussianVecLaw 0 β_f).prod
      ((complexGaussianLaw β_d).prod (complexGaussianVecLaw 0 β_g))).map (fun q ↦ q.2.1) =
      complexGaussianLaw β_d := by
    rw [show (fun q : (Fin 0 → ℂ) × (ℂ × (Fin 0 → ℂ)) ↦ q.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hproj, map_norm_sq_complexGaussianLaw_of_pos hβ_d]

/-- **Exact Proof of Proposition 1, Second Sentence (`\label{prop:stochastic_dominance_sub_6}`)**:
without any Gaussian approximation, for every $N \in \mathbb{N}$ and every $z \in \mathbb{R}$,
the OOB channel power gain in the presence of an $N$-element IRS (`oobGainWithIRS`) stochastically
dominates the OOB channel power gain in its absence (`oobGainWithoutIRS`). -/
theorem ccdf_oobGainWithoutIRS_le_oobGainWithIRS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {β_d β_f β_g : ℝ} (hβ_d : 0 < β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ}
    (hh : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_dg : IndepFun h_d g P)
    (hind_f : IndepFun f (fun ω ↦ (h_d ω, g ω)) P) (z : ℝ) :
    ccdf P (fun ω ↦ oobGainWithoutIRS (h_d ω)) z ≤
      ccdf P (fun ω ↦ oobGainWithIRS (h_d ω) (f ω) (g ω)) z := by
  let _ : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hlaw0 : HasLaw (fun ω ↦ oobGainWithoutIRS (h_d ω)) (expMeasure β_d⁻¹) P := by
    simpa only [oobGainWithoutIRS_def] using hasLaw_norm_sq_complexGaussianLaw_of_pos hh hβ_d
  have hlaw0_eq : oobGainWithIRSLaw 0 β_d β_f β_g = expMeasure β_d⁻¹ := by
    rw [oobGainWithIRSLaw_def]
    have hfun : (fun q : (Fin 0 → ℂ) × (ℂ × (Fin 0 → ℂ)) ↦ oobGainWithIRS q.2.1 q.1 q.2.2) =
        fun q ↦ ‖q.2.1‖ ^ 2 := by
      funext q
      simp [oobGainWithoutIRS_def]
    rw [hfun]
    exact map_proj_fin_zero_norm_sq hβ_d
  have hlawN : HasLaw (fun ω ↦ oobGainWithIRS (h_d ω) (f ω) (g ω))
      (oobGainWithIRSLaw N β_d β_f β_g) P := by
    have hjoint := hind_f.hasLaw_prod hf (hind_dg.hasLaw_prod hh hg)
    have hmeas : Measurable (fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
        oobGainWithIRS q.2.1 q.1 q.2.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  rw [HasLaw.ccdf_eq_measureCCDF hlaw0, ← hlaw0_eq, HasLaw.ccdf_eq_measureCCDF hlawN]
  exact measureCCDF_oobGainWithIRSLaw_le_of_le (Nat.zero_le N) hβ_d hβ_f hβ_g z

/-- Almost-surely ordered coupling for the exact finite-$N$ OOB channel power gain laws for all
$N \le M$ (including $N = 0$). -/
theorem exists_isCoupling_oobGainWithIRS_of_le {N M : ℕ} (hNM : N ≤ M) {β_d β_f β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    ∃ γ : Measure (ℝ × ℝ),
      TauCeti.IsCoupling γ (oobGainWithIRSLaw N β_d β_f β_g)
        (oobGainWithIRSLaw M β_d β_f β_g) ∧ ∀ᵐ w ∂γ, w.1 ≤ w.2 := by
  refine (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le
    (oobGainWithIRSLaw N β_d β_f β_g) (oobGainWithIRSLaw M β_d β_f β_g)).mpr fun z ↦ ?_
  -- `oobGainWithIRSLaw` is atomless because conditional on f it is an exponential law
  have hnull (k : ℕ) : NullSingletonClass (oobGainWithIRSLaw k β_d β_f β_g) := by
    refine ⟨fun x ↦ ?_⟩
    rw [oobGainWithIRSLaw_def]
    have hmeas : Measurable (fun q : (Fin k → ℂ) × (ℂ × (Fin k → ℂ)) ↦
        oobGainWithIRS q.2.1 q.1 q.2.2) := by
      simp only [oobGainWithIRS_def]
      fun_prop
    rw [Measure.map_apply hmeas (measurableSet_singleton x),
      Measure.prod_apply (hmeas (measurableSet_singleton x))]
    have hzero : ∀ f : Fin k → ℂ,
        ((complexGaussianLaw β_d).prod (complexGaussianVecLaw k β_g))
          (Prod.mk f ⁻¹' ((fun q ↦ oobGainWithIRS q.2.1 q.1 q.2.2) ⁻¹' {x})) = 0 := by
      intro f
      have hfm : Measurable (fun p : ℂ × (Fin k → ℂ) ↦ oobGainWithIRS p.1 f p.2) := by
        simp only [oobGainWithIRS_def]
        fun_prop
      have hmap := map_oobGainWithIRS_of_fixed_f f hβ_d hβ_g
      have hpt : expMeasure (β_d + β_g * ∑ n : Fin k, ‖f n‖ ^ 2)⁻¹ {x} = 0 := measure_singleton x
      rw [← hmap, Measure.map_apply hfm (measurableSet_singleton x)] at hpt
      exact hpt
    simp_rw [hzero, lintegral_zero]
  have _ := hnull N
  have _ := hnull M
  have hccdf := measureCCDF_oobGainWithIRSLaw_le_of_le hNM hβ_d hβ_f hβ_g z
  rw [measureCCDF_eq_one_sub_cdf, measureCCDF_eq_one_sub_cdf] at hccdf
  linarith

end ExactFiniteNDominance

/-! ### 3. Exact Finite-$N$ OOB Gain Offset: Monotonicity on $[0, \infty)$ & $N = 0$ Disproof -/

section ExactFiniteNOffset

/-- Exact finite-$N$ probability law of the OOB channel gain offset $Z_N^{(Y)}$ (`oobGainOffset`,
Equation `\label{eq:snr_offset}`) under independent Rayleigh fading. -/
noncomputable def oobGainOffsetExactLaw (N : ℕ) (β_d β_f β_g : ℝ) : Measure ℝ :=
  ((complexGaussianVecLaw N β_f).prod
    ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g))).map
      fun q ↦ oobGainOffset q.2.1 q.1 q.2.2

theorem oobGainOffsetExactLaw_def (N : ℕ) (β_d β_f β_g : ℝ) :
    oobGainOffsetExactLaw N β_d β_f β_g =
      ((complexGaussianVecLaw N β_f).prod
        ((complexGaussianLaw β_d).prod (complexGaussianVecLaw N β_g))).map
          fun q ↦ oobGainOffset q.2.1 q.1 q.2.2 := by rfl

instance isProbabilityMeasure_oobGainOffsetExactLaw (N : ℕ) (β_d β_f β_g : ℝ) :
    IsProbabilityMeasure (oobGainOffsetExactLaw N β_d β_f β_g) := by
  rw [oobGainOffsetExactLaw_def]
  have hmeas : Measurable (fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
      oobGainOffset q.2.1 q.1 q.2.2) := by
    simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
    fun_prop
  exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma ae_sum_norm_sq_pos_complexGaussianVecLaw {N : ℕ} (hN : 0 < N)
    {β_f : ℝ} (hβ_f : 0 < β_f) :
    ∀ᵐ f ∂complexGaussianVecLaw N β_f, 0 < ∑ n : Fin N, ‖f n‖ ^ 2 := by
  let i0 : Fin N := ⟨0, hN⟩
  have hnull : complexGaussianVecLaw N β_f {f : Fin N → ℂ | ‖f i0‖ ^ 2 = 0} = 0 := by
    have hmap : (complexGaussianVecLaw N β_f).map (fun f : Fin N → ℂ ↦ ‖f i0‖ ^ 2) =
        expMeasure β_f⁻¹ := by
      have hnorm_meas : Measurable fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop
      rw [show (fun f : Fin N → ℂ ↦ ‖f i0‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun f ↦ f i0 from rfl,
        ← Measure.map_map hnorm_meas (measurable_pi_apply i0),
        map_eval_complexGaussianVecLaw N hβ_f.le i0,
        map_norm_sq_complexGaussianLaw_of_pos hβ_f]
    have hpt : expMeasure β_f⁻¹ {0} = 0 := measure_singleton 0
    rw [← hmap, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at hpt
    exact hpt
  have hae : ∀ᵐ f ∂complexGaussianVecLaw N β_f, ‖f i0‖ ^ 2 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hae] with f hf
  have hpos : 0 < ‖f i0‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hf.symm
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun n _ ↦ sq_nonneg ‖f n‖) (Finset.mem_univ i0))

/-- **Exact Positive Half-Line Monotonicity of $Z_N^{(Y)}$**:
for all $0 < N \le M$, $\beta_d > 0$, $\beta_f > 0$, $\beta_g > 0$, and all $z \ge 0$, the exact
finite-$N$ CCDF of $Z_N^{(Y)}$ (`oobGainOffsetExactLaw`) is non-decreasing in $N$. -/
theorem measureCCDF_oobGainOffsetExactLaw_le_of_pos_le_nonneg {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {β_d β_f β_g z : ℝ} (hβ_d : 0 < β_d) (hβ_f : 0 < β_f) (hβ_g : 0 < β_g) (hz : 0 ≤ z) :
    measureCCDF (oobGainOffsetExactLaw N β_d β_f β_g) z ≤
      measureCCDF (oobGainOffsetExactLaw M β_d β_f β_g) z := by
  rw [measureCCDF_def, measureCCDF_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  have hval (k : ℕ) (hk : 0 < k) : oobGainOffsetExactLaw k β_d β_f β_g (Set.Ici z) =
      ∫⁻ f : Fin k → ℂ,
        correlatedGainOffsetLaw (β_g * ∑ n : Fin k, ‖f n‖ ^ 2) β_d (Set.Ici z)
        ∂complexGaussianVecLaw k β_f := by
    rw [oobGainOffsetExactLaw_def]
    have hmeas : Measurable (fun q : (Fin k → ℂ) × (ℂ × (Fin k → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) := by
      simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    rw [Measure.map_apply hmeas measurableSet_Ici, Measure.prod_apply (hmeas measurableSet_Ici)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sum_norm_sq_pos_complexGaussianVecLaw hk hβ_f] with f hf
    have hW : 0 < β_g * ∑ n : Fin k, ‖f n‖ ^ 2 := mul_pos hβ_g hf
    have hfm : Measurable (fun p : ℂ × (Fin k → ℂ) ↦
        oobGainWithIRS p.1 f p.2 - oobGainWithoutIRS p.1) := by
      simp only [oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    have hpre : Prod.mk f ⁻¹' ((fun q : (Fin k → ℂ) × (ℂ × (Fin k → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) ⁻¹' Set.Ici z) =
        (fun p : ℂ × (Fin k → ℂ) ↦ oobGainWithIRS p.1 f p.2 - oobGainWithoutIRS p.1) ⁻¹'
          Set.Ici z := by
      ext p
      simp [oobGainOffset_of_ne_zero (by omega : k ≠ 0)]
    rw [hpre, ← map_oobGainDiff_of_fixed_f f hβ_d hβ_g.le hW,
      Measure.map_apply hfm measurableSet_Ici]
  have hM : 0 < M := lt_of_lt_of_le hN hNM
  rw [hval N hN, hval M hM, ← map_restrict_complexGaussianVecLaw hNM hβ_f.le]
  have hmeas_g : Measurable (fun f : Fin N → ℂ ↦
      correlatedGainOffsetLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2) β_d (Set.Ici z)) := by
    have hmeas_w : Measurable (fun f : Fin N → ℂ ↦ β_g * ∑ n : Fin N, ‖f n‖ ^ 2) := by fun_prop
    have hmeas_param : Measurable (fun W : ℝ ↦
        ((0 : ℝ), ((correlatedGainOffsetNegScale W β_d)⁻¹,
          (correlatedGainOffsetPosScale W β_d)⁻¹))) := by
      simp only [correlatedGainOffsetNegScale_def, correlatedGainOffsetPosScale_def]
      fun_prop
    have hmeas_law : Measurable (fun f : Fin N → ℂ ↦
        correlatedGainOffsetLaw (β_g * ∑ n : Fin N, ‖f n‖ ^ 2) β_d) := by
      have hcomp := measurable_asymmetricLaplaceMeasure.comp (hmeas_param.comp hmeas_w)
      simpa only [Function.comp_def, correlatedGainOffsetLaw_def] using hcomp
    exact (Measure.measurable_coe measurableSet_Ici).comp hmeas_law
  rw [lintegral_map hmeas_g (by fun_prop)]
  refine lintegral_mono_ae ?_
  have hae_N : ∀ᵐ f ∂complexGaussianVecLaw M β_f,
      0 < ∑ n : Fin N, ‖f (Fin.castLE hNM n)‖ ^ 2 := by
    have h := ae_sum_norm_sq_pos_complexGaussianVecLaw hN hβ_f
    rw [← map_restrict_complexGaussianVecLaw hNM hβ_f.le] at h
    have hmeas_r : Measurable fun z : Fin M → ℂ ↦ fun n : Fin N ↦ z (Fin.castLE hNM n) := by
      fun_prop
    exact ae_of_ae_map hmeas_r.aemeasurable h
  filter_upwards [hae_N] with f hf
  set W₁ := β_g * ∑ n : Fin N, ‖f (Fin.castLE hNM n)‖ ^ 2
  set W₂ := β_g * ∑ m : Fin M, ‖f m‖ ^ 2
  have hW₁ : 0 < W₁ := mul_pos hβ_g hf
  have hW_le : W₁ ≤ W₂ := by
    refine mul_le_mul_of_nonneg_left ?_ hβ_g.le
    rw [← Finset.sum_image (f := fun m ↦ ‖f m‖ ^ 2) (g := Fin.castLE hNM)
      (fun a _ b _ h ↦ Fin.castLE_injective hNM h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun m ↦ sq_nonneg ‖f m‖
  rcases hW_le.eq_or_lt with heq | hlt
  · rw [heq]
  · have hW₂ : 0 < W₂ := hW₁.trans hlt
    let _ := isProbabilityMeasure_correlatedGainOffsetLaw hW₁ hβ_d
    let _ := isProbabilityMeasure_correlatedGainOffsetLaw hW₂ hβ_d
    rw [← ENNReal.ofReal_toReal (measure_ne_top (correlatedGainOffsetLaw W₁ β_d) (Set.Ici z)),
      ← ENNReal.ofReal_toReal (measure_ne_top (correlatedGainOffsetLaw W₂ β_d) (Set.Ici z))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := (measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg hW₁ hlt hβ_d hz).le
    simpa only [measureCCDF_def, measureReal_def] using hle

/-- **Random-Variable Exact Positive Half-Line Monotonicity of $Z_N^{(Y)}$**:
for independent Rayleigh fading channels with $0 < N \le M$, $\beta_d, \beta_f, \beta_g > 0$,
and $z \ge 0$, $\mathbb{P}(Z_N^{(Y)} \ge z) \le \mathbb{P}(Z_M^{(Y)} \ge z)$. -/
theorem ccdf_oobGainOffset_le_of_pos_le_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) {β_d β_f β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 < β_f) (hβ_g : 0 < β_g)
    {h_dN : Ω → ℂ} {fN gN : Ω → Fin N → ℂ}
    (hhN : HasLaw h_dN (complexGaussianLaw β_d) P)
    (hfN : HasLaw fN (complexGaussianVecLaw N β_f) P)
    (hgN : HasLaw gN (complexGaussianVecLaw N β_g) P)
    (hind_dgN : IndepFun h_dN gN P)
    (hind_fN : IndepFun fN (fun ω ↦ (h_dN ω, gN ω)) P)
    {h_dM : Ω → ℂ} {fM gM : Ω → Fin M → ℂ}
    (hhM : HasLaw h_dM (complexGaussianLaw β_d) P)
    (hfM : HasLaw fM (complexGaussianVecLaw M β_f) P)
    (hgM : HasLaw gM (complexGaussianVecLaw M β_g) P)
    (hind_dgM : IndepFun h_dM gM P)
    (hind_fM : IndepFun fM (fun ω ↦ (h_dM ω, gM ω)) P) {z : ℝ} (hz : 0 ≤ z) :
    ccdf P (fun ω ↦ oobGainOffset (h_dN ω) (fN ω) (gN ω)) z ≤
      ccdf P (fun ω ↦ oobGainOffset (h_dM ω) (fM ω) (gM ω)) z := by
  let _ : IsProbabilityMeasure P := hhN.isProbabilityMeasure
  have hlawN : HasLaw (fun ω ↦ oobGainOffset (h_dN ω) (fN ω) (gN ω))
      (oobGainOffsetExactLaw N β_d β_f β_g) P := by
    have hjoint := hind_fN.hasLaw_prod hfN (hind_dgN.hasLaw_prod hhN hgN)
    have hmeas : Measurable (fun q : (Fin N → ℂ) × (ℂ × (Fin N → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) := by
      simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  have hlawM : HasLaw (fun ω ↦ oobGainOffset (h_dM ω) (fM ω) (gM ω))
      (oobGainOffsetExactLaw M β_d β_f β_g) P := by
    have hjoint := hind_fM.hasLaw_prod hfM (hind_dgM.hasLaw_prod hhM hgM)
    have hmeas : Measurable (fun q : (Fin M → ℂ) × (ℂ × (Fin M → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) := by
      simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  rw [HasLaw.ccdf_eq_measureCCDF hlawN, HasLaw.ccdf_eq_measureCCDF hlawM]
  exact measureCCDF_oobGainOffsetExactLaw_le_of_pos_le_nonneg hN hNM hβ_d hβ_f hβ_g hz

private lemma oobGainOffsetExactLaw_zero_eq {β_d β_f β_g : ℝ} (hβ_d : 0 < β_d) :
    oobGainOffsetExactLaw 0 β_d β_f β_g = expMeasure β_d⁻¹ := by
  rw [oobGainOffsetExactLaw_def]
  have hfun : (fun q : (Fin 0 → ℂ) × (ℂ × (Fin 0 → ℂ)) ↦ oobGainOffset q.2.1 q.1 q.2.2) =
      fun q ↦ ‖q.2.1‖ ^ 2 := by
    funext q
    simp [oobGainOffset_fin_zero, oobGainWithoutIRS_def]
  rw [hfun]
  exact map_proj_fin_zero_norm_sq hβ_d

/-- **Erratum 1 Counterexample (Exact Finite-$N$ Rayleigh Channel Model at $N = 0$)**:
directly on the exact finite-$N$ Rayleigh fading model of Section II and Equation (11)
(`\label{eq:snr_offset}`), for every $M > 0$, $\beta_d > 0$, $\beta_f > 0$, $\beta_g > 0$, and
every $z \le 0$,
$$\bar{F}_{Z_M^{(Y)}}(z) < 1 = \bar{F}_{Z_0^{(Y)}}(z),$$
refuting Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`) at $N = 0$ without any
asymptotic or Gaussian approximation. -/
theorem measureCCDF_oobGainOffsetExactLaw_lt_zero {M : ℕ} (hM : 0 < M) {β_d β_f β_g z : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 < β_f) (hβ_g : 0 < β_g) (hz : z ≤ 0) :
    measureCCDF (oobGainOffsetExactLaw M β_d β_f β_g) z <
      measureCCDF (oobGainOffsetExactLaw 0 β_d β_f β_g) z := by
  rw [oobGainOffsetExactLaw_zero_eq hβ_d, measureCCDF_expMeasure_of_nonpos hβ_d hz, measureCCDF_def]
  have hmeas : Measurable (fun q : (Fin M → ℂ) × (ℂ × (Fin M → ℂ)) ↦
      oobGainOffset q.2.1 q.1 q.2.2) := by
    simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
    fun_prop
  have hval : oobGainOffsetExactLaw M β_d β_f β_g (Set.Ici z) =
      ∫⁻ f : Fin M → ℂ,
        correlatedGainOffsetLaw (β_g * ∑ n : Fin M, ‖f n‖ ^ 2) β_d (Set.Ici z)
        ∂complexGaussianVecLaw M β_f := by
    rw [oobGainOffsetExactLaw_def, Measure.map_apply hmeas measurableSet_Ici,
      Measure.prod_apply (hmeas measurableSet_Ici)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sum_norm_sq_pos_complexGaussianVecLaw hM hβ_f] with f hf
    have hW : 0 < β_g * ∑ n : Fin M, ‖f n‖ ^ 2 := mul_pos hβ_g hf
    have hfm : Measurable (fun p : ℂ × (Fin M → ℂ) ↦
        oobGainWithIRS p.1 f p.2 - oobGainWithoutIRS p.1) := by
      simp only [oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    have hpre : Prod.mk f ⁻¹' ((fun q : (Fin M → ℂ) × (ℂ × (Fin M → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) ⁻¹' Set.Ici z) =
        (fun p : ℂ × (Fin M → ℂ) ↦ oobGainWithIRS p.1 f p.2 - oobGainWithoutIRS p.1) ⁻¹'
          Set.Ici z := by
      ext p
      simp [oobGainOffset_of_ne_zero (by omega : M ≠ 0)]
    rw [hpre, ← map_oobGainDiff_of_fixed_f f hβ_d hβ_g.le hW,
      Measure.map_apply hfm measurableSet_Ici]
  have hlt1 : oobGainOffsetExactLaw M β_d β_f β_g (Set.Ici z) < 1 := by
    rw [hval]
    set g : (Fin M → ℂ) → ℝ≥0∞ := fun f ↦
      correlatedGainOffsetLaw (β_g * ∑ n : Fin M, ‖f n‖ ^ 2) β_d (Set.Ici z)
    have hmeas_g : Measurable g := by
      have hmeas_w : Measurable (fun f : Fin M → ℂ ↦ β_g * ∑ n : Fin M, ‖f n‖ ^ 2) := by fun_prop
      have hmeas_param : Measurable (fun W : ℝ ↦
          ((0 : ℝ), ((correlatedGainOffsetNegScale W β_d)⁻¹,
            (correlatedGainOffsetPosScale W β_d)⁻¹))) := by
        simp only [correlatedGainOffsetNegScale_def, correlatedGainOffsetPosScale_def]
        fun_prop
      have hmeas_law : Measurable (fun f : Fin M → ℂ ↦
          correlatedGainOffsetLaw (β_g * ∑ n : Fin M, ‖f n‖ ^ 2) β_d) := by
        have hcomp := measurable_asymmetricLaplaceMeasure.comp (hmeas_param.comp hmeas_w)
        simpa only [Function.comp_def, correlatedGainOffsetLaw_def] using hcomp
      exact (Measure.measurable_coe measurableSet_Ici).comp hmeas_law
    have hae_lt : ∀ᵐ f ∂complexGaussianVecLaw M β_f, g f < 1 := by
      filter_upwards [ae_sum_norm_sq_pos_complexGaussianVecLaw hM hβ_f] with f hf
      have hW : 0 < β_g * ∑ n : Fin M, ‖f n‖ ^ 2 := mul_pos hβ_g hf
      let _ := isProbabilityMeasure_correlatedGainOffsetLaw hW hβ_d
      have hstrict := measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero hW hβ_d hz
      rw [measureCCDF_expMeasure_of_nonpos hβ_d hz, measureCCDF_def, measureReal_def] at hstrict
      dsimp only [g]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hstrict
    have hsum_eq : (∫⁻ f, g f ∂complexGaussianVecLaw M β_f) +
        (∫⁻ f, (1 - g f) ∂complexGaussianVecLaw M β_f) = 1 := by
      rw [← lintegral_add_left hmeas_g]
      have hae_add : (fun f ↦ g f + (1 - g f)) =ᵐ[complexGaussianVecLaw M β_f]
          fun _ ↦ (1 : ℝ≥0∞) := by
        filter_upwards [hae_lt] with f hf
        exact add_tsub_cancel_of_le hf.le
      rw [lintegral_congr_ae hae_add]
      simp
    have hmeas_rem : Measurable fun f : Fin M → ℂ ↦ 1 - g f := measurable_const.sub hmeas_g
    have hpos_rem : 0 < ∫⁻ f, (1 - g f) ∂complexGaussianVecLaw M β_f := by
      rw [lintegral_pos_iff_support hmeas_rem]
      have hsub_pos : ∀ᵐ f ∂complexGaussianVecLaw M β_f, (1 - g f) ≠ 0 := by
        filter_upwards [hae_lt] with f hf
        exact (tsub_pos_of_lt hf).ne'
      have hcompl : (complexGaussianVecLaw M β_f) (Function.support fun f ↦ 1 - g f)ᶜ = 0 := by
        rw [show (Function.support fun f ↦ 1 - g f)ᶜ = {f | ¬ (1 - g f ≠ 0)} from rfl]
        rwa [← ae_iff]
      have huniv : (complexGaussianVecLaw M β_f) (Function.support fun f ↦ 1 - g f) = 1 := by
        have hm : MeasurableSet (Function.support fun f ↦ 1 - g f) :=
          measurableSet_support hmeas_rem
        have h := measure_add_measure_compl (μ := complexGaussianVecLaw M β_f) hm
        rw [hcompl, add_zero, measure_univ] at h
        exact h
      rw [huniv]
      exact zero_lt_one
    have hfin : ∫⁻ f, g f ∂complexGaussianVecLaw M β_f ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ f, g f ∂complexGaussianVecLaw M β_f
          ≤ (∫⁻ f, g f ∂complexGaussianVecLaw M β_f) +
            ∫⁻ f, (1 - g f) ∂complexGaussianVecLaw M β_f := le_self_add
        _ = 1 := hsum_eq
    calc ∫⁻ f, g f ∂complexGaussianVecLaw M β_f
        < (∫⁻ f, g f ∂complexGaussianVecLaw M β_f) +
          ∫⁻ f, (1 - g f) ∂complexGaussianVecLaw M β_f :=
          ENNReal.lt_add_right hfin hpos_rem.ne'
      _ = 1 := hsum_eq
  exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using hlt1)

/-- Random-variable form of `measureCCDF_oobGainOffsetExactLaw_lt_zero`: for any $M > 0$,
$\beta_d, \beta_f, \beta_g > 0$, and $z \le 0$, $\mathbb{P}(Z_M^{(Y)} \ge z) < 1 =
\mathbb{P}(Z_0^{(Y)} \ge z)$. -/
theorem ccdf_oobGainOffset_lt_fin_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 0 < M) {β_d β_f β_g : ℝ}
    (hβ_d : 0 < β_d) (hβ_f : 0 < β_f) (hβ_g : 0 < β_g)
    {h_d0 : Ω → ℂ} {f0 g0 : Ω → Fin 0 → ℂ}
    (hh0 : HasLaw h_d0 (complexGaussianLaw β_d) P)
    {h_dM : Ω → ℂ} {fM gM : Ω → Fin M → ℂ}
    (hhM : HasLaw h_dM (complexGaussianLaw β_d) P)
    (hfM : HasLaw fM (complexGaussianVecLaw M β_f) P)
    (hgM : HasLaw gM (complexGaussianVecLaw M β_g) P)
    (hind_dgM : IndepFun h_dM gM P)
    (hind_fM : IndepFun fM (fun ω ↦ (h_dM ω, gM ω)) P) {z : ℝ} (hz : z ≤ 0) :
    ccdf P (fun ω ↦ oobGainOffset (h_dM ω) (fM ω) (gM ω)) z <
      ccdf P (fun ω ↦ oobGainOffset (h_d0 ω) (f0 ω) (g0 ω)) z := by
  let _ : IsProbabilityMeasure P := hhM.isProbabilityMeasure
  have hlawM : HasLaw (fun ω ↦ oobGainOffset (h_dM ω) (fM ω) (gM ω))
      (oobGainOffsetExactLaw M β_d β_f β_g) P := by
    have hjoint := hind_fM.hasLaw_prod hfM (hind_dgM.hasLaw_prod hhM hgM)
    have hmeas : Measurable (fun q : (Fin M → ℂ) × (ℂ × (Fin M → ℂ)) ↦
        oobGainOffset q.2.1 q.1 q.2.2) := by
      simp only [oobGainOffset_def, oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    exact (HasLaw.mk hmeas.aemeasurable rfl).fun_comp hjoint
  have hlaw0 : HasLaw (fun ω ↦ oobGainOffset (h_d0 ω) (f0 ω) (g0 ω))
      (oobGainOffsetExactLaw 0 β_d β_f β_g) P := by
    rw [oobGainOffsetExactLaw_zero_eq hβ_d]
    simpa only [oobGainOffset_fin_zero, oobGainWithoutIRS_def] using
      hasLaw_norm_sq_complexGaussianLaw_of_pos hh0 hβ_d
  rw [HasLaw.ccdf_eq_measureCCDF hlawM, HasLaw.ccdf_eq_measureCCDF hlaw0]
  exact measureCCDF_oobGainOffsetExactLaw_lt_zero hM hβ_d hβ_f hβ_g hz

end ExactFiniteNOffset

/-! ### 4. Section IV (`\label{sec:numerical_results}`) Path-Loss Model and Benchmarks -/

section NumericalBenchmarks

/-- Distance-dependent link path-loss model $\beta = C_0 (d_0 / d)^\alpha$ where $C_0$ is the path
loss at the reference distance $d_0$, $d$ is the link distance, and $\alpha$ is the path-loss
exponent (Section IV `\label{sec:numerical_results}`, line 215). -/
noncomputable def pathLoss (C₀ d₀ d α : ℝ) : ℝ :=
  C₀ * (d₀ / d) ^ α

theorem pathLoss_def (C₀ d₀ d α : ℝ) :
    pathLoss C₀ d₀ d α = C₀ * (d₀ / d) ^ α := by rfl

theorem pathLoss_pos {C₀ d₀ d : ℝ} (hC₀ : 0 < C₀) (hd₀ : 0 < d₀) (hd : 0 < d) (α : ℝ) :
    0 < pathLoss C₀ d₀ d α := by
  rw [pathLoss_def]
  exact mul_pos hC₀ (Real.rpow_pos_of_pos (div_pos hd₀ hd) α)

/-- For $0 < C_0$, $0 < d_0 \le d$, and $\alpha_1 \le \alpha_2$, a larger path-loss exponent yields
a smaller path-loss factor $\beta$. -/
theorem pathLoss_anti_exponent {C₀ d₀ d α₁ α₂ : ℝ}
    (hC₀ : 0 < C₀) (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hα : α₁ ≤ α₂) :
    pathLoss C₀ d₀ d α₂ ≤ pathLoss C₀ d₀ d α₁ := by
  rw [pathLoss_def, pathLoss_def]
  have hdiv_pos : 0 < d₀ / d := div_pos hd₀ (hd₀.trans_le hd)
  have hdiv_le : d₀ / d ≤ 1 := (div_le_one (hd₀.trans_le hd)).mpr hd
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le hα) hC₀.le

/-- **Section IV Concrete Intended-Domain Benchmark Verification (`\label{sec:numerical_results}`,
lines 215–243)**:
In the Section IV 750 MHz cellular deployment ($d_0 = 1\;\mathrm{m}$, $C_0 = 10^{-3}$ i.e.
$-30\;\mathrm{dB}$, BS-Y at $(200, 0)$, IRS at $(0, 0)$, OOB UE at $(100, 100)$,
$d_{\mathrm{BS-IRS}} = 200\;\mathrm{m}$ with $\alpha = 1.5$,
$d_{\mathrm{IRS-UE}} = \sqrt{100^2 + 100^2}\;\mathrm{m}$ with $\alpha = 2$,
$d_{\mathrm{BS-UE}} = \sqrt{100^2 + 100^2}\;\mathrm{m}$ with $\alpha = 3$):
1. All path-loss factors $\beta_d, \beta_r, \tilde{\beta}$ are strictly positive.
2. At $N = 64$, $\bar{F}_{Z_{64}^{(Y)}}(0) > 1/2$, while $\bar{F}_{Z_{64}^{(Y)}}(0) < 1 =
   \bar{F}_{Z_0^{(Y)}}(0)$ (concrete Section IV witness of Erratum 1).
3. Increasing $N = 64 \to 256$ yields strict asymptotic dominance and an ordered coupling.
4. On the exact finite-$N$ Rayleigh model, the OOB channel power gain with $N = 64$ IRS elements
   stochastically dominates the gain without the IRS ($N = 0$), and $Z_{64}^{(Y)}$ has strictly
   smaller CCDF at $z = 0$ than $Z_0^{(Y)}$. -/
theorem sectionIV_benchmark_verification :
    let C₀ : ℝ := (10 : ℝ)⁻¹ ^ 3
    let d₀ : ℝ := 1
    let d_bs_irs : ℝ := 200
    let d_irs_ue : ℝ := Real.sqrt (100 ^ 2 + 100 ^ 2)
    let d_bs_ue : ℝ := Real.sqrt (100 ^ 2 + 100 ^ 2)
    let β_f : ℝ := pathLoss C₀ d₀ d_bs_irs (3 / 2)
    let β_g : ℝ := pathLoss C₀ d₀ d_irs_ue 2
    let β_r : ℝ := β_f * β_g
    let β_d : ℝ := pathLoss C₀ d₀ d_bs_ue 3
    let β_tilde : ℝ := β_r / β_d
    0 < β_d ∧ 0 < β_r ∧ 0 < β_tilde ∧
      (1 / 2 : ℝ) < oobGainOffsetCCDF 64 β_d β_tilde 0 ∧
      measureCCDF (oobGainOffsetPiecewiseLaw 64 β_d β_r) 0 <
        measureCCDF (oobGainOffsetPiecewiseLaw 0 β_d β_r) 0 ∧
      (∀ z : ℝ, oobGainOffsetCCDF 64 β_d β_tilde z < oobGainOffsetCCDF 256 β_d β_tilde z) ∧
      (∃ γ : Measure (ℝ × ℝ),
        TauCeti.IsCoupling γ (oobGainOffsetPiecewiseLaw 64 β_d β_r)
          (oobGainOffsetPiecewiseLaw 256 β_d β_r) ∧ ∀ᵐ w ∂γ, w.1 ≤ w.2) ∧
      (∀ z : ℝ, measureCCDF (oobGainWithIRSLaw 0 β_d β_f β_g) z ≤
        measureCCDF (oobGainWithIRSLaw 64 β_d β_f β_g) z) ∧
      measureCCDF (oobGainOffsetExactLaw 64 β_d β_f β_g) 0 <
        measureCCDF (oobGainOffsetExactLaw 0 β_d β_f β_g) 0 := by
  dsimp only
  have hC₀ : 0 < ((10 : ℝ)⁻¹ ^ 3) := by positivity
  have hd₀ : 0 < (1 : ℝ) := one_pos
  have hd1 : 0 < (200 : ℝ) := by norm_num
  have hd2 : 0 < Real.sqrt (100 ^ 2 + 100 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hβ_f : 0 < pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 200 (3 / 2) := pathLoss_pos hC₀ hd₀ hd1 (3 / 2)
  have hβ_g : 0 < pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 2 :=
    pathLoss_pos hC₀ hd₀ hd2 2
  have hβ_r : 0 < pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 200 (3 / 2) *
      pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 2 := mul_pos hβ_f hβ_g
  have hβ_d : 0 < pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 3 :=
    pathLoss_pos hC₀ hd₀ hd2 3
  have hβ_tilde : 0 < (pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 200 (3 / 2) *
      pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 2) /
      pathLoss ((10 : ℝ)⁻¹ ^ 3) 1 (Real.sqrt (100 ^ 2 + 100 ^ 2)) 3 := div_pos hβ_r hβ_d
  refine ⟨hβ_d, hβ_r, hβ_tilde, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [oobGainOffsetCCDF_zero, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · exact measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero (by norm_num) hβ_d hβ_r.le le_rfl
  · intro z
    exact oobGainOffsetCCDF_lt_of_lt (by norm_num : 64 < 256) hβ_d hβ_tilde z
  · exact exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le (by norm_num) (by norm_num)
      hβ_d hβ_r.le
  · intro z
    exact measureCCDF_oobGainWithIRSLaw_le_of_le (Nat.zero_le 64) hβ_d hβ_f.le hβ_g.le z
  · exact measureCCDF_oobGainOffsetExactLaw_lt_zero (by norm_num) hβ_d hβ_f hβ_g le_rfl

end NumericalBenchmarks

end Papers.arxiv_2302_12616
