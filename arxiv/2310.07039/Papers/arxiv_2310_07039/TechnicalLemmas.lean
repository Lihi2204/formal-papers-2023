module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.Normed

/-!
# Technical Lemmas, Asymptotic Recurrences, and Spectral Stability

Technical infrastructure for Lipschitz interpolation under bounded stochastic noise and online
learning-based control.

## Main declarations

- `Papers.arxiv_2310_07039.tendsto_iSup_moment_iff_tendsto_iSup_prob`: equivalence between uniform
  convergence in $p$-th moment and uniform convergence in probability for almost surely bounded
  processes.
- `Papers.arxiv_2310_07039.tendsto_moment_iff_tendsto_prob`: single-process specialization of the
  moment-probability convergence equivalence.
- `Papers.arxiv_2310_07039.tendsto_iSup_pow_iff_tendsto_iSup_prob_of_even`: un-absoluted
  even-moment variant of the uniform convergence equivalence.
- `Papers.arxiv_2310_07039.mul_one_sub_one_sub_rpow_le_two_mul`,
  `Papers.arxiv_2310_07039.tendsto_mul_one_sub_one_sub_rpow`,
  `Papers.arxiv_2310_07039.limsup_mul_one_sub_one_sub_rpow_le`: finite-sample upper bound, exact
  limit $c$, and $\limsup \le 2 c$ for $x (1 - (1 - 1 / x^{p + 1})^{c x^p})$.
- `Papers.arxiv_2310_07039.tendsto_zero_of_le_mul_add`,
  `Papers.arxiv_2310_07039.exists_eventually_le_mul_of_le_mul_add`: asymptotic convergence and
  rate preservation for perturbed scalar contractions $z_{n + 1} \le \lambda z_n + b_n$.
- `Papers.arxiv_2310_07039.IsEventuallyContracting`,
  `Papers.arxiv_2310_07039.existsUnique_fixedPoint_of_isEventuallyContracting`: eventually
  contracting maps and existence/uniqueness of their fixed point.
- `Papers.arxiv_2310_07039.matrixSpectralRadius`,
  `Papers.arxiv_2310_07039.matrixSpectralRadius_eq_ofReal_gelfandRadius`,
  `Papers.arxiv_2310_07039.exists_pow_l1_bound_of_matrixSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07039.isEventuallyContracting_mulVecLin_iff_matrixSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07039.isEventuallyContracting_sup_iff_matrixSpectralRadius_lt_one`: complex
  spectral radius of a real square matrix, Gelfand's formula, geometric $\ell^1$ power bounds, and
  eventual contractivity characterizations.
- `Papers.arxiv_2310_07039.tendsto_l1_expectation_zero_of_matrixSpectralRadius_lt_one` and
  `Papers.arxiv_2310_07039.exists_eventually_l1_expectation_le_mul_of_matrixSpectralRadius_lt_one`
  (perturbed linear recurrence): expected $\ell^1$ stability and convergence rate preservation for
  perturbed stable linear recurrences $\zeta_{n + 1} = M \zeta_n + d_n$.
- `Papers.arxiv_2310_07039.pendulumMatrix`,
  `Papers.arxiv_2310_07039.matrixSpectralRadius_pendulumMatrix_lt_one`,
  `Papers.arxiv_2310_07039.not_one_step_l1_contraction_pendulumMatrix`: Euler-discretized
  single-pendulum tracking matrix, strict Schur stability $\rho(M) < 1$ at
  $(\Delta, K_1, K_2) = (1 / 10, 1, 1)$, and non-contraction in one step for the $\ell^1$ norm.

## Source correspondence

- Lemma C.1 (`autosam.tex:1459-1472`):
  `Papers.arxiv_2310_07039.tendsto_iSup_moment_iff_tendsto_iSup_prob`,
  `Papers.arxiv_2310_07039.tendsto_moment_iff_tendsto_prob`,
  `Papers.arxiv_2310_07039.tendsto_iSup_pow_iff_tendsto_iSup_prob_of_even`.
- Lemma C.2 (`autosam.tex:1490-1493`):
  `Papers.arxiv_2310_07039.mul_one_sub_one_sub_rpow_le_two_mul`,
  `Papers.arxiv_2310_07039.tendsto_mul_one_sub_one_sub_rpow`,
  `Papers.arxiv_2310_07039.limsup_mul_one_sub_one_sub_rpow_le`.
- Theorem 6.4 (`autosam.tex:765-773`),
  Theorem A.2 (`autosam.tex:1152-1159`):
  `Papers.arxiv_2310_07039.tendsto_zero_of_le_mul_add`,
  `Papers.arxiv_2310_07039.exists_eventually_le_mul_of_le_mul_add`,
  `Papers.arxiv_2310_07039.IsEventuallyContracting`,
  `Papers.arxiv_2310_07039.existsUnique_fixedPoint_of_isEventuallyContracting`,
  `Papers.arxiv_2310_07039.matrixSpectralRadius`,
  `Papers.arxiv_2310_07039.isEventuallyContracting_mulVecLin_iff_matrixSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07039.tendsto_l1_expectation_zero_of_matrixSpectralRadius_lt_one`,
  `Papers.arxiv_2310_07039.exists_eventually_l1_expectation_le_mul_of_matrixSpectralRadius_lt_one`
  (perturbed linear recurrence).
- Equation (4) (`autosam.tex:914`):
  `Papers.arxiv_2310_07039.pendulumMatrix`,
  `Papers.arxiv_2310_07039.matrixSpectralRadius_pendulumMatrix_lt_one`,
  `Papers.arxiv_2310_07039.not_one_step_l1_contraction_pendulumMatrix`.

## Formalization Notes

None in this module (the Lemma C.1 odd-moment counterexample is recorded in
`Papers/arxiv_2310_07039/Errata.lean` and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Moment and Probability Convergence Equivalence -/

section MomentProbEquiv

private lemma integrable_abs_pow_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (p : ℕ)
    (hmeas : AEStronglyMeasurable X P) (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ K) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  refine Integrable.mono' (integrable_const (K ^ p)) (hmeas.norm.pow p) ?_
  filter_upwards [hbdd] with ω hω
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _) hω p

private lemma integral_abs_pow_le_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} {p : ℕ}
    (hmeas : AEStronglyMeasurable X P) (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ K) :
    ∫ ω, |X ω| ^ p ∂P ≤ K ^ p := by
  have hint := integrable_abs_pow_of_ae_le p hmeas hbdd
  calc
    ∫ ω, |X ω| ^ p ∂P ≤ ∫ _, K ^ p ∂P := by
      refine integral_mono_ae hint (integrable_const _) ?_
      filter_upwards [hbdd] with ω hω
      exact pow_le_pow_left₀ (abs_nonneg _) hω p
    _ = K ^ p := by simp

private lemma mul_prob_gt_le_integral_abs_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K ε : ℝ} {p : ℕ} (hε : 0 < ε)
    (hmeas : AEStronglyMeasurable X P) (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ K) :
    ε ^ p * P.real {ω | ε < |X ω|} ≤ ∫ ω, |X ω| ^ p ∂P := by
  have hint := integrable_abs_pow_of_ae_le p hmeas hbdd
  have hsub : {ω | ε < |X ω|} ⊆ {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (|X ω| ^ p)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (le_of_lt hω) p)
  have hmarkov : ENNReal.ofReal (ε ^ p) * P {ω | ε < |X ω|} ≤
      ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P := by
    calc
      ENNReal.ofReal (ε ^ p) * P {ω | ε < |X ω|}
          ≤ ENNReal.ofReal (ε ^ p) *
              P {ω | ENNReal.ofReal (ε ^ p) ≤ ENNReal.ofReal (|X ω| ^ p)} := by
            gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P :=
            mul_meas_ge_le_lintegral₀
              (ENNReal.measurable_ofReal.comp_aemeasurable (hmeas.norm.pow p).aemeasurable) _
  have hlin : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P = ENNReal.ofReal (∫ ω, |X ω| ^ p ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) p)).symm
  rw [hlin] at hmarkov
  have hprob : ENNReal.ofReal (ε ^ p * P.real {ω | ε < |X ω|}) ≤
      ENNReal.ofReal (∫ ω, |X ω| ^ p ∂P) := by
    rw [ENNReal.ofReal_mul (by positivity), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact hmarkov
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ by positivity)).mp hprob

private lemma integral_abs_pow_le_add_mul_prob_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {K ε : ℝ} {p : ℕ} (hε : 0 < ε)
    (hmeas : AEStronglyMeasurable X P) (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ K) :
    ∫ ω, |X ω| ^ p ∂P ≤ ε ^ p + K ^ p * P.real {ω | ε < |X ω|} := by
  have hint := integrable_abs_pow_of_ae_le p hmeas hbdd
  obtain ⟨Y, hYmeas, hXY⟩ := hmeas
  let s : Set Ω := {ω | ε < |Y ω|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hYmeas.norm.measurable
  have hprob_eq : P.real s = P.real {ω | ε < |X ω|} := by
    unfold Measure.real
    congr 1
    refine measure_congr ?_
    filter_upwards [hXY] with ω hω
    simp [s, hω]
  have hbound : ∀ᵐ ω ∂P, |X ω| ^ p ≤ ε ^ p + s.indicator (fun _ ↦ K ^ p) ω := by
    filter_upwards [hbdd, hXY] with ω hω hωXY
    by_cases hmem : ω ∈ s
    · rw [indicator_of_mem hmem]
      have h1 : |X ω| ^ p ≤ K ^ p := pow_le_pow_left₀ (abs_nonneg _) hω p
      have h2 : 0 ≤ ε ^ p := by positivity
      linarith
    · rw [indicator_of_notMem hmem, add_zero]
      have hle : |X ω| ≤ ε := by
        rw [hωXY]
        exact le_of_not_gt hmem
      exact pow_le_pow_left₀ (abs_nonneg _) hle p
  have hrhs_int : Integrable (fun ω ↦ ε ^ p + s.indicator (fun _ ↦ K ^ p) ω) P :=
    (integrable_const (ε ^ p)).add ((integrable_const (K ^ p)).indicator hs)
  calc
    ∫ ω, |X ω| ^ p ∂P ≤ ∫ ω, (ε ^ p + s.indicator (fun _ ↦ K ^ p) ω) ∂P :=
      integral_mono_ae hint hrhs_int hbound
    _ = (∫ _, ε ^ p ∂P) + ∫ ω, s.indicator (fun _ ↦ K ^ p) ω ∂P :=
      integral_add (integrable_const _) ((integrable_const _).indicator hs)
    _ = ε ^ p + K ^ p * P.real s := by
      rw [integral_const, probReal_univ, one_smul, integral_indicator hs, setIntegral_const,
        smul_eq_mul, mul_comm]
    _ = ε ^ p + K ^ p * P.real {ω | ε < |X ω|} := by rw [hprob_eq]

/-- For a family of random variables uniformly bounded by `K > 0` almost surely, uniform convergence
to zero of the `p`-th absolute moments (`1 ≤ p`) is equivalent to uniform convergence to zero of the
tail probabilities `P(|Z n i| > ε)` for all `ε > 0`. -/
theorem tendsto_iSup_moment_iff_tendsto_iSup_prob {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {Z : ℕ → ι → Ω → ℝ} {K : ℝ} {p : ℕ}
    (hK : 0 < K) (hp : 1 ≤ p) (hmeas : ∀ n i, AEStronglyMeasurable (Z n i) P)
    (hbdd : ∀ n i, ∀ᵐ ω ∂P, |Z n i ω| ≤ K) :
    Tendsto (fun n ↦ ⨆ i : ι, ∫ ω, |Z n i ω| ^ p ∂P) atTop (𝓝 0) ↔
      ∀ ε > 0, Tendsto (fun n ↦ ⨆ i : ι, P.real {ω | ε < |Z n i ω|}) atTop (𝓝 0) := by
  have hmom_bdd : ∀ n, BddAbove (range fun i : ι ↦ ∫ ω, |Z n i ω| ^ p ∂P) := fun n ↦
    ⟨K ^ p, by rintro _ ⟨i, rfl⟩; exact integral_abs_pow_le_const (hmeas n i) (hbdd n i)⟩
  have hprob_bdd : ∀ (ε : ℝ) (n : ℕ), BddAbove (range fun i : ι ↦ P.real {ω | ε < |Z n i ω|}) :=
    fun ε n ↦ ⟨1, by
      rintro _ ⟨i, rfl⟩
      calc
        P.real {ω | ε < |Z n i ω|} ≤ P.real univ :=
          measureReal_mono (subset_univ _) (measure_ne_top P _)
        _ = 1 := probReal_univ⟩
  constructor
  · intro hmom ε hε
    have hεp : 0 < ε ^ p := pow_pos hε p
    refine squeeze_zero (g := fun n ↦ (⨆ i : ι, ∫ ω, |Z n i ω| ^ p ∂P) / ε ^ p)
      (fun n ↦ le_ciSup_of_le (hprob_bdd ε n) (Classical.arbitrary ι) measureReal_nonneg)
      (fun n ↦ ?_) ?_
    · refine ciSup_le fun i ↦ (le_div_iff₀ hεp).mpr ?_
      rw [mul_comm]
      exact (mul_prob_gt_le_integral_abs_pow hε (hmeas n i) (hbdd n i)).trans
        (le_ciSup (hmom_bdd n) i)
    · simpa [zero_div] using hmom.div_const (ε ^ p)
  · intro hprob
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hp0 : p ≠ 0 := Nat.ne_zero_of_lt hp
    set ε : ℝ := (δ / 2) ^ (1 / (p : ℝ))
    have hε : 0 < ε := Real.rpow_pos_of_pos (half_pos hδ) _
    have hεp : ε ^ p = δ / 2 := by
      rw [← Real.rpow_natCast ε p, ← Real.rpow_mul (by positivity)]
      have hmul : 1 / (p : ℝ) * (p : ℝ) = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hp0)
      rw [hmul, Real.rpow_one]
    have hKp : 0 < K ^ p := pow_pos hK p
    have hlim := Metric.tendsto_atTop.mp (hprob ε hε) (δ / (2 * K ^ p)) (by positivity)
    obtain ⟨N, hN⟩ := hlim
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmom_nonneg : 0 ≤ ⨆ i : ι, ∫ ω, |Z n i ω| ^ p ∂P :=
      le_ciSup_of_le (hmom_bdd n) (Classical.arbitrary ι)
        (integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) p)
    have hprob_nonneg : 0 ≤ ⨆ i : ι, P.real {ω | ε < |Z n i ω|} :=
      le_ciSup_of_le (hprob_bdd ε n) (Classical.arbitrary ι) measureReal_nonneg
    have hprob_lt : ⨆ i : ι, P.real {ω | ε < |Z n i ω|} < δ / (2 * K ^ p) := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nonneg] at hd
    have hmom_le : (⨆ i : ι, ∫ ω, |Z n i ω| ^ p ∂P) ≤
        ε ^ p + K ^ p * (⨆ i : ι, P.real {ω | ε < |Z n i ω|}) := by
      refine ciSup_le fun i ↦ ?_
      refine (integral_abs_pow_le_add_mul_prob_gt hε (hmeas n i) (hbdd n i)).trans ?_
      gcongr
      exact le_ciSup (hprob_bdd ε n) i
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmom_nonneg]
    calc
      (⨆ i : ι, ∫ ω, |Z n i ω| ^ p ∂P)
          ≤ ε ^ p + K ^ p * (⨆ i : ι, P.real {ω | ε < |Z n i ω|}) := hmom_le
      _ < δ / 2 + K ^ p * (δ / (2 * K ^ p)) := by
            rw [hεp]
            gcongr
      _ = δ := by
            have hK0 : K ^ p ≠ 0 := hKp.ne'
            field_simp [hK0]
            ring

/-- Single-process specialization of `tendsto_iSup_moment_iff_tendsto_iSup_prob`: for an almost
surely uniformly bounded sequence of random variables, convergence to zero in `p`-th moment
(`1 ≤ p`) is equivalent to convergence to zero in probability. -/
theorem tendsto_moment_iff_tendsto_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {K : ℝ} {p : ℕ} (hK : 0 < K) (hp : 1 ≤ p)
    (hmeas : ∀ n, AEStronglyMeasurable (Z n) P) (hbdd : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ K) :
    Tendsto (fun n ↦ ∫ ω, |Z n ω| ^ p ∂P) atTop (𝓝 0) ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |Z n ω|}) atTop (𝓝 0) := by
  simpa [ciSup_unique] using
    tendsto_iSup_moment_iff_tendsto_iSup_prob (ι := Unit) (Z := fun n _ ↦ Z n) hK hp
      (fun n _ ↦ hmeas n) (fun n _ ↦ hbdd n)

/-- When the moment exponent `p ≥ 1` is even, `(Z n i ω) ^ p = |Z n i ω| ^ p`, so uniform
convergence of un-absoluted `p`-th moments to zero is equivalent to uniform convergence in
probability. -/
theorem tendsto_iSup_pow_iff_tendsto_iSup_prob_of_even {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {Z : ℕ → ι → Ω → ℝ} {K : ℝ} {p : ℕ}
    (hK : 0 < K) (hp : 1 ≤ p) (heven : Even p)
    (hmeas : ∀ n i, AEStronglyMeasurable (Z n i) P) (hbdd : ∀ n i, ∀ᵐ ω ∂P, |Z n i ω| ≤ K) :
    Tendsto (fun n ↦ ⨆ i : ι, ∫ ω, (Z n i ω) ^ p ∂P) atTop (𝓝 0) ↔
      ∀ ε > 0, Tendsto (fun n ↦ ⨆ i : ι, P.real {ω | ε < |Z n i ω|}) atTop (𝓝 0) := by
  have hpow : ∀ n i ω, (Z n i ω) ^ p = |Z n i ω| ^ p := fun n i ω ↦ (heven.pow_abs (Z n i ω)).symm
  simp_rw [hpow]
  exact tendsto_iSup_moment_iff_tendsto_iSup_prob hK hp hmeas hbdd

end MomentProbEquiv

/-! ### Asymptotic Exponential-Power Sequence Bound -/

section SequenceProof

/-- Finite-argument upper bound `x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p)) ≤ 2 * c` for all
`x ≥ 2` and `p, c > 0`. -/
theorem mul_one_sub_one_sub_rpow_le_two_mul {p c x : ℝ} (hp : 0 < p) (hc : 0 < c) (hx : 2 ≤ x) :
    x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p)) ≤ 2 * c := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hp1_gt : 1 < p + 1 := by linarith
  have hxp1_ge_two : 2 ≤ x ^ (p + 1) := by
    calc
      (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1_gt.le
      _ ≤ x ^ (p + 1) := Real.rpow_le_rpow (by norm_num) hx (by positivity)
  have hxp1_pos : 0 < x ^ (p + 1) := by linarith
  have hdiv_le_half : 1 / x ^ (p + 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hxp1_ge_two
  have hbase_pos : 0 < 1 - 1 / x ^ (p + 1) := by linarith
  have hlog_ge : -(2 / x ^ (p + 1)) ≤ Real.log (1 - 1 / x ^ (p + 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hbase_pos
    have h2 : -(2 / x ^ (p + 1)) ≤ 1 - (1 - 1 / x ^ (p + 1))⁻¹ := by
      set t : ℝ := 1 / x ^ (p + 1)
      have ht_le : t ≤ 1 / 2 := hdiv_le_half
      have hdenom : 1 / 2 ≤ 1 - t := by linarith
      have ht_pos : 0 < 1 - t := hbase_pos
      have hinv : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
        simpa using hdenom
      have hsub : (1 - t)⁻¹ - 1 = t * (1 - t)⁻¹ := by
        have hne : 1 - t ≠ 0 := ht_pos.ne'
        calc
          (1 - t)⁻¹ - 1 = (1 - (1 - t)) * (1 - t)⁻¹ := by
            rw [sub_mul, one_mul, mul_inv_cancel₀ hne]
          _ = t * (1 - t)⁻¹ := by ring
      have ht_nonneg : 0 ≤ t := by positivity
      have hprod : t * (1 - t)⁻¹ ≤ 2 * t := by nlinarith
      have h2t : 2 * t = 2 / x ^ (p + 1) := by simp [t, div_eq_mul_inv]
      linarith
    exact h2.trans h1
  have hexp_ge : -(2 * c / x) ≤ c * x ^ p * Real.log (1 - 1 / x ^ (p + 1)) := by
    have hcxp_nonneg : 0 ≤ c * x ^ p := by positivity
    calc
      -(2 * c / x) = c * x ^ p * -(2 / x ^ (p + 1)) := by
        rw [Real.rpow_add hx0 p 1, Real.rpow_one]
        have hxp_ne : x ^ p ≠ 0 := (Real.rpow_pos_of_pos hx0 p).ne'
        field_simp [hx0.ne', hxp_ne]
      _ ≤ c * x ^ p * Real.log (1 - 1 / x ^ (p + 1)) :=
        mul_le_mul_of_nonneg_left hlog_ge hcxp_nonneg
  have hrpow_ge : 1 - 2 * c / x ≤ (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p) := by
    rw [Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _) (c * x ^ p)]
    calc
      1 - 2 * c / x = -(2 * c / x) + 1 := by ring
      _ ≤ Real.exp (-(2 * c / x)) := Real.add_one_le_exp _
      _ ≤ Real.exp (c * x ^ p * Real.log (1 - 1 / x ^ (p + 1))) :=
        Real.exp_le_exp.mpr hexp_ge
  calc
    x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p))
        ≤ x * (1 - (1 - 2 * c / x)) := by gcongr
    _ = 2 * c := by
      field_simp [hx0.ne']
      ring

/-- Exact asymptotic limit `x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p)) → c` as `x → ∞` for
`p, c > 0`. -/
theorem tendsto_mul_one_sub_one_sub_rpow {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p))) atTop (𝓝 c) := by
  have hp1 : 0 < p + 1 := by linarith
  have hu_tendsto : Tendsto (fun x : ℝ ↦ 1 / x ^ (p + 1)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hp1)).congr fun x ↦ (one_div _).symm
  have hu_nhds : Tendsto (fun x : ℝ ↦ 1 / x ^ (p + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hu_tendsto, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact one_div_ne_zero (Real.rpow_pos_of_pos hx (p + 1)).ne'
  have hlog_slope : Tendsto (fun u : ℝ ↦ u⁻¹ * Real.log (1 - u)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).log (by norm_num)
    simpa [sub_zero, Real.log_one] using hd.tendsto_slope_zero
  have hlog_comp : Tendsto
      (fun x : ℝ ↦ x ^ (p + 1) * Real.log (1 - 1 / x ^ (p + 1))) atTop (𝓝 (-1)) := by
    refine (hlog_slope.comp hu_nhds).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Function.comp_apply, one_div]
  have hw_tendsto : Tendsto
      (fun x : ℝ ↦ c * x ^ p * Real.log (1 - 1 / x ^ (p + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ c * x⁻¹ * (x ^ (p + 1) * Real.log (1 - 1 / x ^ (p + 1))))
        atTop (𝓝 (c * 0 * (-1))) :=
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero).mul hlog_comp
    rw [mul_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_add hx p 1, Real.rpow_one]
    field_simp [hx.ne']
  have hx_mul_w : Tendsto
      (fun x : ℝ ↦ x * (c * x ^ p * Real.log (1 - 1 / x ^ (p + 1)))) atTop (𝓝 (-c)) := by
    have h1 : Tendsto (fun x : ℝ ↦ c * (x ^ (p + 1) * Real.log (1 - 1 / x ^ (p + 1))))
        atTop (𝓝 (c * (-1))) := tendsto_const_nhds.mul hlog_comp
    have hc_eq : c * (-1) = -c := by ring
    rw [hc_eq] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_add hx p 1, Real.rpow_one]
    ring
  have hexp_slope : Tendsto (fun w : ℝ ↦ w⁻¹ * (Real.exp w - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hw_nhds : Tendsto
      (fun x : ℝ ↦ c * x ^ p * Real.log (1 - 1 / x ^ (p + 1))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hw_tendsto, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hxp1_gt_one : 1 < x ^ (p + 1) := Real.one_lt_rpow hx hp1
    have hdiv_pos : 0 < 1 / x ^ (p + 1) := by positivity
    have hdiv_lt_one : 1 / x ^ (p + 1) < 1 := (div_lt_one (by positivity)).mpr hxp1_gt_one
    have hbase_pos : 0 < 1 - 1 / x ^ (p + 1) := by linarith
    have hbase_lt_one : 1 - 1 / x ^ (p + 1) < 1 := by linarith
    have hlog_neg : Real.log (1 - 1 / x ^ (p + 1)) < 0 := Real.log_neg hbase_pos hbase_lt_one
    have hcxp_pos : 0 < c * x ^ p := mul_pos hc (Real.rpow_pos_of_pos hx0 p)
    exact (mul_neg_of_pos_of_neg hcxp_pos hlog_neg).ne
  have hprod : Tendsto
      (fun x : ℝ ↦ -(x * (c * x ^ p * Real.log (1 - 1 / x ^ (p + 1)))) *
        ((c * x ^ p * Real.log (1 - 1 / x ^ (p + 1)))⁻¹ *
          (Real.exp (c * x ^ p * Real.log (1 - 1 / x ^ (p + 1))) - 1)))
      atTop (𝓝 (-(-c) * 1)) :=
    hx_mul_w.neg.mul (hexp_slope.comp hw_nhds)
  have htarget : -(-c) * 1 = c := by ring
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hxp1_gt_one : 1 < x ^ (p + 1) := Real.one_lt_rpow hx hp1
  have hdiv_pos : 0 < 1 / x ^ (p + 1) := by positivity
  have hdiv_lt_one : 1 / x ^ (p + 1) < 1 := (div_lt_one (by positivity)).mpr hxp1_gt_one
  have hbase_pos : 0 < 1 - 1 / x ^ (p + 1) := by linarith
  have hbase_lt_one : 1 - 1 / x ^ (p + 1) < 1 := by linarith
  have hlog_neg : Real.log (1 - 1 / x ^ (p + 1)) < 0 := Real.log_neg hbase_pos hbase_lt_one
  have hcxp_pos : 0 < c * x ^ p := mul_pos hc (Real.rpow_pos_of_pos hx0 p)
  rw [Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _) (c * x ^ p)]
  set w : ℝ := c * x ^ p * Real.log (1 - 1 / x ^ (p + 1))
  have hw_ne : w ≠ 0 := (mul_neg_of_pos_of_neg hcxp_pos hlog_neg).ne
  calc
    -(x * w) * (w⁻¹ * (Real.exp w - 1))
        = -(x * (Real.exp w - 1) * (w * w⁻¹)) := by ring
    _ = -(x * (Real.exp w - 1) * 1) := by rw [mul_inv_cancel₀ hw_ne]
    _ = x * (1 - Real.exp w) := by ring

/-- Asymptotic upper bound `limsup_{x → ∞} x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p)) ≤ 2 * c`
for `p, c > 0`. -/
theorem limsup_mul_one_sub_one_sub_rpow_le {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun x : ℝ ↦ x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p))) ∧
      Filter.limsup (fun x : ℝ ↦ x * (1 - (1 - 1 / x ^ (p + 1)) ^ (c * x ^ p))) atTop ≤ 2 * c := by
  have hlim := tendsto_mul_one_sub_one_sub_rpow hp hc
  refine ⟨hlim.isBoundedUnder_le, ?_⟩
  rw [hlim.limsup_eq]
  linarith

end SequenceProof

/-! ### Perturbed Contraction Recurrences and Eventually Contracting Maps -/

section Recurrences

/-- If a nonnegative sequence `(z n)` satisfies `z (n + 1) ≤ lam * z n + b n` with `0 ≤ lam < 1`
and `0 ≤ b n → 0`, then `z n → 0`. -/
theorem tendsto_zero_of_le_mul_add {z b : ℕ → ℝ} {lam : ℝ} (hz : ∀ n, 0 ≤ z n)
    (hb : ∀ n, 0 ≤ b n) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hrec : ∀ n, z (n + 1) ≤ lam * z n + b n) (hblim : Tendsto b atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have h1sub : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hstep : ∀ k m : ℕ, z (k + m) ≤
      lam ^ m * z k + ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) * b (k + j) := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        z (k + (m + 1)) = z (k + m + 1) := by ring_nf
        _ ≤ lam * z (k + m) + b (k + m) := hrec (k + m)
        _ ≤ lam * (lam ^ m * z k + ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) * b (k + j)) +
              b (k + m) := by
          gcongr
        _ = lam ^ (m + 1) * z k +
              ((∑ j ∈ Finset.range m, lam * (lam ^ (m - 1 - j) * b (k + j))) + b (k + m)) := by
          rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, add_assoc]
        _ = lam ^ (m + 1) * z k +
              ∑ j ∈ Finset.range (m + 1), lam ^ (m - j) * b (k + j) := by
          congr 1
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < m := Finset.mem_range.mp hj
          have hsub : m - j = (m - 1 - j) + 1 := by omega
          rw [hsub, pow_succ', mul_assoc]
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) ≤ 1 / (1 - lam) := by
    intro m
    have hsum_eq : ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) = ∑ i ∈ Finset.range m, lam ^ i :=
      Finset.sum_range_reflect (fun i ↦ lam ^ i) m
    rw [hsum_eq, geom_sum_eq hlam₁.ne, div_eq_mul_inv, one_div]
    have hpow_nonneg : 0 ≤ lam ^ m := pow_nonneg hlam₀ m
    have hneg_le : (lam ^ m - 1) * (lam - 1)⁻¹ = (1 - lam ^ m) * (1 - lam)⁻¹ := by
      have hne1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam₁.ne
      have hne2 : 1 - lam ≠ 0 := h1sub.ne'
      field_simp [hne1, hne2]
      ring
    rw [hneg_le]
    calc
      (1 - lam ^ m) * (1 - lam)⁻¹ ≤ 1 * (1 - lam)⁻¹ := by
        gcongr
        linarith
      _ = (1 - lam)⁻¹ := one_mul _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := (1 - lam) * (ε / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hblim δ hδ
  have hb_le : ∀ j ≥ K, b j ≤ δ := fun j hj ↦ by
    have hd := hK j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb j)] at hd
    exact hd.le
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ lam ^ m * z K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam₀ hlam₁).mul_const (z K)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow_tendsto (ε / 2) (half_pos hε)
  refine ⟨K + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
  have hm : M ≤ m := by omega
  have hpow_lt : lam ^ m * z K < ε / 2 := by
    have hd := hM m hm
    have hnonneg : 0 ≤ lam ^ m * z K := mul_nonneg (pow_nonneg hlam₀ m) (hz K)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd
  have hsum_le : ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) * b (K + j) ≤ ε / 2 := by
    calc
      ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) * b (K + j)
          ≤ ∑ j ∈ Finset.range m, lam ^ (m - 1 - j) * δ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hb_le (K + j) (by omega)) (pow_nonneg hlam₀ _)
      _ = (∑ j ∈ Finset.range m, lam ^ (m - 1 - j)) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - lam)) * δ := mul_le_mul_of_nonneg_right (hgeom m) hδ.le
      _ = ε / 2 := by
            dsimp [δ]
            field_simp [h1sub.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hz (K + m))]
  linarith [hstep K m]

/-- Rate preservation for perturbed scalar contractions: if `z (n + 1) ≤ lam * z n + b n` with
`0 ≤ lam < 1`, `a n > 0` eventually, `a n / a (n + 1) → 1`, and `b n ≤ C * a n` eventually, then
`z n ≤ B * a n` eventually for some `B ≥ 0`. -/
theorem exists_eventually_le_mul_of_le_mul_add {z b a : ℕ → ℝ} {lam : ℝ} (hz : ∀ n, 0 ≤ z n)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hrec : ∀ n, z (n + 1) ≤ lam * z n + b n)
    (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (ha_ratio : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1))
    (hb_rate : ∃ C : ℝ, ∀ᶠ n in atTop, b n ≤ C * a n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, z n ≤ B * a n := by
  obtain ⟨C, hC_ev⟩ := hb_rate
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  set μ : ℝ := (1 + lam) / 2
  have hμ_lt_one : μ < 1 := by dsimp [μ]; linarith
  have hlam_lt_μ : lam < μ := by dsimp [μ]; linarith
  have hμ_nonneg : 0 ≤ μ := by linarith
  have h1subμ : 0 < 1 - μ := sub_pos.mpr hμ_lt_one
  have hprod_lim : Tendsto (fun n ↦ lam * (a n / a (n + 1))) atTop (𝓝 (lam * 1)) :=
    tendsto_const_nhds.mul ha_ratio
  rw [mul_one] at hprod_lim
  have hratio_ev : ∀ᶠ n in atTop, lam * (a n / a (n + 1)) ≤ μ :=
    (hprod_lim.eventually (gt_mem_nhds hlam_lt_μ)).mono fun _ h ↦ h.le
  have ha_succ_pos : ∀ᶠ n in atTop, 0 < a (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually ha_pos
  have ha_ratio_le : ∀ᶠ n in atTop, a n / a (n + 1) ≤ 2 :=
    (ha_ratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
  have hall : ∀ᶠ n in atTop, 0 < a n ∧ 0 < a (n + 1) ∧ lam * (a n / a (n + 1)) ≤ μ ∧
      a n / a (n + 1) ≤ 2 ∧ b n ≤ C * a n :=
    ha_pos.and (ha_succ_pos.and (hratio_ev.and (ha_ratio_le.and hC_ev)))
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  have haN_pos : 0 < a N := (hN N le_rfl).1
  have hzN_nonneg : 0 ≤ z N := hz N
  set B : ℝ := z N / a N + 2 * C' / (1 - μ)
  have hB_nonneg : 0 ≤ B := add_nonneg (div_nonneg hzN_nonneg haN_pos.le) (by positivity)
  refine ⟨B, hB_nonneg, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  induction k with
  | zero =>
    rw [Nat.add_zero]
    have h1 : z N / a N ≤ B := le_add_of_nonneg_right (by positivity)
    exact (div_le_iff₀ haN_pos).mp h1
  | succ k ih =>
    obtain ⟨ha_k, ha_succ, hlam_μ, hrat2, hb_k⟩ := hN (N + k) (by omega)
    have hzk : z (N + k) ≤ B * a (N + k) := ih (by omega)
    have hbk' : b (N + k) ≤ C' * a (N + k) :=
      hb_k.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ha_k.le)
    have hstep1 : z (N + (k + 1)) ≤ (lam * B + C') * a (N + k) := by
      calc
        z (N + (k + 1)) = z (N + k + 1) := by ring_nf
        _ ≤ lam * z (N + k) + b (N + k) := hrec (N + k)
        _ ≤ lam * (B * a (N + k)) + C' * a (N + k) := by gcongr
        _ = (lam * B + C') * a (N + k) := by ring
    have hak_le : a (N + k) ≤ 2 * a (N + k + 1) := (div_le_iff₀ ha_succ).mp hrat2
    have hlam_ak : lam * a (N + k) ≤ μ * a (N + k + 1) := by
      have h := (mul_le_mul_of_nonneg_right hlam_μ ha_succ.le)
      rwa [mul_assoc, div_mul_cancel₀ _ ha_succ.ne'] at h
    have hB_bound : 2 * C' / (1 - μ) ≤ B :=
      le_add_of_nonneg_left (div_nonneg hzN_nonneg haN_pos.le)
    have hC'_le : 2 * C' ≤ (1 - μ) * B := by
      have h := (div_le_iff₀ h1subμ).mp hB_bound
      linarith
    calc
      z (N + (k + 1)) ≤ (lam * B + C') * a (N + k) := hstep1
      _ = B * (lam * a (N + k)) + C' * a (N + k) := by ring
      _ ≤ B * (μ * a (N + k + 1)) + C' * (2 * a (N + k + 1)) := by gcongr
      _ = (μ * B + 2 * C') * a (N + k + 1) := by ring
      _ ≤ B * a (N + (k + 1)) := by
            have hcoef : μ * B + 2 * C' ≤ B := by linarith
            have heq : a (N + k + 1) = a (N + (k + 1)) := by ring_nf
            rw [heq]
            exact mul_le_mul_of_nonneg_right hcoef ha_succ.le

end Recurrences

section EventuallyContracting

/-- A continuous self-map `h : α → α` on a pseudometric space is *eventually contracting* if some
positive iterate `h^[N]` (`1 ≤ N`) is Lipschitz contracting with constant `lam ∈ [0, 1)`. -/
def IsEventuallyContracting {α : Type*} [PseudoMetricSpace α] (h : α → α) : Prop :=
  Continuous h ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ lam ∈ Set.Ico (0 : ℝ) 1,
    ∀ x y : α, dist (h^[N] x) (h^[N] y) ≤ lam * dist x y

/-- Definitional expansion of `IsEventuallyContracting`. -/
theorem isEventuallyContracting_def {α : Type*} [PseudoMetricSpace α] (h : α → α) :
    IsEventuallyContracting h = (Continuous h ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ lam ∈ Set.Ico (0 : ℝ) 1,
      ∀ x y : α, dist (h^[N] x) (h^[N] y) ≤ lam * dist x y) := by rfl

@[grind =]
theorem isEventuallyContracting_iff {α : Type*} [PseudoMetricSpace α] {h : α → α} :
    IsEventuallyContracting h ↔ Continuous h ∧ ∃ N : ℕ, 1 ≤ N ∧ ∃ lam ∈ Set.Ico (0 : ℝ) 1,
      ∀ x y : α, dist (h^[N] x) (h^[N] y) ≤ lam * dist x y := by rfl

/-- Every eventually contracting map on a nonempty complete metric space admits a unique fixed
point. -/
theorem existsUnique_fixedPoint_of_isEventuallyContracting {α : Type*} [MetricSpace α]
    [CompleteSpace α] [Nonempty α] {h : α → α} (hh : IsEventuallyContracting h) :
    ∃! x : α, h x = x := by
  rcases hh with ⟨_, N, _, lam, ⟨hlam₀, hlam₁⟩, hdist⟩
  let K : ℝ≥0 := ⟨lam, hlam₀⟩
  have hlip : LipschitzWith K (h^[N]) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ hdist x y
  have hcontr : ContractingWith K (h^[N]) := ⟨hlam₁, hlip⟩
  let xstar := ContractingWith.fixedPoint (h^[N]) hcontr
  have hxstar_N : Function.IsFixedPt (h^[N]) xstar := hcontr.fixedPoint_isFixedPt
  have hxstar : h xstar = xstar := by
    apply hcontr.fixedPoint_unique'
    · change (h^[N]) (h xstar) = h xstar
      rw [Function.Commute.iterate_self h N xstar, hxstar_N.eq]
    · exact hxstar_N
  refine ⟨xstar, hxstar, fun y hy ↦ ?_⟩
  have hy_N : Function.IsFixedPt (h^[N]) y := Function.IsFixedPt.iterate hy N
  exact hcontr.fixedPoint_unique hy_N

end EventuallyContracting

/-! ### Matrix Spectral Radius, Gelfand's Formula, and Perturbed Linear Recurrences -/

section SpectralRadius

open scoped Matrix Matrix.Norms.Operator

/-- The spectral radius $\rho(M) \in [0, \infty]$ of a real $l \times l$ matrix $M$, defined as the
complex spectral radius of its entrywise complexification $M \otimes_{\mathbb{R}} \mathbb{C}$. -/
noncomputable def matrixSpectralRadius {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (M.map (algebraMap ℝ ℂ))

/-- Definitional expansion of `matrixSpectralRadius`. -/
theorem matrixSpectralRadius_def {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    matrixSpectralRadius M = spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by rfl

@[simp, grind =]
theorem matrixSpectralRadius_apply {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    matrixSpectralRadius M = spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) := by rfl

private lemma linfty_opNorm_map_algebraMap_complex {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) :
    ‖A.map (algebraMap ℝ ℂ)‖ = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma gelfandRadius_map_algebraMap_complex {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    gelfandRadius (M.map (algebraMap ℝ ℂ)) = gelfandRadius M := by
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  have hpow : (M.map (algebraMap ℝ ℂ)) ^ n = (M ^ n).map (algebraMap ℝ ℂ) := by
    simpa [RingHom.mapMatrix_apply] using ((algebraMap ℝ ℂ).mapMatrix.map_pow M n).symm
  rw [hpow, linfty_opNorm_map_algebraMap_complex]

/-- **Gelfand's formula** for real matrices: `matrixSpectralRadius M` equals `ENNReal.ofReal` of the
real Gelfand radius `gelfandRadius M = lim_{k → ∞} ‖M ^ k‖ ^ (1 / k)` with respect to the
`L∞` operator norm. -/
theorem matrixSpectralRadius_eq_ofReal_gelfandRadius {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    matrixSpectralRadius M = ENNReal.ofReal (gelfandRadius M) := by
  rw [matrixSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    gelfandRadius_map_algebraMap_complex]

private lemma gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one {l : ℕ}
    (M : Matrix (Fin l) (Fin l) ℝ) :
    gelfandRadius M < 1 ↔ matrixSpectralRadius M < 1 := by
  rw [matrixSpectralRadius_eq_ofReal_gelfandRadius, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

private lemma sum_abs_mulVec_le_opNorm_transpose_mul_sum_abs {l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℝ) (v : Fin l → ℝ) :
    ∑ i, |(A *ᵥ v) i| ≤ ‖Aᵀ‖ * ∑ j, |v j| := by
  calc
    ∑ i, |(A *ᵥ v) i| = ∑ i, |∑ j, A i j * v j| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i, ∑ j, |A i j * v j| :=
      Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, |A i j|) * |v j| := by
      have hmul : ∀ i : Fin l, ∑ j : Fin l, |A i j * v j| = ∑ j : Fin l, |A i j| * |v j| :=
        fun i ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      simp_rw [hmul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j, ‖Aᵀ‖ * |v j| := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [Matrix.linfty_opNorm_def]
      have hsup : (∑ i : Fin l, ‖Aᵀ j i‖₊) ≤
          (Finset.univ : Finset (Fin l)).sup fun k ↦ ∑ i : Fin l, ‖Aᵀ k i‖₊ :=
        Finset.le_sup (f := fun k : Fin l ↦ ∑ i : Fin l, ‖Aᵀ k i‖₊) (Finset.mem_univ j)
      have hcast : (∑ i : Fin l, (‖Aᵀ j i‖₊ : ℝ)) ≤
          (((Finset.univ : Finset (Fin l)).sup fun k ↦ ∑ i : Fin l, ‖Aᵀ k i‖₊ : ℝ≥0) : ℝ) := by
        exact_mod_cast hsup
      have heq : ∑ i : Fin l, |A i j| = ∑ i : Fin l, (‖Aᵀ j i‖₊ : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      exact heq.trans_le hcast
    _ = ‖Aᵀ‖ * ∑ j, |v j| := (Finset.mul_sum _ _ _).symm

private lemma opNorm_transpose_le_max_of_l1_mulVec_bound {l : ℕ}
    {A : Matrix (Fin l) (Fin l) ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hbound : ∀ v : Fin l → ℝ, ∑ i, |(A *ᵥ v) i| ≤ lam * ∑ j, |v j|) :
    ‖Aᵀ‖ ≤ lam := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : ((Finset.univ : Finset (Fin l)).sup fun j : Fin l ↦ ∑ i : Fin l, ‖Aᵀ j i‖₊) ≤
      Real.toNNReal lam := by
    refine Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal lam hlam, NNReal.coe_sum]
    have hcol := hbound (Pi.single j 1)
    have hlhs : ∑ i : Fin l, |(A *ᵥ Pi.single j 1) i| = ∑ i : Fin l, (‖Aᵀ j i‖₊ : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct_single_one]
      simp
    have hrhs : ∑ k : Fin l, |(Pi.single j 1 : Fin l → ℝ) k| = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [hlhs, hrhs, mul_one] at hcol
    exact hcol
  exact (NNReal.coe_mono hsup).trans (Real.coe_toNNReal lam hlam).le

private lemma iterate_mulVec {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    ∀ (N : ℕ) (v : Fin l → ℝ), (fun w : Fin l → ℝ ↦ M *ᵥ w)^[N] v = (M ^ N) *ᵥ v
  | 0, v => by simp
  | N + 1, v => by
    rw [Function.iterate_succ_apply', iterate_mulVec M N v, Matrix.mulVec_mulVec, ← pow_succ']

private lemma iterate_toLp_mulVec {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    ∀ (N : ℕ) (v : PiLp 1 (fun _ : Fin l ↦ ℝ)),
      (fun w : PiLp 1 (fun _ : Fin l ↦ ℝ) ↦ WithLp.toLp 1 (M *ᵥ WithLp.ofLp w))^[N] v =
        WithLp.toLp 1 ((M ^ N) *ᵥ WithLp.ofLp v)
  | 0, v => by simp
  | N + 1, v => by
    rw [Function.iterate_succ_apply', iterate_toLp_mulVec M N v, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- If `matrixSpectralRadius M < 1`, there exist constants `C > 0` and `r ∈ [0, 1)` bounding the
$\ell^1$ vector norm of all matrix powers: `∑ j, |(M ^ n *ᵥ v) j| ≤ C * r ^ n * ∑ j, |v j|`. -/
theorem exists_pow_l1_bound_of_matrixSpectralRadius_lt_one {l : ℕ}
    {M : Matrix (Fin l) (Fin l) ℝ} (hM : matrixSpectralRadius M < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, ∀ v : Fin l → ℝ, (∑ j, |(M ^ n *ᵥ v) j|) ≤ C * r ^ n * (∑ j, |v j|) := by
  have hgM : gelfandRadius M < 1 :=
    (gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one M).mpr hM
  have hgMt : gelfandRadius Mᵀ < 1 := by
    have hpow : ∀ k : ℕ, ‖(Mᵀ) ^ k‖ ≤ (l : ℝ) * ‖M ^ k‖ := fun k ↦ by
      rw [← Matrix.transpose_pow, Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin l)).sup fun j : Fin l ↦
          ∑ i : Fin l, ‖(M ^ k)ᵀ j i‖₊) ≤ (l : ℝ≥0) * ‖M ^ k‖₊ := by
        refine Finset.sup_le fun j _ ↦ ?_
        calc
          ∑ i : Fin l, ‖(M ^ k)ᵀ j i‖₊ ≤ ∑ _ : Fin l, ‖M ^ k‖₊ :=
            Finset.sum_le_sum fun i _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm (M ^ k) i j
          _ = (l : ℝ≥0) * ‖M ^ k‖₊ := by simp
      exact_mod_cast hsup
    exact (gelfandRadius_le_of_norm_pow_le (l : ℝ) hpow).trans_lt hgM
  set r : ℝ := (gelfandRadius Mᵀ + 1) / 2
  have hr_gt : gelfandRadius Mᵀ < r := by dsimp [r]; linarith
  have hr_nonneg : 0 ≤ r := by
    have h0 := gelfandRadius_nonneg Mᵀ
    dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  obtain ⟨C, hC_pos, hC_bound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Mᵀ hr_gt
  refine ⟨C, hC_pos, r, ⟨hr_nonneg, hr_lt_one⟩, fun n v ↦ ?_⟩
  calc
    ∑ j, |(M ^ n *ᵥ v) j| ≤ ‖(M ^ n)ᵀ‖ * ∑ j, |v j| :=
      sum_abs_mulVec_le_opNorm_transpose_mul_sum_abs (M ^ n) v
    _ = ‖(Mᵀ) ^ n‖ * ∑ j, |v j| := by rw [Matrix.transpose_pow]
    _ ≤ C * r ^ n * ∑ j, |v j| :=
      mul_le_mul_of_nonneg_right (hC_bound n) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- On $\ell^1(\mathrm{Fin}\, l) = \mathrm{PiLp}\, 1\, (\mathrm{Fin}\, l \to \mathbb{R})$, the
linear map $v \mapsto M v$ is eventually contracting if and only if $\rho(M) < 1$. -/
theorem isEventuallyContracting_mulVecLin_iff_matrixSpectralRadius_lt_one {l : ℕ}
    (M : Matrix (Fin l) (Fin l) ℝ) :
    IsEventuallyContracting
      (fun v : PiLp 1 (fun _ : Fin l ↦ ℝ) ↦ WithLp.toLp 1 (M *ᵥ WithLp.ofLp v)) ↔
      matrixSpectralRadius M < 1 := by
  constructor
  · rintro ⟨_, N, hN_ge, lam, ⟨hlam₀, hlam₁⟩, hdist⟩
    have hN_ne : N ≠ 0 := Nat.ne_zero_of_lt hN_ge
    have hcol : ∀ v : Fin l → ℝ, ∑ i, |((M ^ N) *ᵥ v) i| ≤ lam * ∑ j, |v j| := fun v ↦ by
      have hd := hdist (WithLp.toLp 1 v) 0
      rw [iterate_toLp_mulVec M N (WithLp.toLp 1 v), iterate_toLp_mulVec M N 0] at hd
      have hz : WithLp.ofLp (0 : PiLp 1 (fun _ : Fin l ↦ ℝ)) = 0 := rfl
      rw [WithLp.ofLp_toLp, hz, Matrix.mulVec_zero, WithLp.toLp_zero, dist_zero_right,
        dist_zero_right, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1] at hd
      simpa only [WithLp.ofLp_toLp, Real.norm_eq_abs] using hd
    have hop : ‖(Mᵀ) ^ N‖ ≤ lam := by
      rw [← Matrix.transpose_pow]
      exact opNorm_transpose_le_max_of_l1_mulVec_bound hlam₀ hcol
    have hgMt_pow : gelfandRadius Mᵀ ^ N ≤ lam :=
      (gelfandRadius_pow_le_norm_pow Mᵀ hN_ne).trans hop
    have hgMt_lt : gelfandRadius Mᵀ < 1 := by
      by_contra! hge
      have h1 : (1 : ℝ) ≤ gelfandRadius Mᵀ ^ N := one_le_pow₀ hge
      linarith
    have hgM_le : gelfandRadius M ≤ gelfandRadius Mᵀ := by
      refine gelfandRadius_le_of_norm_pow_le (l : ℝ) fun k ↦ ?_
      rw [← Matrix.transpose_pow, Matrix.linfty_opNorm_def]
      have hsup : ((Finset.univ : Finset (Fin l)).sup fun i : Fin l ↦
          ∑ j : Fin l, ‖(M ^ k) i j‖₊) ≤ (l : ℝ≥0) * ‖(M ^ k)ᵀ‖₊ := by
        refine Finset.sup_le fun i _ ↦ ?_
        calc
          ∑ j : Fin l, ‖(M ^ k) i j‖₊ ≤ ∑ _ : Fin l, ‖(M ^ k)ᵀ‖₊ :=
            Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm (M ^ k)ᵀ j i
          _ = (l : ℝ≥0) * ‖(M ^ k)ᵀ‖₊ := by simp
      exact_mod_cast hsup
    exact (gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one M).mp (hgM_le.trans_lt hgMt_lt)
  · intro hM
    have hcont : Continuous
        (fun v : PiLp 1 (fun _ : Fin l ↦ ℝ) ↦ WithLp.toLp 1 (M *ᵥ WithLp.ofLp v)) := by
      have hmul : Continuous (fun w : Fin l → ℝ ↦ M *ᵥ w) := by fun_prop
      exact (PiLp.continuous_toLp 1 _).comp (hmul.comp (PiLp.continuous_ofLp 1 _))
    obtain ⟨C, hC_pos, r, ⟨hr₀, hr₁⟩, hpow⟩ :=
      exists_pow_l1_bound_of_matrixSpectralRadius_lt_one hM
    have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
    have hev : ∀ᶠ n : ℕ in atTop, C * r ^ n < 1 / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    let N : ℕ := max N₀ 1
    have hN_ge : 1 ≤ N := le_max_right N₀ 1
    have hCr : C * r ^ N < 1 / 2 := hN₀ N (le_max_left N₀ 1)
    have hCr_nonneg : 0 ≤ C * r ^ N := mul_nonneg hC_pos.le (pow_nonneg hr₀ N)
    refine ⟨hcont, N, hN_ge, C * r ^ N, ⟨hCr_nonneg, by linarith⟩, fun x y ↦ ?_⟩
    rw [iterate_toLp_mulVec M N x, iterate_toLp_mulVec M N y, dist_eq_norm, dist_eq_norm,
      ← WithLp.toLp_sub, ← Matrix.mulVec_sub, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simpa [WithLp.ofLp_toLp, Real.norm_eq_abs, PiLp.sub_apply] using
      hpow N (WithLp.ofLp x - WithLp.ofLp y)

/-- On `(Fin l → ℝ)` equipped with its standard supremum metric, the linear map `v ↦ M *ᵥ v` is
eventually contracting if and only if `matrixSpectralRadius M < 1`. -/
theorem isEventuallyContracting_sup_iff_matrixSpectralRadius_lt_one {l : ℕ}
    (M : Matrix (Fin l) (Fin l) ℝ) :
    IsEventuallyContracting (fun v : Fin l → ℝ ↦ M *ᵥ v) ↔ matrixSpectralRadius M < 1 := by
  constructor
  · rintro ⟨_, N, hN_ge, lam, ⟨hlam₀, hlam₁⟩, hdist⟩
    have hN_ne : N ≠ 0 := Nat.ne_zero_of_lt hN_ge
    have hop : ‖M ^ N‖ ≤ lam := by
      rw [Matrix.linfty_opNorm_eq_opNorm]
      refine ContinuousLinearMap.opNorm_le_bound _ hlam₀ fun v ↦ ?_
      have hd := hdist v 0
      rw [iterate_mulVec M N v, iterate_mulVec M N 0, Matrix.mulVec_zero,
        dist_zero_right, dist_zero_right] at hd
      exact hd
    have hgM_pow : gelfandRadius M ^ N ≤ lam :=
      (gelfandRadius_pow_le_norm_pow M hN_ne).trans hop
    have hgM_lt : gelfandRadius M < 1 := by
      by_contra! hge
      have h1 : (1 : ℝ) ≤ gelfandRadius M ^ N := one_le_pow₀ hge
      linarith
    exact (gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one M).mp hgM_lt
  · intro hM
    have hgM : gelfandRadius M < 1 :=
      (gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one M).mpr hM
    have hcont : Continuous (fun v : Fin l → ℝ ↦ M *ᵥ v) := by fun_prop
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ ‖M ^ n‖ ^ (n : ℝ)⁻¹ < (gelfandRadius M + 1) / 2 := by
      refine (eventually_ge_atTop 1).and ?_
      exact (tendsto_gelfandRadius M).eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN_ge, hN_lt⟩ := hev.exists
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge
    set r : ℝ := (gelfandRadius M + 1) / 2
    have hr_pos : 0 < r := by
      have h0 := gelfandRadius_nonneg M
      dsimp [r]; linarith
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    have hnorm_le : ‖M ^ N‖ ≤ r ^ N := by
      have h1 : (‖M ^ N‖ ^ (N : ℝ)⁻¹) ^ N ≤ r ^ N :=
        pow_le_pow_left₀ (by positivity) hN_lt.le N
      rwa [← Real.rpow_natCast _ N, ← Real.rpow_mul (norm_nonneg _),
        inv_mul_cancel₀ hN_pos.ne', Real.rpow_one] at h1
    refine ⟨hcont, N, hN_ge, r ^ N, ⟨pow_nonneg hr_pos.le N, pow_lt_one₀ hr_pos.le hr_lt_one
      (Nat.ne_zero_of_lt hN_ge)⟩, fun x y ↦ ?_⟩
    rw [iterate_mulVec M N x, iterate_mulVec M N y, dist_eq_norm, dist_eq_norm,
      ← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec (M ^ N) (x - y)).trans
      (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

private lemma linear_recurrence_unroll {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {ζ d : ℕ → Fin l → ℝ} (hrec : ∀ n, ζ (n + 1) = M *ᵥ ζ n + d n) :
    ∀ n : ℕ, ζ n = (M ^ n) *ᵥ ζ 0 + ∑ k ∈ Finset.range n, (M ^ (n - 1 - k)) *ᵥ d k
  | 0 => by simp
  | n + 1 => by
    rw [hrec n, linear_recurrence_unroll hrec n, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← pow_succ', Matrix.mulVec_sum, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hsub : n - k = (n - 1 - k) + 1 := by omega
    rw [hsub, pow_succ', Matrix.mulVec_mulVec]

private lemma sum_abs_linear_recurrence_le {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {C r : ℝ} {ζ d : ℕ → Fin l → ℝ} (hrec : ∀ n, ζ (n + 1) = M *ᵥ ζ n + d n)
    (hpow : ∀ m : ℕ, ∀ v : Fin l → ℝ, (∑ j, |(M ^ m *ᵥ v) j|) ≤ C * r ^ m * (∑ j, |v j|))
    (n : ℕ) :
    (∑ j, |ζ n j|) ≤ C * (r ^ n * (∑ j, |ζ 0 j|) +
      ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (∑ j, |d k j|)) := by
  have hunroll := linear_recurrence_unroll hrec n
  calc
    ∑ j, |ζ n j| = ∑ j, |((M ^ n) *ᵥ ζ 0 + ∑ k ∈ Finset.range n, (M ^ (n - 1 - k)) *ᵥ d k) j| := by
      rw [hunroll]
    _ ≤ (∑ j, |((M ^ n) *ᵥ ζ 0) j|) +
          ∑ j, |(∑ k ∈ Finset.range n, (M ^ (n - 1 - k)) *ᵥ d k) j| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
    _ ≤ (∑ j, |((M ^ n) *ᵥ ζ 0) j|) +
          ∑ k ∈ Finset.range n, ∑ j, |((M ^ (n - 1 - k)) *ᵥ d k) j| := by
      gcongr
      calc
        ∑ j, |(∑ k ∈ Finset.range n, (M ^ (n - 1 - k)) *ᵥ d k) j|
            = ∑ j, |∑ k ∈ Finset.range n, ((M ^ (n - 1 - k)) *ᵥ d k) j| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_apply]
        _ ≤ ∑ j, ∑ k ∈ Finset.range n, |((M ^ (n - 1 - k)) *ᵥ d k) j| :=
              Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, ∑ j, |((M ^ (n - 1 - k)) *ᵥ d k) j| := Finset.sum_comm
    _ ≤ C * r ^ n * (∑ j, |ζ 0 j|) +
          ∑ k ∈ Finset.range n, C * r ^ (n - 1 - k) * (∑ j, |d k j|) := by
      gcongr with k _
      · exact hpow n (ζ 0)
      · exact hpow (n - 1 - k) (d k)
    _ = C * (r ^ n * (∑ j, |ζ 0 j|) +
          ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * (∑ j, |d k j|)) := by
      rw [mul_add, ← mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_assoc C _ _

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    ∀ n : ℕ, Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P
  | 0 => by simp
  | n + 1 => by
    have hadd : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), f k ω) =
        (fun ω ↦ (∑ k ∈ Finset.range n, f k ω) + f n ω) :=
      funext fun ω ↦ Finset.sum_range_succ (fun k ↦ f k ω) n
    rw [hadd]
    exact (integrable_sum_range hf n).add (hf n)

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) :
    ∀ n : ℕ, ∫ ω, (∑ k ∈ Finset.range n, f k ω) ∂P = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P
  | 0 => by simp
  | n + 1 => by
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hf n) (hf n), integral_sum_range hf n]

private lemma integral_l1_le_convolution_of_matrixSpectralRadius_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : ℕ}
    {M : Matrix (Fin l) (Fin l) ℝ} {ζ d : ℕ → Ω → Fin l → ℝ} {C r : ℝ}
    (hrec : ∀ n ω, ζ (n + 1) ω = M *ᵥ ζ n ω + d n ω)
    (hpow : ∀ m : ℕ, ∀ v : Fin l → ℝ, (∑ j, |(M ^ m *ᵥ v) j|) ≤ C * r ^ m * (∑ j, |v j|))
    (hint₀ : Integrable (fun ω ↦ ∑ j, |ζ 0 ω j|) P)
    (hint_d : ∀ n, Integrable (fun ω ↦ ∑ j, |d n ω j|) P) (n : ℕ) :
    ∫ ω, (∑ j, |ζ n ω j|) ∂P ≤
      C * (r ^ n * ∫ ω, (∑ j, |ζ 0 ω j|) ∂P +
        ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * ∫ ω, (∑ j, |d k ω j|) ∂P) := by
  let term : ℕ → Ω → ℝ := fun k ω ↦ r ^ (n - 1 - k) * (∑ j, |d k ω j|)
  have hterm_int : ∀ k, Integrable (term k) P := fun k ↦ (hint_d k).const_mul _
  let g : Ω → ℝ := fun ω ↦ C * (r ^ n * (∑ j, |ζ 0 ω j|) +
    ∑ k ∈ Finset.range n, term k ω)
  have hg_int : Integrable g P :=
    ((hint₀.const_mul (r ^ n)).add (integrable_sum_range hterm_int n)).const_mul C
  have hnn : 0 ≤ᵐ[P] fun ω ↦ ∑ j, |ζ n ω j| :=
    ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hle : (fun ω ↦ ∑ j, |ζ n ω j|) ≤ᵐ[P] g :=
    ae_of_all _ fun ω ↦
      sum_abs_linear_recurrence_le (ζ := fun m ↦ ζ m ω) (d := fun m ↦ d m ω)
        (fun m ↦ hrec m ω) hpow n
  calc
    ∫ ω, (∑ j, |ζ n ω j|) ∂P ≤ ∫ ω, g ω ∂P := integral_mono_of_nonneg hnn hg_int hle
    _ = C * (r ^ n * ∫ ω, (∑ j, |ζ 0 ω j|) ∂P +
          ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * ∫ ω, (∑ j, |d k ω j|) ∂P) := by
      dsimp [g]
      rw [integral_const_mul, integral_add (hint₀.const_mul _) (integrable_sum_range hterm_int n),
        integral_const_mul, integral_sum_range hterm_int n]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

private lemma geom_convolution_succ {r z₀ : ℝ} {b : ℕ → ℝ} (n : ℕ) :
    r ^ (n + 1) * z₀ + ∑ k ∈ Finset.range (n + 1), r ^ (n - k) * b k =
      r * (r ^ n * z₀ + ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * b k) + b n := by
  rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, add_assoc]
  congr 1
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hsub : n - k = (n - 1 - k) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

/-- Perturbed stable linear recurrence in expectation: if `ζ (n + 1) ω = M *ᵥ ζ n ω + d n ω` with
`matrixSpectralRadius M < 1`, integrable initial $\ell^1$ state norm and disturbances, and
`E[‖d_n‖₁] → 0`, then `E[‖ζ_n‖₁] → 0`. -/
theorem tendsto_l1_expectation_zero_of_matrixSpectralRadius_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : ℕ}
    {M : Matrix (Fin l) (Fin l) ℝ} {ζ d : ℕ → Ω → Fin l → ℝ}
    (hrec : ∀ n ω, ζ (n + 1) ω = M *ᵥ ζ n ω + d n ω)
    (hM : matrixSpectralRadius M < 1)
    (_hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j, |ζ 0 ω j|) P)
    (_hd_meas : ∀ n, AEMeasurable (d n) P)
    (hint_d : ∀ n, Integrable (fun ω ↦ ∑ j, |d n ω j|) P)
    (hd_lim : Tendsto (fun n ↦ ∫ ω, (∑ j, |d n ω j|) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (∑ j, |ζ n ω j|) ∂P) atTop (𝓝 0) := by
  obtain ⟨C, _, r, ⟨hr₀, hr₁⟩, hpow⟩ :=
    exists_pow_l1_bound_of_matrixSpectralRadius_lt_one hM
  let b : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j, |d n ω j|) ∂P
  let z : ℕ → ℝ := fun n ↦ r ^ n * (∫ ω, (∑ j, |ζ 0 ω j|) ∂P) +
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * b k
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz0_nonneg : 0 ≤ ∫ ω, (∑ j, |ζ 0 ω j|) ∂P :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_nonneg : ∀ n, 0 ≤ z n := fun n ↦
    add_nonneg (mul_nonneg (pow_nonneg hr₀ n) hz0_nonneg)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr₀ _) (hb_nonneg k))
  have hz_rec : ∀ n, z (n + 1) ≤ r * z n + b n := fun n ↦ (geom_convolution_succ n).le
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add hz_nonneg hb_nonneg hr₀ hr₁ hz_rec hd_lim
  refine squeeze_zero (g := fun n ↦ C * z n)
    (fun n ↦ integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (fun n ↦ integral_l1_le_convolution_of_matrixSpectralRadius_lt_one hrec hpow hint₀ hint_d n) ?_
  simpa using tendsto_const_nhds.mul hz_lim

/-- Convergence-rate version of `tendsto_l1_expectation_zero_of_matrixSpectralRadius_lt_one`: if
`E[‖d_n‖₁] ≤ C_d * a n` eventually for a positive rate sequence `(a n)` with `a n / a (n + 1) → 1`,
then `E[‖ζ_n‖₁] ≤ B * a n` eventually for some `B ≥ 0`. -/
theorem exists_eventually_l1_expectation_le_mul_of_matrixSpectralRadius_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : ℕ}
    {M : Matrix (Fin l) (Fin l) ℝ} {ζ d : ℕ → Ω → Fin l → ℝ} {a : ℕ → ℝ}
    (hrec : ∀ n ω, ζ (n + 1) ω = M *ᵥ ζ n ω + d n ω)
    (hM : matrixSpectralRadius M < 1)
    (_hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j, |ζ 0 ω j|) P)
    (_hd_meas : ∀ n, AEMeasurable (d n) P)
    (hint_d : ∀ n, Integrable (fun ω ↦ ∑ j, |d n ω j|) P)
    (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (ha_ratio : Tendsto (fun n ↦ a n / a (n + 1)) atTop (𝓝 1))
    (hd_rate : ∃ C_d : ℝ, ∀ᶠ n in atTop, ∫ ω, (∑ j, |d n ω j|) ∂P ≤ C_d * a n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∫ ω, (∑ j, |ζ n ω j|) ∂P ≤ B * a n := by
  obtain ⟨C, hC_pos, r, ⟨hr₀, hr₁⟩, hpow⟩ :=
    exists_pow_l1_bound_of_matrixSpectralRadius_lt_one hM
  let b : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j, |d n ω j|) ∂P
  let z : ℕ → ℝ := fun n ↦ r ^ n * (∫ ω, (∑ j, |ζ 0 ω j|) ∂P) +
    ∑ k ∈ Finset.range n, r ^ (n - 1 - k) * b k
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz0_nonneg : 0 ≤ ∫ ω, (∑ j, |ζ 0 ω j|) ∂P :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_nonneg : ∀ n, 0 ≤ z n := fun n ↦
    add_nonneg (mul_nonneg (pow_nonneg hr₀ n) hz0_nonneg)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hr₀ _) (hb_nonneg k))
  have hz_rec : ∀ n, z (n + 1) ≤ r * z n + b n := fun n ↦ (geom_convolution_succ n).le
  obtain ⟨B₀, hB₀_nonneg, hB₀_ev⟩ :=
    exists_eventually_le_mul_of_le_mul_add hz_nonneg hr₀ hr₁ hz_rec ha_pos ha_ratio hd_rate
  refine ⟨C * B₀, mul_nonneg hC_pos.le hB₀_nonneg, hB₀_ev.mono fun n hn ↦ ?_⟩
  calc
    ∫ ω, (∑ j, |ζ n ω j|) ∂P ≤ C * z n :=
      integral_l1_le_convolution_of_matrixSpectralRadius_lt_one hrec hpow hint₀ hint_d n
    _ ≤ C * (B₀ * a n) := mul_le_mul_of_nonneg_left hn hC_pos.le
    _ = C * B₀ * a n := (mul_assoc C B₀ (a n)).symm

end SpectralRadius

/-! ### Euler-Discretized Single-Pendulum Tracking Matrix -/

section Pendulum

open scoped Matrix Matrix.Norms.Operator

/-- The $2 \times 2$ closed-loop linear tracking matrix
$\begin{pmatrix} 1 & \Delta \\ -\Delta K_1 & 1 - \Delta K_2 \end{pmatrix}$ for Euler-discretized
single-pendulum model-reference adaptive control with step size `Δ` and feedback gains `K₁, K₂`. -/
def pendulumMatrix (Δ K₁ K₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => Δ
    | 1, 0 => -Δ * K₁
    | 1, 1 => 1 - Δ * K₂

/-- Definitional expansion of `pendulumMatrix`. -/
theorem pendulumMatrix_def (Δ K₁ K₂ : ℝ) :
    pendulumMatrix Δ K₁ K₂ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => Δ
      | 1, 0 => -Δ * K₁
      | 1, 1 => 1 - Δ * K₂ := by rfl

@[simp, grind =]
theorem pendulumMatrix_zero_zero (Δ K₁ K₂ : ℝ) : pendulumMatrix Δ K₁ K₂ 0 0 = 1 := by rfl

@[simp, grind =]
theorem pendulumMatrix_zero_one (Δ K₁ K₂ : ℝ) : pendulumMatrix Δ K₁ K₂ 0 1 = Δ := by rfl

@[simp, grind =]
theorem pendulumMatrix_one_zero (Δ K₁ K₂ : ℝ) : pendulumMatrix Δ K₁ K₂ 1 0 = -Δ * K₁ := by rfl

@[simp, grind =]
theorem pendulumMatrix_one_one (Δ K₁ K₂ : ℝ) : pendulumMatrix Δ K₁ K₂ 1 1 = 1 - Δ * K₂ := by rfl

private lemma mat2_mul_entries (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 ∧
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 ∧
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 ∧
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- At sampling period `Δ = 1 / 10` and unit gains `K₁ = K₂ = 1`, the Euler-discretized pendulum
tracking matrix has spectral radius strictly smaller than `1`. -/
theorem matrixSpectralRadius_pendulumMatrix_lt_one :
    matrixSpectralRadius (pendulumMatrix (1 / 10) 1 1) < 1 := by
  set A := pendulumMatrix (1 / 10) 1 1
  have hA : A 0 0 = 1 ∧ A 0 1 = 1 / 10 ∧ A 1 0 = -(1 / 10) ∧ A 1 1 = 9 / 10 := by
    dsimp [A]
    norm_num
  set A2 := A * A
  have hA2 : A2 0 0 = 99 / 100 ∧ A2 0 1 = 19 / 100 ∧ A2 1 0 = -(19 / 100) ∧ A2 1 1 = 4 / 5 := by
    have hm := mat2_mul_entries A A
    dsimp [A2]
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
    norm_num
  set A4 := A2 * A2
  have hA4 : A4 0 0 = 118 / 125 ∧ A4 0 1 = 3401 / 10000 ∧
      A4 1 0 = -(3401 / 10000) ∧ A4 1 1 = 6039 / 10000 := by
    have hm := mat2_mul_entries A2 A2
    dsimp [A4]
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hA2.1, hA2.2.1, hA2.2.2.1, hA2.2.2.2]
    norm_num
  set A8 := A4 * A4
  have hA8 : A8 0 0 = 77546799 / 100000000 ∧ A8 0 1 = 52644079 / 100000000 ∧
      A8 1 0 = -(52644079 / 100000000) ∧ A8 1 1 = 77821 / 312500 := by
    have hm := mat2_mul_entries A4 A4
    dsimp [A8]
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hA4.1, hA4.2.1, hA4.2.2.1, hA4.2.2.2]
    norm_num
  set A16 := A8 * A8
  have hA16 : A16 0 0 = 5065792158419 / 15625000000000 ∧
      A16 0 1 = 5393360571748001 / 10000000000000000 ∧
      A16 1 0 = -(5393360571748001 / 10000000000000000) ∧
      A16 1 1 = -(2151253590359841 / 10000000000000000) := by
    have hm := mat2_mul_entries A8 A8
    dsimp [A16]
    rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hA8.1, hA8.2.1, hA8.2.2.1, hA8.2.2.2]
    norm_num
  have hpow16 : A ^ 16 = A16 := by
    dsimp [A16, A8, A4, A2]
    norm_num [pow_succ, Matrix.mul_assoc]
  have hnorm_lt : ‖A ^ 16‖ < 1 := by
    rw [hpow16, Matrix.linfty_opNorm_def]
    have hsup : ((Finset.univ : Finset (Fin 2)).sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A16 i j‖₊) <
        (9 / 10 : ℝ≥0) := by
      rw [Finset.sup_lt_iff (by norm_num : (0 : ℝ≥0) < 9 / 10)]
      rintro ⟨i, hi⟩ _
      interval_cases i
      · change ∑ j : Fin 2, ‖A16 0 j‖₊ < 9 / 10
        rw [Fin.sum_univ_two, ← NNReal.coe_lt_coe]
        push_cast
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hA16.1, hA16.2.1]
        norm_num
      · change ∑ j : Fin 2, ‖A16 1 j‖₊ < 9 / 10
        rw [Fin.sum_univ_two, ← NNReal.coe_lt_coe]
        push_cast
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hA16.2.2.1, hA16.2.2.2]
        norm_num
    exact (NNReal.coe_lt_coe.mpr hsup).trans (by norm_num)
  have hg_lt : gelfandRadius A < 1 := by
    have hle := gelfandRadius_le_norm_pow A (n := 16) (by decide)
    have hrpow_lt : ‖A ^ 16‖ ^ (16 : ℝ)⁻¹ < 1 :=
      Real.rpow_lt_one (norm_nonneg _) hnorm_lt (by norm_num)
    exact hle.trans_lt hrpow_lt
  exact (gelfandRadius_lt_one_iff_matrixSpectralRadius_lt_one A).mp hg_lt

/-- Although `pendulumMatrix (1 / 10) 1 1` is Schur stable (`matrixSpectralRadius < 1`) and hence
eventually contracting on $\ell^1$, it strictly expands the $\ell^1$ norm of `(1, 0)` in a single
step (`11 / 10 > 1`). -/
theorem not_one_step_l1_contraction_pendulumMatrix :
    ∑ j : Fin 2, |(pendulumMatrix (1 / 10) 1 1 *ᵥ ![1, 0]) j| >
      ∑ j : Fin 2, |(![1, 0] : Fin 2 → ℝ) j| := by
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, pendulumMatrix_zero_zero, pendulumMatrix_zero_one,
    pendulumMatrix_one_zero, pendulumMatrix_one_one]
  norm_num

end Pendulum

end Papers.arxiv_2310_07039
