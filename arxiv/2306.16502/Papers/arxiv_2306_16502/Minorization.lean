module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.Defs
public import Papers.arxiv_2306_16502.MarkovChainDefs
public import Papers.arxiv_2306_16502.ConvergenceSGDA
public import Papers.arxiv_2306_16502.Convergence

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Minorization Condition, Petite Sets, and Dependent-Noise Erratum Witness

One-step Lebesgue minorization on arbitrary closed balls and Lyapunov energy sublevel sets for
constant step-size SGDA and double step-size SEG (`lem:minor` / `lem:minor-app`), small-set and
petite-set corollaries, and a 1D counterexample showing that omitting independence in
`\label{asm:uniformbound}` (`LiteralWeakUniformBound`) breaks minorization and
`volume`-irreducibility, formalized under standard Lean axioms.

## Main declarations

- **Closed-ball & sublevel minorization**: `HasDecomposedUniformBoundedDensity.isMarkovKernel`,
  `sgdaKernel_minorization_closedBall`, `segKernel_minorization_closedBall_of_linearGrowth`,
  `segKernel_minorization_closedBall`, `lyapunovEnergy_sublevel_eq_closedBall`,
  `sgdaKernel_minorization_sublevel`, `segKernel_minorization_sublevel`,
  `sgdaKernel_sublevel_isPetiteSet`, `segKernel_sublevel_isPetiteSet`,
  `lem_minor_sgda`, `lem_minor_seg`, `lem_minor`.
- **Erratum witness**: `erratum_literalWeakUniformBound_not_minorized`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Body/Results.tex`: `\label{asm:uniformbound}`, `\label{eq:main:minor}`.
- `Appendix/App-minor.tex`: `\label{lem:minor-app}` (`Appendix/App-minor.tex:7-70`).

## Formalization Notes

1. In `\label{asm:uniformbound}` (`Body/Results.tex:25`), omitting independence of
   `(U_t^a(x), U_t^b(x))` and tightness of `U_t^b(x)` allows `U_t^b(x) = -U_t^a(x)`, giving
   deterministic zero noise (`erratum_literalWeakUniformBound_not_minorized`) that violates both
   minorization on `closedBall 0 1` and `volume`-irreducibility.
2. In `\label{lem:minor-app}` (`Appendix/App-minor.tex:59`), the SEG lower bound evaluates
   `op(ρ)` outside the outer `u₁`-integral; conditioning on `u₁ ∈ closedBall 0 (1 + R_b)` forces
   `segHalfStep V gamma x u₁` into a fixed bounded ball `C_half` and avoids the typo.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology

/-! ### 1. Noise-Decomposition Markovity and Closed-Ball Lebesgue Normalization -/

section MinorizationHelpers

variable {d : ℕ}

/-- Any noise kernel satisfying `HasDecomposedUniformBoundedDensity` is a Markov kernel. -/
theorem HasDecomposedUniformBoundedDensity.isMarkovKernel
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hdecomp : HasDecomposedUniformBoundedDensity νU) :
    IsMarkovKernel νU := by
  rw [hasDecomposedUniformBoundedDensity_iff] at hdecomp
  obtain ⟨νUa, νUb, _, _, _, hMa, hMb, hsum, -⟩ := hdecomp
  refine ⟨fun x ↦ ?_⟩
  rw [hsum x]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.add measurable_snd).aemeasurable).mpr inferInstance

/-- In `EuclideanSpace ℝ (Fin d)` for any `d : ℕ` (including `d = 0`), every closed ball of
positive radius `r > 0` has strictly positive Lebesgue volume. -/
lemma volume_closedBall_pos (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r) := by
  by_cases hd : d = 0
  · subst hd
    rw [volume_euclideanSpace_eq_dirac,
      Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
      Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) x,
      indicator_of_mem (Metric.mem_closedBall_self hr.le)]
    exact zero_lt_one
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    rw [EuclideanSpace.volume_closedBall]
    have hgam : 0 < Real.Gamma (((Fintype.card (Fin d) : ℕ) : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hcoeff : 0 < Real.sqrt Real.pi ^ Fintype.card (Fin d) /
        Real.Gamma (((Fintype.card (Fin d) : ℕ) : ℝ) / 2 + 1) := by positivity
    exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (ENNReal.ofReal_pos.mpr hcoeff).ne'

/-- In `EuclideanSpace ℝ (Fin d)` for any `d : ℕ`, every closed ball has finite Lebesgue volume. -/
lemma volume_closedBall_lt_top (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall x r) < ∞ :=
  (isCompact_closedBall x r).measure_lt_top

private lemma isProbabilityMeasure_normalized_closedBall (xStar : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
    IsProbabilityMeasure ((volume C)⁻¹ • volume.restrict C) := by
  intro C
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    ENNReal.inv_mul_cancel (volume_closedBall_pos xStar hr).ne'
      (volume_closedBall_lt_top xStar r).ne]

private lemma preimage_noise_mem_closedBall
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L ag r rHalf R_b : ℝ} (hlg : HasLinearGrowth V L) (hag : 0 < ag)
    {xStar x xHalf u_a u_b : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall xStar r)
    (hxHalf : xHalf ∈ Metric.closedBall xStar rHalf)
    (hy : (x - ag • V xHalf) + (-ag) • (u_a + u_b) ∈ Metric.closedBall xStar r)
    (hub : u_b ∈ Metric.closedBall 0 R_b) :
    u_a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (ag⁻¹ * (2 * r) + L * (1 + ‖xStar‖ + rHalf) + R_b) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hxHalf hy
  rw [Metric.mem_closedBall, dist_zero_right] at hub ⊢
  have hxy : ‖x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b))‖ ≤ 2 * r := by
    calc ‖x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b))‖
        = ‖(x - xStar) - ((x - ag • V xHalf) + (-ag) • (u_a + u_b) - xStar)‖ := by abel_nf
      _ ≤ ‖x - xStar‖ + ‖(x - ag • V xHalf) + (-ag) • (u_a + u_b) - xStar‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hxHalf_n : ‖xHalf‖ ≤ ‖xStar‖ + rHalf := by
    calc ‖xHalf‖ = ‖xStar + (xHalf - xStar)‖ := by abel_nf
      _ ≤ ‖xStar‖ + ‖xHalf - xStar‖ := norm_add_le _ _
      _ ≤ ‖xStar‖ + rHalf := by linarith
  have hVxHalf : ‖V xHalf‖ ≤ L * (1 + ‖xStar‖ + rHalf) :=
    (hlg.bound xHalf).trans (mul_le_mul_of_nonneg_left (by linarith) hlg.pos.le)
  have hua_eq : u_a =
      ag⁻¹ • (x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b))) - V xHalf - u_b := by
    rw [show x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b)) = ag • (V xHalf + u_a + u_b) by
      module, smul_smul, inv_mul_cancel₀ hag.ne', one_smul]
    abel
  rw [hua_eq]
  calc ‖ag⁻¹ • (x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b))) - V xHalf - u_b‖
      ≤ ‖ag⁻¹ • (x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b))) - V xHalf‖ + ‖u_b‖ :=
        norm_sub_le _ _
    _ ≤ ‖ag⁻¹ • (x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b)))‖ + ‖V xHalf‖ + ‖u_b‖ := by
        linarith [norm_sub_le (ag⁻¹ • (x - ((x - ag • V xHalf) + (-ag) • (u_a + u_b)))) (V xHalf)]
    _ ≤ ag⁻¹ * (2 * r) + L * (1 + ‖xStar‖ + rHalf) + R_b := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hag).le]
        linarith [mul_le_mul_of_nonneg_left hxy (inv_pos.mpr hag).le]

private lemma affine_sum_noise_minorization
    {νUa νUb : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure νUa] [IsProbabilityMeasure νUb]
    {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdens : νUa = volume.withDensity (fun z ↦ ENNReal.ofReal (p z)))
    {K B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (w₀ : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    {R_b c q_b : ℝ} (hc : 0 < c)
    (hK : ∀ z ∈ K, c ≤ p z)
    (hb : ENNReal.ofReal q_b ≤ νUb (Metric.closedBall 0 R_b))
    (hpre : ∀ u_b ∈ Metric.closedBall 0 R_b, ∀ u_a, w₀ + r₀ • (u_a + u_b) ∈ B → u_a ∈ K) :
    ENNReal.ofReal (c * (|r₀| ^ d)⁻¹ * q_b) * volume B ≤
      ((νUa.prod νUb).map (fun q ↦ q.1 + q.2)) {u | w₀ + r₀ • u ∈ B} := by
  have hm_add : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q.1 + q.2) := measurable_fst.add measurable_snd
  have hm_aff : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ w₀ + r₀ • u) :=
    (continuous_const.add (continuous_id.const_smul r₀)).measurable
  have hB_pre : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | w₀ + r₀ • u ∈ B} := hB.preimage hm_aff
  have hS_meas : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      w₀ + r₀ • (q.1 + q.2) ∈ B} := hB_pre.preimage hm_add
  rw [Measure.map_apply hm_add hB_pre]
  change ENNReal.ofReal (c * (|r₀| ^ d)⁻¹ * q_b) * volume B ≤
    (νUa.prod νUb) {q | w₀ + r₀ • (q.1 + q.2) ∈ B}
  rw [Measure.prod_apply_symm hS_meas]
  have hpt : ∀ u_b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_b,
      ENNReal.ofReal (c * (|r₀| ^ d)⁻¹) * volume B ≤
        νUa ((fun u_a ↦ (u_a, u_b)) ⁻¹' {q | w₀ + r₀ • (q.1 + q.2) ∈ B}) := by
    intro u_b hu_b
    let T : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun u_a ↦ (u_a, u_b)) ⁻¹' {q | w₀ + r₀ • (q.1 + q.2) ∈ B}
    have hT_eq : T = (fun u_a ↦ (w₀ + r₀ • u_b) + r₀ • u_a) ⁻¹' B := by
      ext u_a
      simp only [T, mem_preimage, mem_ofPred_eq, smul_add, add_assoc,
        add_comm (r₀ • u_a) (r₀ • u_b)]
    have hT_meas : MeasurableSet T := hS_meas.preimage (measurable_id.prodMk measurable_const)
    have hdens_ge : ENNReal.ofReal c * volume T ≤ νUa T := by
      rw [hdens, withDensity_apply _ hT_meas, ← setLIntegral_const T (ENNReal.ofReal c)]
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' hT_meas]
      exact Filter.Eventually.of_forall fun u_a hu_a ↦
        ENNReal.ofReal_le_ofReal (hK u_a (hpre u_b hu_b u_a hu_a))
    have hvol_T : volume T = ENNReal.ofReal ((|r₀| ^ d)⁻¹) * volume B := by
      rw [hT_eq, Measure.addHaar_preimage_add_smul volume (w₀ + r₀ • u_b) hr₀ B,
        finrank_euclideanSpace_fin, abs_inv, abs_pow]
    calc ENNReal.ofReal (c * (|r₀| ^ d)⁻¹) * volume B
        = ENNReal.ofReal c * (ENNReal.ofReal ((|r₀| ^ d)⁻¹) * volume B) := by
          rw [ENNReal.ofReal_mul hc.le, mul_assoc]
      _ = ENNReal.ofReal c * volume T := by rw [hvol_T]
      _ ≤ νUa T := hdens_ge
  calc ENNReal.ofReal (c * (|r₀| ^ d)⁻¹ * q_b) * volume B
      = (ENNReal.ofReal (c * (|r₀| ^ d)⁻¹) * volume B) * ENNReal.ofReal q_b := by
        rw [ENNReal.ofReal_mul (mul_nonneg hc.le (by positivity))]; ring
    _ ≤ (ENNReal.ofReal (c * (|r₀| ^ d)⁻¹) * volume B) *
          νUb (Metric.closedBall 0 R_b) := mul_le_mul_right hb _
    _ = ∫⁻ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_b,
          ENNReal.ofReal (c * (|r₀| ^ d)⁻¹) * volume B ∂νUb := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ u_b in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_b,
          νUa ((fun u_a ↦ (u_a, u_b)) ⁻¹' {q | w₀ + r₀ • (q.1 + q.2) ∈ B}) ∂νUb := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Filter.Eventually.of_forall hpt
    _ ≤ ∫⁻ u_b, νUa ((fun u_a ↦ (u_a, u_b)) ⁻¹' {q | w₀ + r₀ • (q.1 + q.2) ∈ B}) ∂νUb :=
        setLIntegral_le_lintegral _ _

end MinorizationHelpers

/-! ### 2. Closed-Ball and Energy-Sublevel Minorization (`lem:minor`) -/

section MinorizationTheorems

variable {d : ℕ}

/-- Closed-ball minorization for `sgdaKernel`: for any center `xStar` and radius `r > 0`,
`C := Metric.closedBall xStar r` satisfies `SatisfiesMinorization` with respect to the normalized
Lebesgue measure `(volume C)⁻¹ • volume.restrict C`. -/
theorem sgdaKernel_minorization_closedBall
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, SatisfiesMinorization (sgdaKernel V gamma νU) C δ ν := by
  intro C ν
  have hMνU : IsMarkovKernel νU := hdecomp.isMarkovKernel
  rw [hasDecomposedUniformBoundedDensity_iff] at hdecomp
  obtain ⟨νUa, νUb, p, _, _, hMa, hMb, hsum, hdens, hlb, hball_b⟩ := hdecomp
  obtain ⟨R_b, _, q_b, hqb, hball_bound⟩ := hball_b C Metric.isBounded_closedBall
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (gamma⁻¹ * (2 * r) + L * (1 + ‖xStar‖ + r) + R_b)
  obtain ⟨c, hc, hK_bound⟩ := hlb C K Metric.isBounded_closedBall Metric.isBounded_closedBall
  have hvol_pos : 0 < volume C := volume_closedBall_pos xStar hr
  have hvol_lt : volume C < ∞ := volume_closedBall_lt_top xStar r
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_normalized_closedBall xStar hr
  have hC_meas : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  let δ : ℝ := c * (|-gamma| ^ d)⁻¹ * q_b * (volume C).toReal
  have hga : 0 < (|-gamma| ^ d)⁻¹ :=
    inv_pos.mpr (pow_pos (abs_pos.mpr (neg_ne_zero.mpr hgamma.ne')) d)
  have hδ_pos : 0 < δ :=
    mul_pos (mul_pos (mul_pos hc hga) hqb) (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  refine ⟨δ, hδ_pos, satisfiesMinorization_iff_indicator_le.mpr
    ⟨hδ_pos, hC_meas, hprob, ?_, ?_, fun x A hA ↦ ?_⟩⟩
  · simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas, inter_self]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne
  · simp [ν, smul_apply, Measure.restrict_apply hC_meas.compl]
  · by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      let B : Set (EuclideanSpace ℝ (Fin d)) := A ∩ C
      have hB_meas : MeasurableSet B := hA.inter hC_meas
      have haff := affine_sum_noise_minorization
        (hdens := hdens x) (hB := hB_meas) (w₀ := x - gamma • V x) (r₀ := -gamma)
        (neg_ne_zero.mpr hgamma.ne') hc (fun z hz ↦ hK_bound x hx z hz) (hball_bound x hx)
        (fun u_b hu_b u_a hyB ↦
          preimage_noise_mem_closedBall hlg hgamma hx hx hyB.2 hu_b)
      have hset_eq : {u : EuclideanSpace ℝ (Fin d) | (x - gamma • V x) + (-gamma) • u ∈ B} =
          {u | sgdaStep V gamma x u ∈ B} := by
        ext u; simp only [mem_ofPred_eq, sgdaStep_apply, neg_smul, smul_add]; abel_nf
      have hvol_eq : ENNReal.ofReal (volume C).toReal * ν A = volume B := by
        rw [ENNReal.ofReal_toReal hvol_lt.ne]
        simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hA, B]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne, one_mul]
      calc ENNReal.ofReal δ * ν A
          = ENNReal.ofReal (c * (|-gamma| ^ d)⁻¹ * q_b) *
              (ENNReal.ofReal (volume C).toReal * ν A) := by
            rw [show δ = c * (|-gamma| ^ d)⁻¹ * q_b * (volume C).toReal from rfl,
              ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc.le hga.le) hqb.le), mul_assoc]
        _ = ENNReal.ofReal (c * (|-gamma| ^ d)⁻¹ * q_b) * volume B := by rw [hvol_eq]
        _ ≤ ((νUa x).prod (νUb x)).map (fun q ↦ q.1 + q.2)
              {u | (x - gamma • V x) + (-gamma) • u ∈ B} := haff
        _ = sgdaKernel V gamma νU x B := by
            rw [← hsum x, hset_eq, sgdaKernel_apply_set hV gamma νU x hB_meas]
        _ ≤ sgdaKernel V gamma νU x A := measure_mono inter_subset_left
    · simp [hx]

/-- Closed-ball minorization for `segKernel` under `Measurable V` and `HasLinearGrowth V L`. -/
theorem segKernel_minorization_closedBall_of_linearGrowth
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L alpha gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L)
    (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, SatisfiesMinorization (segKernel V alpha gamma νU) C δ ν := by
  intro C ν
  have hMνU : IsMarkovKernel νU := hdecomp.isMarkovKernel
  rw [hasDecomposedUniformBoundedDensity_iff] at hdecomp
  obtain ⟨νUa, νUb, p, _, _, hMa, hMb, hsum, hdens, hlb, hball_b⟩ := hdecomp
  obtain ⟨R₁b, _, q₁b, hq1b, hball_b1⟩ := hball_b C Metric.isBounded_closedBall
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  obtain ⟨c₁, hc₁, hc1_lb⟩ := hlb C K₁ Metric.isBounded_closedBall Metric.isBounded_closedBall
  have hK1_pos : 0 < volume K₁ := volume_closedBall_pos 0 zero_lt_one
  have hK1_lt : volume K₁ < ∞ := volume_closedBall_lt_top 0 1
  let R₁ : ℝ := 1 + R₁b
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R₁
  let m₁ : ℝ := c₁ * (volume K₁).toReal * q₁b
  have hm₁_pos : 0 < m₁ :=
    mul_pos (mul_pos hc₁ (ENNReal.toReal_pos hK1_pos.ne' hK1_lt.ne)) hq1b
  have hS1_mass : ∀ x ∈ C, ENNReal.ofReal m₁ ≤ νU x S₁ := by
    intro x hx
    have hK1_meas : MeasurableSet K₁ := Metric.isClosed_closedBall.measurableSet
    have hm_add : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        q.1 + q.2) := measurable_fst.add measurable_snd
    have hsub : K₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁b ⊆
        (fun q ↦ q.1 + q.2) ⁻¹' S₁ := by
      rintro ⟨u₁a, u₁b⟩ ⟨ha, hb⟩
      simp only [mem_preimage, K₁, S₁, Metric.mem_closedBall, dist_zero_right] at ha hb ⊢
      exact (norm_add_le u₁a u₁b).trans (add_le_add ha hb)
    have hνUa_K1 : ENNReal.ofReal (c₁ * (volume K₁).toReal) ≤ νUa x K₁ := by
      rw [hdens x, withDensity_apply _ hK1_meas, ENNReal.ofReal_mul hc₁.le,
        ENNReal.ofReal_toReal hK1_lt.ne, ← setLIntegral_const K₁ (ENNReal.ofReal c₁)]
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' hK1_meas]
      exact Filter.Eventually.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal (hc1_lb x hx z hz)
    calc ENNReal.ofReal m₁
        = ENNReal.ofReal (c₁ * (volume K₁).toReal) * ENNReal.ofReal q₁b := by
          dsimp only [m₁]; rw [ENNReal.ofReal_mul (mul_nonneg hc₁.le ENNReal.toReal_nonneg)]
      _ ≤ νUa x K₁ * νUb x (Metric.closedBall 0 R₁b) := mul_le_mul' hνUa_K1 (hball_b1 x hx)
      _ = ((νUa x).prod (νUb x)) (K₁ ×ˢ Metric.closedBall 0 R₁b) := (Measure.prod_prod _ _).symm
      _ ≤ ((νUa x).prod (νUb x)) ((fun q ↦ q.1 + q.2) ⁻¹' S₁) := measure_mono hsub
      _ = νU x S₁ := by
          rw [hsum x, Measure.map_apply hm_add Metric.isClosed_closedBall.measurableSet]
  let r_half : ℝ := r + gamma * (L * (1 + ‖xStar‖ + r) + R₁)
  let C_half : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r_half
  have h_half_mem : ∀ x ∈ C, ∀ u₁ ∈ S₁, segHalfStep V gamma x u₁ ∈ C_half := by
    intro x hx u₁ hu₁
    have hx_le : ‖x - xStar‖ ≤ r := by simpa [C, dist_eq_norm] using hx
    have hu₁_le : ‖u₁‖ ≤ R₁ := by simpa [S₁, dist_eq_norm] using hu₁
    have hxn : ‖x‖ ≤ ‖xStar‖ + r := by
      calc ‖x‖ = ‖xStar + (x - xStar)‖ := by abel_nf
        _ ≤ ‖xStar‖ + ‖x - xStar‖ := norm_add_le _ _
        _ ≤ ‖xStar‖ + r := by linarith
    have hVx : ‖V x‖ ≤ L * (1 + ‖xStar‖ + r) :=
      (hlg.bound x).trans (mul_le_mul_of_nonneg_left (by linarith) hlg.pos.le)
    rw [Metric.mem_closedBall, dist_eq_norm,
      show segHalfStep V gamma x u₁ - xStar = (x - xStar) - gamma • (V x + u₁) by
        simp only [segHalfStep_apply]; abel]
    calc ‖(x - xStar) - gamma • (V x + u₁)‖
        ≤ ‖x - xStar‖ + ‖gamma • (V x + u₁)‖ := norm_sub_le _ _
      _ = ‖x - xStar‖ + gamma * ‖V x + u₁‖ := by rw [norm_smul, Real.norm_of_nonneg hgamma.le]
      _ ≤ r + gamma * (‖V x‖ + ‖u₁‖) := by
          linarith [mul_le_mul_of_nonneg_left (norm_add_le (V x) u₁) hgamma.le]
      _ ≤ r_half := by dsimp [r_half]; nlinarith
  obtain ⟨R₂b, _, q₂b, hq2b, hball_b2⟩ := hball_b C_half Metric.isBounded_closedBall
  let ag : ℝ := alpha * gamma
  have hag : 0 < ag := mul_pos halpha hgamma
  let K₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (ag⁻¹ * (2 * r) + L * (1 + ‖xStar‖ + r_half) + R₂b)
  obtain ⟨c₂, hc₂, hc2_lb⟩ := hlb C_half K₂ Metric.isBounded_closedBall Metric.isBounded_closedBall
  have hvol_pos : 0 < volume C := volume_closedBall_pos xStar hr
  have hvol_lt : volume C < ∞ := volume_closedBall_lt_top xStar r
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_normalized_closedBall xStar hr
  have hC_meas : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have haga : 0 < (|-ag| ^ d)⁻¹ := inv_pos.mpr (pow_pos (abs_pos.mpr (neg_ne_zero.mpr hag.ne')) d)
  let δ : ℝ := m₁ * (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * (volume C).toReal
  have hδ_pos : 0 < δ :=
    mul_pos (mul_pos hm₁_pos (mul_pos (mul_pos hc₂ haga) hq2b))
      (ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne)
  refine ⟨δ, hδ_pos, satisfiesMinorization_iff_indicator_le.mpr
    ⟨hδ_pos, hC_meas, hprob, ?_, ?_, fun x A hA ↦ ?_⟩⟩
  · simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hC_meas, inter_self]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt.ne
  · simp [ν, smul_apply, Measure.restrict_apply hC_meas.compl]
  · by_cases hx : x ∈ C
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
      let B : Set (EuclideanSpace ℝ (Fin d)) := A ∩ C
      have hB_meas : MeasurableSet B := hA.inter hC_meas
      have hinner : ∀ u₁ ∈ S₁,
          ENNReal.ofReal (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * volume B ≤
            νU (segHalfStep V gamma x u₁) {u₂ | segStep V alpha gamma x u₁ u₂ ∈ B} := by
        intro u₁ hu₁
        let xHalf := segHalfStep V gamma x u₁
        have hxHalf : xHalf ∈ C_half := h_half_mem x hx u₁ hu₁
        have haff := affine_sum_noise_minorization
          (hdens := hdens xHalf) (hB := hB_meas) (w₀ := x - ag • V xHalf) (r₀ := -ag)
          (neg_ne_zero.mpr hag.ne') hc₂ (fun z hz ↦ hc2_lb xHalf hxHalf z hz)
          (hball_b2 xHalf hxHalf) (fun u₂b hu₂b u₂a hyB ↦
            preimage_noise_mem_closedBall hlg hag hx hxHalf hyB.2 hu₂b)
        have hset_eq : {u₂ : EuclideanSpace ℝ (Fin d) | (x - ag • V xHalf) + (-ag) • u₂ ∈ B} =
            {u₂ | segStep V alpha gamma x u₁ u₂ ∈ B} := by
          ext u₂; simp only [mem_ofPred_eq, segStep_apply, xHalf, ag, neg_smul, smul_add]; abel_nf
        rwa [← hsum xHalf, hset_eq] at haff
      have hvol_eq : ENNReal.ofReal (volume C).toReal * ν A = volume B := by
        rw [ENNReal.ofReal_toReal hvol_lt.ne]
        simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hA, B]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hvol_pos.ne' hvol_lt.ne, one_mul]
      calc ENNReal.ofReal δ * ν A
          = ENNReal.ofReal m₁ * (ENNReal.ofReal (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * volume B) := by
            rw [show δ = m₁ * (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * (volume C).toReal from rfl,
              ENNReal.ofReal_mul (mul_nonneg hm₁_pos.le (mul_nonneg (mul_nonneg hc₂.le haga.le)
                hq2b.le)),
              ENNReal.ofReal_mul hm₁_pos.le, mul_assoc, mul_assoc, hvol_eq]
        _ ≤ (ENNReal.ofReal (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * volume B) * νU x S₁ := by
            rw [mul_comm]; exact mul_le_mul_right (hS1_mass x hx) _
        _ = ∫⁻ _ in S₁, ENNReal.ofReal (c₂ * (|-ag| ^ d)⁻¹ * q₂b) * volume B ∂(νU x) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ u₁ in S₁,
              νU (segHalfStep V gamma x u₁) {u₂ | segStep V alpha gamma x u₁ u₂ ∈ B} ∂(νU x) := by
            refine lintegral_mono_ae ?_
            rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
            exact Filter.Eventually.of_forall hinner
        _ ≤ ∫⁻ u₁,
              νU (segHalfStep V gamma x u₁) {u₂ | segStep V alpha gamma x u₁ u₂ ∈ B} ∂(νU x) :=
            setLIntegral_le_lintegral _ _
        _ = segKernel V alpha gamma νU x B :=
            (segKernel_apply_set hV alpha gamma νU x hB_meas).symm
        _ ≤ segKernel V alpha gamma νU x A := measure_mono inter_subset_left
    · simp [hx]

/-- Closed-ball minorization for `segKernel` under `IsLipschitzOp V ell`. -/
theorem segKernel_minorization_closedBall
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell alpha gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzOp V ell) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, SatisfiesMinorization (segKernel V alpha gamma νU) C δ ν :=
  segKernel_minorization_closedBall_of_linearGrowth hlip.measurable hlip.hasLinearGrowth
    halpha hgamma hdecomp xStar hr

/-- Exact identification of Lyapunov sublevel sets `{x | lyapunovEnergy xStar x ≤ r₀}` (`1 ≤ r₀`)
with Euclidean closed balls `Metric.closedBall xStar (Real.sqrt (r₀ - 1))`. -/
theorem lyapunovEnergy_sublevel_eq_closedBall (xStar : EuclideanSpace ℝ (Fin d))
    {r₀ : ℝ} (hr₀ : 1 ≤ r₀) :
    {x : EuclideanSpace ℝ (Fin d) | lyapunovEnergy xStar x ≤ r₀} =
      Metric.closedBall xStar (Real.sqrt (r₀ - 1)) := by
  ext x
  simp only [mem_ofPred_eq, lyapunovEnergy_apply, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (x - xStar))]
    exact Real.sqrt_le_sqrt (by linarith)
  · have hsq := pow_le_pow_left₀ (norm_nonneg (x - xStar)) h 2
    rw [Real.sq_sqrt (sub_nonneg.mpr hr₀)] at hsq
    linarith

/-- Sublevel minorization for `sgdaKernel` on `{x | lyapunovEnergy xStar x ≤ r₀}` (`1 < r₀`). -/
theorem sgdaKernel_minorization_sublevel
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 1 < r₀) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := {x | lyapunovEnergy xStar x ≤ r₀}
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, SatisfiesMinorization (sgdaKernel V gamma νU) C δ ν := by
  change ∃ δ > 0, SatisfiesMinorization (sgdaKernel V gamma νU)
    {x | lyapunovEnergy xStar x ≤ r₀} δ _
  rw [lyapunovEnergy_sublevel_eq_closedBall xStar hr₀.le]
  exact sgdaKernel_minorization_closedBall hV hlg hgamma hdecomp xStar
    (Real.sqrt_pos.mpr (sub_pos.mpr hr₀))

/-- Sublevel minorization for `segKernel` on `{x | lyapunovEnergy xStar x ≤ r₀}` (`1 < r₀`). -/
theorem segKernel_minorization_sublevel
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell alpha gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzOp V ell) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 1 < r₀) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := {x | lyapunovEnergy xStar x ≤ r₀}
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, SatisfiesMinorization (segKernel V alpha gamma νU) C δ ν := by
  change ∃ δ > 0, SatisfiesMinorization (segKernel V alpha gamma νU)
    {x | lyapunovEnergy xStar x ≤ r₀} δ _
  rw [lyapunovEnergy_sublevel_eq_closedBall xStar hr₀.le]
  exact segKernel_minorization_closedBall hlip halpha hgamma hdecomp xStar
    (Real.sqrt_pos.mpr (sub_pos.mpr hr₀))

/-- Petite-set corollary of sublevel minorization for `sgdaKernel`. -/
theorem sgdaKernel_sublevel_isPetiteSet
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hlg : HasLinearGrowth V L) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 1 < r₀) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := {x | lyapunovEnergy xStar x ≤ r₀}
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, IsSmallSet (sgdaKernel V gamma νU) C 1 (ENNReal.ofReal δ • ν) ∧
      IsPetiteSet (sgdaKernel V gamma νU) C (Measure.dirac 1) (ENNReal.ofReal δ • ν) := by
  obtain ⟨δ, hδ, hmin⟩ := sgdaKernel_minorization_sublevel hV hlg hgamma hdecomp xStar hr₀
  exact ⟨δ, hδ, hmin.isSmallSet, hmin.isSmallSet.isPetiteSet_dirac.1⟩

/-- Petite-set corollary of sublevel minorization for `segKernel`. -/
theorem segKernel_sublevel_isPetiteSet
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell alpha gamma : ℝ} {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hlip : IsLipschitzOp V ell) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (xStar : EuclideanSpace ℝ (Fin d)) {r₀ : ℝ} (hr₀ : 1 < r₀) :
    let C : Set (EuclideanSpace ℝ (Fin d)) := {x | lyapunovEnergy xStar x ≤ r₀}
    let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
    ∃ δ > 0, IsSmallSet (segKernel V alpha gamma νU) C 1 (ENNReal.ofReal δ • ν) ∧
      IsPetiteSet (segKernel V alpha gamma νU) C (Measure.dirac 1) (ENNReal.ofReal δ • ν) := by
  obtain ⟨δ, hδ, hmin⟩ := segKernel_minorization_sublevel hlip halpha hgamma hdecomp xStar hr₀
  exact ⟨δ, hδ, hmin.isSmallSet, hmin.isSmallSet.isPetiteSet_dirac.1⟩

/-- Paper statement `\label{lem:minor}` for SGDA (`Body/Results.tex:31-37`): under the full
convergence hypotheses and `HasDecomposedUniformBoundedDensity`, `sgdaKernel V gamma νU` satisfies
`SatisfiesMinorization` on a Lyapunov sublevel set compatible with geometric drift. -/
theorem lem_minor_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < mu / L ^ 2) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      SatisfiesMinorization (sgdaKernel V gamma νU) C δ ν := by
  obtain ⟨c₁, _, c₂, _⟩ := sgdaKernel_energy_quasi_descent hV hwqsm hlg hνU hgamma_pos hgamma_lt
  let r₀ : ℝ := max 2 (2 * c₂ / (1 - c₁) + 1)
  have hr₀ : 1 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨δ, _, hmin⟩ := sgdaKernel_minorization_sublevel hV hlg hgamma_pos hdecomp xStar hr₀
  exact ⟨{x | lyapunovEnergy xStar x ≤ r₀}, δ, _, hmin⟩

/-- Paper statement `\label{lem:minor}` for SEG (`Body/Results.tex:31-37`): under the full
convergence hypotheses and `HasDecomposedUniformBoundedDensity`, `segKernel V alpha gamma νU`
satisfies `SatisfiesMinorization` on a Lyapunov sublevel set compatible with geometric drift. -/
theorem lem_minor_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell alpha sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      SatisfiesMinorization (segKernel V alpha gamma νU) C δ ν := by
  obtain ⟨c₁, _, c₂, _⟩ :=
    segKernel_energy_quasi_descent hwqsm hlip hνU halpha0 halpha1 hgamma_pos hgamma_lt
  let r₀ : ℝ := max 2 (2 * c₂ / (1 - c₁) + 1)
  have hr₀ : 1 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨δ, _, hmin⟩ := segKernel_minorization_sublevel hlip halpha0 hgamma_pos hdecomp xStar hr₀
  exact ⟨{x | lyapunovEnergy xStar x ≤ r₀}, δ, _, hmin⟩

/-- Unified minorization lemma `\label{lem:minor}` (`Body/Results.tex:31-37`) covering both
`sgdaKernel` and `segKernel` under the step-size regimes of `\label{thm:convergence}`. -/
theorem lem_minor
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam sigma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ (L gamma : ℝ), Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ (ell alpha gamma : ℝ), IsLipschitzOp V ell ∧
        0 < alpha ∧ alpha < 1 ∧ 0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧
        κ = segKernel V alpha gamma νU)) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      SatisfiesMinorization κ C δ ν := by
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, rfl⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, rfl⟩
  · exact lem_minor_sgda hV hwqsm hlg hνU hdecomp hgp hgl
  · exact lem_minor_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl

end MinorizationTheorems

/-! ### 3. Dependent-Noise Erratum Witness for `LiteralWeakUniformBound` -/

section DependentNoiseErratum

private def euclidFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 fun _ ↦ r
  invFun x := x 0
  map_add' r s := by ext i; fin_cases i; simp
  map_smul' c r := by ext i; fin_cases i; simp
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' r := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma euclidFinOne_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma euclidFinOne_map_withDensity :
    (gaussianReal 0 1).map euclidFinOneEquiv =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (z 0))) := by
  ext s hs
  have hmp : MeasurePreserving (euclidFinOneEquiv : ℝ → EuclideanSpace ℝ (Fin 1))
      volume volume := euclidFinOneEquiv.measurePreserving
  rw [Measure.map_apply euclidFinOneEquiv.continuous.measurable hs,
    gaussianReal_apply 0 one_ne_zero _, withDensity_apply _ hs,
    ← hmp.setLIntegral_comp_preimage_emb
      euclidFinOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (z 0))) s]
  refine setLIntegral_congr_fun (hs.preimage euclidFinOneEquiv.continuous.measurable)
    fun r _ ↦ ?_
  simp [euclidFinOneEquiv, gaussianPDF_def]

/-- Counterexample witnessing that `\label{asm:uniformbound}` (`Body/Results.tex:25`) without
independence of `(U^a(x), U^b(x))` and tightness of `U^b(x)` (`LiteralWeakUniformBound`) does not
imply minorization or `volume`-irreducibility: taking `U^a(x) ~ N(0, 1)` and `U^b(x) = -U^a(x)`
produces `U(x) = 0` (`νU = Kernel.const _ (Measure.dirac 0)`), so `sgdaKernel id (1/2) νU` maps
`x ↦ (1/2) • x` deterministically, failing `IsPhiIrreducible ... volume` and failing
`SatisfiesMinorization` on `Metric.closedBall 0 1`. -/
theorem erratum_literalWeakUniformBound_not_minorized :
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ (Measure.dirac 0)
    IsWQSM V 0 1 0 ∧ HasLinearGrowth V 1 ∧ IsLipschitzOp V 1 ∧
      IsZeroMeanBoundedVarNoise νU 1 ∧ LiteralWeakUniformBound νU ∧
      ¬ IsPhiIrreducible (sgdaKernel V (1 / 2) νU) volume ∧
      ∀ (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 1))),
        ¬ SatisfiesMinorization (sgdaKernel V (1 / 2) νU) (Metric.closedBall 0 1) δ ν := by
  intro V νU
  have hwqsm : IsWQSM V 0 1 0 :=
    isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr rfl, one_pos, le_rfl, fun x ↦ by simp [V]⟩
  have hlg : HasLinearGrowth V 1 :=
    hasLinearGrowth_iff.mpr ⟨one_pos, fun x ↦ by simp [V]⟩
  have hlip : IsLipschitzOp V 1 :=
    isLipschitzOp_iff.mpr ⟨one_pos, fun x y ↦ by simp [V]⟩
  have hnoise : IsZeroMeanBoundedVarNoise νU 1 := isZeroMeanBoundedVarNoise_iff.mpr
    ⟨inferInstance, one_pos, fun x ↦ ⟨integrable_dirac (by simp), by simp [νU]⟩,
      fun x ↦ ⟨integrable_dirac (by simp), by simp [νU]⟩⟩
  have hlit : LiteralWeakUniformBound νU := by
    rw [literalWeakUniformBound_iff]
    let μa : Measure (EuclideanSpace ℝ (Fin 1)) := (gaussianReal 0 1).map euclidFinOneEquiv
    have hm_pair : Measurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z, -z)) :=
      measurable_id.prodMk measurable_neg
    let μJoint : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      μa.map (fun z ↦ (z, -z))
    have hμa_prob : IsProbabilityMeasure μa :=
      (Measure.isProbabilityMeasure_map_iff
        euclidFinOneEquiv.continuous.measurable.aemeasurable).mpr inferInstance
    have hμJ_prob : IsProbabilityMeasure μJoint :=
      (Measure.isProbabilityMeasure_map_iff hm_pair.aemeasurable).mpr inferInstance
    let p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ z ↦ gaussianPDFReal 0 1 (z 0)
    refine ⟨Kernel.const _ μJoint, p, ?_, fun _ z ↦ gaussianPDFReal_nonneg 0 1 (z 0),
      inferInstance, fun x ↦ ?_, fun x ↦ ?_, fun C _ z ↦ ?_⟩
    · have hm0 : Measurable (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          q.2 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp measurable_snd
      exact (measurable_gaussianPDFReal 0 1).comp hm0
    · rw [Kernel.const_apply]
      change νU x = (μa.map (fun z ↦ (z, -z))).map (fun q ↦ q.1 + q.2)
      have hm_add : Measurable (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          q.1 + q.2) := measurable_fst.add measurable_snd
      rw [Measure.map_map hm_add hm_pair,
        show (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 + q.2) ∘
          (fun z ↦ (z, -z)) = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) from
          funext add_neg_cancel,
        Measure.map_const, measure_univ, one_smul]
      rfl
    · rw [Kernel.const_apply]
      change (μa.map (fun z ↦ (z, -z))).map Prod.fst = _
      rw [Measure.map_map measurable_fst hm_pair,
        show Prod.fst ∘ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z, -z)) = id from rfl,
        Measure.map_id]
      exact euclidFinOne_map_withDensity
    · exact ⟨gaussianPDFReal 0 1 (z 0), gaussianPDFReal_pos 0 1 (z 0) one_ne_zero,
        fun _ _ ↦ le_rfl⟩
  let κ := sgdaKernel V (1 / 2) νU
  have hκ_apply : ∀ x : EuclideanSpace ℝ (Fin 1), κ x = Measure.dirac ((1 / 2 : ℝ) • x) := by
    intro x
    rw [sgdaKernel_apply measurable_id (1 / 2) νU x]
    change (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).map (sgdaStep id (1 / 2) x) = _
    have hm_step : Measurable (sgdaStep id (1 / 2) x) :=
      (measurable_uncurry_sgdaStep measurable_id (1 / 2)).comp
        (measurable_const.prodMk measurable_id)
    rw [Measure.map_dirac' hm_step 0]
    congr 1; simp only [sgdaStep_apply, id_eq, add_zero]; module
  have hκ_pow_zero : ∀ n : ℕ, (κ ^ n) 0 = Measure.dirac 0 := by
    intro n
    induction n with
    | zero => simp [Kernel.one_def, Kernel.id_apply]
    | succ n ih =>
      rw [pow_succ']
      change (κ ∘ₖ (κ ^ n)) 0 = _
      rw [Kernel.comp_apply, ih, Measure.dirac_bind κ.measurable, hκ_apply, smul_zero]
  have hnot_irr : ¬ IsPhiIrreducible κ volume := by
    intro hirr
    rw [isPhiIrreducible_iff] at hirr
    let e₁ : EuclideanSpace ℝ (Fin 1) := euclidFinOneEquiv 2
    let A : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball e₁ (1 / 2)
    have hA_meas : MeasurableSet A := Metric.isOpen_ball.measurableSet
    obtain ⟨n, _, hpos⟩ := hirr 0 hA_meas (Metric.measure_ball_pos volume e₁ (by norm_num))
    have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∉ A := by
      rw [Metric.mem_ball, dist_zero_left, euclidFinOne_norm]
      change ¬ |(2 : ℝ)| < 1 / 2; norm_num
    rw [hκ_pow_zero n, Measure.dirac_apply' 0 hA_meas, indicator_of_notMem h0_not_mem] at hpos
    exact lt_irrefl 0 hpos
  have hnot_min : ∀ (δ : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 1))),
      ¬ SatisfiesMinorization κ (Metric.closedBall 0 1) δ ν := by
    intro δ ν hmin
    obtain ⟨hδ, -, hprob, -, -, hsm⟩ := satisfiesMinorization_iff.mp hmin
    let x₁ : EuclideanSpace ℝ (Fin 1) := euclidFinOneEquiv 1
    have hx1 : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, euclidFinOne_norm]
      change |(1 : ℝ)| ≤ 1; norm_num
    have hne : (1 / 2 : ℝ) • x₁ ≠ 0 := by
      intro h0
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h0
      simp [x₁, euclidFinOneEquiv] at this
    have h1 := hsm.le_apply hx1 (measurableSet_singleton 0)
    rw [hκ_apply x₁, Measure.dirac_apply' _ (measurableSet_singleton 0),
      indicator_of_notMem (mem_singleton_iff.not.mpr hne)] at h1
    have h2 := hsm.le_apply (Metric.mem_closedBall_self zero_le_one)
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 1))).compl
    rw [hκ_apply 0, smul_zero, Measure.dirac_apply' _ (measurableSet_singleton 0).compl,
      indicator_of_notMem (by simp)] at h2
    have hsum : ENNReal.ofReal δ ≤ 0 := by
      calc ENNReal.ofReal δ
          = ENNReal.ofReal δ * (ν {0} + ν {0}ᶜ) := by
            rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ, mul_one]
        _ = ENNReal.ofReal δ * ν {0} + ENNReal.ofReal δ * ν {0}ᶜ := mul_add _ _ _
        _ ≤ 0 + 0 := add_le_add h1 h2
        _ = 0 := add_zero 0
    exact (ENNReal.ofReal_pos.mpr hδ).not_ge hsum
  exact ⟨hwqsm, hlg, hlip, hnoise, hlit, hnot_irr, hnot_min⟩

end DependentNoiseErratum

end Papers.arxiv_2306_16502
