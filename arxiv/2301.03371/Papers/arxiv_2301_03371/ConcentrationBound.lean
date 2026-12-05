module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debamita Ghosh, Manjesh K. Hanawal, Nikola
   Zlatanov, "Learning Optimal Phase-Shifts of Holographic Metasurface Transceivers",
   arXiv:2301.03371 (v1), https://arxiv.org/abs/2301.03371. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03371.ExactRecovery
public import Papers.arxiv_2301_03371.SubExponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Concentration Bound for the Two-Stage Phase-Shift Estimation Algorithm

This module constructs the canonical product probability space of circularly symmetric complex
additive white Gaussian noise (AWGN) across the five exploration points and `n` pilot slots,
proves the repaired exponential error-probability upper bound for the Two-Stage Phase-Shifts
Estimation Algorithm, establishes asymptotic convergence of the estimation error probability to
zero as `n → ∞`, and instantiates all hypotheses on the physical millimeter-wave HMT system
parameters of Table 1.

## Main declarations

* `Papers.arxiv_2301_03371.PilotNoiseIdx`, `Papers.arxiv_2301_03371.PilotSampleSpace`,
  `Papers.arxiv_2301_03371.pilotNoiseMeasure`: canonical Gaussian product probability space for
  the `5 × n` complex AWGN pilot observations.
* `Papers.arxiv_2301_03371.pilotNoiseRe`, `Papers.arxiv_2301_03371.pilotNoiseIm`,
  `Papers.arxiv_2301_03371.pilotAWGN`, `Papers.arxiv_2301_03371.pilotRSS`,
  `Papers.arxiv_2301_03371.pilotTwoStageEstimate`: received pilot signals, RSS samples, and
  Two-Stage Algorithm output `(β̂₁*, β̂₂*)` on `PilotSampleSpace n`.
* `Papers.arxiv_2301_03371.thm_upperboundErrProb_general`,
  `Papers.arxiv_2301_03371.thm_upperboundErrProb_repaired`,
  `Papers.arxiv_2301_03371.tendsto_pilot_errorProb_zero`,
  `Papers.arxiv_2301_03371.tendsto_pilot_errorProb_totalPilots_zero`: repaired exponential tail
  bound and convergence to zero for `ℙ((β̂₁* - α₁)² + (β̂₂* - α₂)² ≥ ε)`.
* `Papers.arxiv_2301_03371.table1_intended_domain_witness`: non-vacuity instantiation of all
  non-degeneracy and concentration hypotheses on the physical 30 GHz HMT benchmark parameters.

## Source correspondence

* `Analysis.tex`: Section IV, Eq., Theorem 2, and Eqs.–.
* `Numericals.tex`: Section V, Table 1 and Section V.B (convergence of the
  error probability as the number of pilot samples increases).

## Formalization Notes

* In `Analysis.tex` (lines 29–43, Eq. (27) of Theorem 2), the stated upper bound
  `4 ∑_{i=2}^5 exp(-(n/32)(ε λ_i / (1 + λ_i))²)` omits dependence on `λ₁`, the step sizes
  `(v, w)`, and the initial offsets `|α_i - β_i⁰|`; its proof (lines 140, 156–157, 279–284)
  assumes `a > 0`, `1 - 1/a ≥ 0`, and `(γ₁ |u - 2n| - n λ₂)² ≥ (n λ₂)²` for all `u ≥ 0`.
  `thm_upperboundErrProb_repaired` proves the valid five-term exponential bound
  `∑_{k=1}^5 2 exp(-(n/8) min(δ² / (2 + 2 λ_k)², δ))` with `δ > 0` determined by local
  continuity at the true expected RSS vector.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2301_03371

/-! ### 1. Canonical physical AWGN pilot probability space -/

/-- Index type `(k, i, b)` for the real (`false`) and imaginary (`true`) Gaussian noise
components across the `5` exploration points and `n` pilot slots. -/
abbrev PilotNoiseIdx (n : ℕ) : Type :=
  Fin 5 × Fin n × Bool

/-- Sample space of `5 × n` complex AWGN pilot realizations. -/
abbrev PilotSampleSpace (n : ℕ) : Type :=
  PilotNoiseIdx n → ℝ

/-- Product Gaussian probability measure on `PilotSampleSpace n` with i.i.d. `N(0, σ² / 2)`
real and imaginary noise components. -/
def pilotNoiseMeasure (n : ℕ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) : Measure (PilotSampleSpace n) :=
  Measure.pi fun _ : PilotNoiseIdx n ↦ gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩

/-- Definitional unfolding of `pilotNoiseMeasure`. -/
lemma pilotNoiseMeasure_def (n : ℕ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    pilotNoiseMeasure n hσ =
      Measure.pi fun _ : PilotNoiseIdx n ↦
        gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩ := rfl

instance instIsProbabilityMeasure_pilotNoiseMeasure (n : ℕ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    IsProbabilityMeasure (pilotNoiseMeasure n hσ) := by
  rw [pilotNoiseMeasure_def]
  have hprob : ∀ _ : PilotNoiseIdx n,
      IsProbabilityMeasure (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ zero_le_two⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  exact @Measure.pi.instIsProbabilityMeasure (PilotNoiseIdx n) (fun _ ↦ ℝ)
    inferInstance (fun _ ↦ inferInstance) _ hprob

/-- Real part `n_{1, k, i}` of the AWGN at exploration point `k` and pilot slot `i`. -/
def pilotNoiseRe {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) : ℝ :=
  ω (k, i, false)

/-- Definitional unfolding of `pilotNoiseRe`. -/
lemma pilotNoiseRe_def {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) :
    pilotNoiseRe k i ω = ω (k, i, false) := rfl

/-- Imaginary part `n_{2, k, i}` of the AWGN at exploration point `k` and pilot slot `i`. -/
def pilotNoiseIm {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) : ℝ :=
  ω (k, i, true)

/-- Definitional unfolding of `pilotNoiseIm`. -/
lemma pilotNoiseIm_def {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) :
    pilotNoiseIm k i ω = ω (k, i, true) := rfl

/-- Complex circularly symmetric AWGN `ζ_{k, i} = n_{1, k, i} + j n_{2, k, i}`. -/
def pilotAWGN {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) : ℂ :=
  (pilotNoiseRe k i ω : ℂ) + (pilotNoiseIm k i ω : ℂ) * Complex.I

/-- Definitional unfolding of `pilotAWGN`. -/
lemma pilotAWGN_def {n : ℕ} (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) :
    pilotAWGN k i ω = (pilotNoiseRe k i ω : ℂ) + (pilotNoiseIm k i ω : ℂ) * Complex.I := rfl

/-- Received pilot signal squared `r_i(β₁^{(k)}, β₂^{(k)})` at exploration point `k` and slot
`i`. -/
def pilotRSS (F Lx Ly lam d₀ α₁ α₂ P β₁₀ β₂₀ v w : ℝ) {n : ℕ}
    (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) : ℝ :=
  let pair := explorationSet β₁₀ β₂₀ v w k
  receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P pair.1 pair.2 (pilotAWGN k i ω)

/-- Definitional unfolding of `pilotRSS`. -/
lemma pilotRSS_def (F Lx Ly lam d₀ α₁ α₂ P β₁₀ β₂₀ v w : ℝ) {n : ℕ}
    (k : Fin 5) (i : Fin n) (ω : PilotSampleSpace n) :
    pilotRSS F Lx Ly lam d₀ α₁ α₂ P β₁₀ β₂₀ v w k i ω =
      let pair := explorationSet β₁₀ β₂₀ v w k
      receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P pair.1 pair.2 (pilotAWGN k i ω) := rfl

/-- Two-Stage Algorithm output `(β̂₁*, β̂₂*)` evaluated on `PilotSampleSpace n`. -/
def pilotTwoStageEstimate (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w : ℝ) (n : ℕ)
    (ω : PilotSampleSpace n) : ℝ × ℝ :=
  twoStagePhaseShiftEstimate β₁₀ β₂₀ v w σ_sq
    (fun k i ↦ pilotRSS F Lx Ly lam d₀ α₁ α₂ P β₁₀ β₂₀ v w k i ω)

/-- Definitional unfolding of `pilotTwoStageEstimate`. -/
lemma pilotTwoStageEstimate_def (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w : ℝ) (n : ℕ)
    (ω : PilotSampleSpace n) :
    pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω =
      twoStagePhaseShiftEstimate β₁₀ β₂₀ v w σ_sq
        (fun k i ↦ pilotRSS F Lx Ly lam d₀ α₁ α₂ P β₁₀ β₂₀ v w k i ω) := rfl

/-! ### 2. Independence of paired noise coordinates and scaled RSS samples -/

private lemma iIndepFun_pair_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Fin n × Bool → Ω → ℝ}
    (hZ : iIndepFun Z μ) (hZ_meas : ∀ p : Fin n × Bool, AEMeasurable (Z p) μ)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    iIndepFun (fun i : Fin n ↦ fun ω ↦ g (Z (i, false) ω) (Z (i, true) ω)) μ := by
  classical
  set Y : Fin n → Ω → ℝ := fun i ω ↦ g (Z (i, false) ω) (Z (i, true) ω)
  have hY_meas : ∀ i : Fin n, AEMeasurable (Y i) μ := fun i ↦
    hg.comp_aemeasurable ((hZ_meas (i, false)).prodMk (hZ_meas (i, true)))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert i S hi ih =>
    let A : Finset (Fin n × Bool) := {(i, false), (i, true)}
    let B : Finset (Fin n × Bool) := S.biUnion (fun j ↦ {(j, false), (j, true)})
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hpA hpB
      obtain ⟨j, hjS, hpj⟩ := hpB
      rcases hpA with rfl | rfl <;> rcases hpj with h | h <;>
        cases h <;> exact hi hjS
    have hind_fin := hZ.indepFun_finset₀ A B hAB hZ_meas
    have hmem_if : (i, false) ∈ A := by simp [A]
    have hmem_it : (i, true) ∈ A := by simp [A]
    have hmem_jf : ∀ j : S, (j.1, false) ∈ B := by
      intro j; simp only [B, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨j.1, j.2, Or.inl rfl⟩
    have hmem_jt : ∀ j : S, (j.1, true) ∈ B := by
      intro j; simp only [B, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨j.1, j.2, Or.inr rfl⟩
    let φ : (A → ℝ) → ℝ := fun u ↦ g (u ⟨(i, false), hmem_if⟩) (u ⟨(i, true), hmem_it⟩)
    let ψ : (B → ℝ) → (S → ℝ) :=
      fun u j ↦ g (u ⟨(j.1, false), hmem_jf j⟩) (u ⟨(j.1, true), hmem_jt j⟩)
    have hφ : Measurable φ :=
      hg.comp
        (f := fun u : A → ℝ ↦ (u ⟨(i, false), hmem_if⟩, u ⟨(i, true), hmem_it⟩))
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hψ : Measurable ψ :=
      Measurable.of_eval fun j ↦
        hg.comp
          (f := fun u : B → ℝ ↦ (u ⟨(j.1, false), hmem_jf j⟩, u ⟨(j.1, true), hmem_jt j⟩))
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hind_Y : IndepFun (Y i) (fun ω (j : S) ↦ Y j.1 ω) μ := hind_fin.comp hφ hψ
    let T : Set (S → ℝ) := Set.univ.pi (fun j : S ↦ sets j.1)
    have hT_meas : MeasurableSet T :=
      MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
    have hSi_meas : MeasurableSet (sets i) := hsets i (Finset.mem_insert_self i S)
    have hpre_T : (fun ω (j : S) ↦ Y j.1 ω) ⁻¹' T = ⋂ j ∈ S, Y j ⁻¹' sets j := by
      ext ω
      simp only [T, mem_preimage, mem_univ_pi, mem_iInter, Subtype.forall]
    have hpre_inter :
        (Y i ⁻¹' sets i) ∩ ((fun ω (j : S) ↦ Y j.1 ω) ⁻¹' T) =
          ⋂ j ∈ insert i S, Y j ⁻¹' sets j := by
      rw [hpre_T]
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_insert, forall_eq_or_imp]
    rw [← hpre_inter, hind_Y.measure_inter_preimage_eq_mul (sets i) T hSi_meas hT_meas, hpre_T,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]

/-! ### 3. Repaired error-probability upper bound (Theorem 2) -/

private lemma scaled_expectedRSS_eq {F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) :
    (2 / σ_sq) * expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      2 + noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ := by
  rw [expectedRSS_def, noncentralityParam_eq_mul_norm_sq hP]
  field_simp
  ring

/-- **Repaired Theorem 2 (`thm:upperboundErrProb`, general probability space)**: Under Theorem 1's
non-degeneracy conditions and any target accuracy `ε > 0`, there exists `δ > 0` (independent of
the sample count `n`) such that for every `n ≥ 1` and independent `N(0, σ² / 2)` pilot noises,
the squared phase-shift estimation error exceeds `ε` with probability at most
`∑_{k=1}^5 2 exp(-(n / 8) min(δ² / (2 + 2 λ_k)², δ))`. -/
theorem thm_upperboundErrProb_general
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w ε : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (n : ℕ) (_hn : 1 ≤ n) (n₁ n₂ : Fin 5 → Fin n → Ω → ℝ),
        (∀ k i, HasLaw (n₁ k i) (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩) μ) →
        (∀ k i, HasLaw (n₂ k i) (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩) μ) →
        (∀ k : Fin 5,
          iIndepFun (fun p : Fin n × Bool ↦
            if p.2 then n₂ k p.1 else n₁ k p.1) μ) →
        let r : Fin 5 → Fin n → Ω → ℝ := fun k i ω ↦
          let pair := explorationSet β₁₀ β₂₀ v w k
          receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P pair.1 pair.2
            ((n₁ k i ω : ℂ) + (n₂ k i ω : ℂ) * Complex.I)
        let est : Ω → ℝ × ℝ := fun ω ↦
          twoStagePhaseShiftEstimate β₁₀ β₂₀ v w σ_sq (fun k i ↦ r k i ω)
        μ.real {ω | ε ≤ ((est ω).1 - α₁) ^ 2 + ((est ω).2 - α₂) ^ 2} ≤
          ∑ k : Fin 5,
            let pair := explorationSet β₁₀ β₂₀ v w k
            let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
            2 * Real.exp (-((n : ℝ) / 8) * min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ) := by
  let μ_vec : Fin 5 → ℝ := fun k ↦
    let pair := explorationSet β₁₀ β₂₀ v w k
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
  have hexact : estimatePhaseShifts β₁₀ β₂₀ v w σ_sq μ_vec = (α₁, α₂) :=
    thm_actualmeansestimate hF hLx hLy hlam hd₀ hP hv hw hv_lo hv_hi hw_lo hw_hi
      hkx hky hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  have hcont : ContinuousAt (estimatePhaseShifts β₁₀ β₂₀ v w σ_sq) μ_vec :=
    continuousAt_estimatePhaseShifts hF hLx hLy hlam hd₀ hP hv hw hv_lo hv_hi hw_lo hw_hi
      hkx hky hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  have hrad_pos : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousAt_iff.mp hcont (Real.sqrt (ε / 2)) hrad_pos
  refine ⟨(2 / σ_sq) * η, by positivity, ?_⟩
  intro Ω _ μ _ n hn n₁ n₂ hn₁ hn₂ hindep_noise
  dsimp only
  set r : Fin 5 → Fin n → Ω → ℝ := fun k i ω ↦
    let pair := explorationSet β₁₀ β₂₀ v w k
    receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P pair.1 pair.2
      ((n₁ k i ω : ℂ) + (n₂ k i ω : ℂ) * Complex.I)
  set est : Ω → ℝ × ℝ := fun ω ↦
    twoStagePhaseShiftEstimate β₁₀ β₂₀ v w σ_sq (fun k i ↦ r k i ω)
  have hsub :
      {ω | ε ≤ ((est ω).1 - α₁) ^ 2 + ((est ω).2 - α₂) ^ 2} ⊆
        ⋃ k : Fin 5, {ω | η ≤ |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
    by_contra hall
    push Not at hall
    have hdist_lt : dist (empiricalMeanRSS (fun k i ↦ r k i ω)) μ_vec < η := by
      rw [dist_pi_lt_iff hη_pos]
      intro k
      rw [Real.dist_eq]
      exact hall k
    have hest_dist := hη_cont hdist_lt
    rw [hexact, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hest_dist
    let m_hat := empiricalMeanRSS (fun k i ↦ r k i ω)
    have hest_eq : est ω = estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m_hat :=
      twoStagePhaseShiftEstimate_def β₁₀ β₂₀ v w σ_sq (fun k i ↦ r k i ω)
    rw [hest_eq] at hω
    have hsq1 : ((estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m_hat).1 - α₁) ^ 2 < ε / 2 := by
      have h1 :
          |(estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m_hat).1 - α₁| ^ 2 <
            (Real.sqrt (ε / 2)) ^ 2 :=
        pow_lt_pow_left₀ hest_dist.1 (abs_nonneg _) (by norm_num)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h1
    have hsq2 : ((estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m_hat).2 - α₂) ^ 2 < ε / 2 := by
      have h2 :
          |(estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m_hat).2 - α₂| ^ 2 <
            (Real.sqrt (ε / 2)) ^ 2 :=
        pow_lt_pow_left₀ hest_dist.2 (abs_nonneg _) (by norm_num)
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h2
    linarith
  calc
    μ.real {ω | ε ≤ ((est ω).1 - α₁) ^ 2 + ((est ω).2 - α₂) ^ 2}
        ≤ μ.real (⋃ k : Fin 5, {ω | η ≤ |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k|}) :=
          measureReal_mono hsub
    _ ≤ ∑ k : Fin 5, μ.real {ω | η ≤ |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k|} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ k : Fin 5,
          let pair := explorationSet β₁₀ β₂₀ v w k
          let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
          2 * Real.exp (-((n : ℝ) / 8) *
            min (((2 / σ_sq) * η) ^ 2 / (2 + 2 * lam_k) ^ 2) ((2 / σ_sq) * η)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only
      set pair := explorationSet β₁₀ β₂₀ v w k
      set lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
      set lam_nn := noncentralityParamNN F Lx Ly lam d₀ α₁ α₂ P hσ.le pair.1 pair.2
      set X : Fin n → Ω → ℝ := fun i ω ↦ (2 / σ_sq) * r k i ω
      have hX_law : ∀ i : Fin n,
          HasLaw (X i) (TauCeti.Probability.noncentralChiSquaredMeasure 2 lam_nn) μ := by
        intro i
        have hind_pair : IndepFun (n₁ k i) (n₂ k i) μ := by
          have h := (hindep_noise k).indepFun (i := (i, false)) (j := (i, true)) (by simp)
          simpa using h
        exact lem_chi_dist_single hP.le hσ (hn₁ k i) (hn₂ k i) hind_pair
      have hX_indep : iIndepFun X μ := by
        let g : ℝ → ℝ → ℝ := fun x y ↦
          (2 / σ_sq) * receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P pair.1 pair.2
            ((x : ℂ) + (y : ℂ) * Complex.I)
        have hg : Measurable (Function.uncurry g) := by
          unfold Function.uncurry g
          simp only [receivedSignalSq_def, receivedSignal_def]
          fun_prop
        have hZ_meas : ∀ p : Fin n × Bool,
            AEMeasurable ((fun q : Fin n × Bool ↦ if q.2 then n₂ k q.1 else n₁ k q.1) p) μ := by
          intro p
          rcases p with ⟨i, b⟩
          cases b
          · simpa using (hn₁ k i).aemeasurable
          · simpa using (hn₂ k i).aemeasurable
        have hind := iIndepFun_pair_of_iIndepFun (hindep_noise k) hZ_meas hg
        simpa [X, g, r, pair] using hind
      have hevent :
          {ω | η ≤ |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k|} =
            {ω | (2 / σ_sq) * η ≤ |(1 / (n : ℝ)) * ∑ i : Fin n, X i ω - (2 + lam_k)|} := by
        ext ω
        simp only [mem_ofPred_eq]
        have hscale :
            (2 / σ_sq) * (empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k) =
              (1 / (n : ℝ)) * ∑ i : Fin n, X i ω - (2 + lam_k) := by
          rw [empiricalMeanRSS_def, mul_sub, scaled_expectedRSS_eq hP.le hσ]
          dsimp [X, lam_k]
          rw [← Finset.mul_sum]
          ring
        have habs_scale :
            |(1 / (n : ℝ)) * ∑ i : Fin n, X i ω - (2 + lam_k)| =
              (2 / σ_sq) * |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k| := by
          rw [← hscale, abs_mul, abs_of_pos (by positivity)]
        rw [habs_scale]
        constructor
        · intro h; exact mul_le_mul_of_nonneg_left h (by positivity)
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ σ_sq / 2)
          have hcancel : (σ_sq / 2) * ((2 / σ_sq) * η) = η := by field_simp
          have hcancel2 :
              (σ_sq / 2) * ((2 / σ_sq) * |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k|) =
                |empiricalMeanRSS (fun k i ↦ r k i ω) k - μ_vec k| := by field_simp
          linarith
      rw [hevent]
      exact cor_chiSq_two_sample_mean_tail hn (noncentralityParam_nonneg hσ.le) hX_indep hX_law
        (by positivity)

/-- **Repaired Theorem 2 (`thm:upperboundErrProb`, canonical AWGN pilot space)**: Under the
product Gaussian pilot law `pilotNoiseMeasure n hσ` and Theorem 1's non-degeneracy hypotheses,
the error probability of `pilotTwoStageEstimate` decays exponentially in the per-epoch pilot
count `n` (`n ≥ 1`), with a positive deviation margin `δ > 0` independent of `n`. -/
theorem thm_upperboundErrProb_repaired
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w ε : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n),
        (pilotNoiseMeasure n hσ.le).real
          {ω | ε ≤
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).1 - α₁) ^ 2 +
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).2 - α₂) ^ 2} ≤
          ∑ k : Fin 5,
            let pair := explorationSet β₁₀ β₂₀ v w k
            let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
            2 * Real.exp (-((n : ℝ) / 8) * min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ) := by
  obtain ⟨δ, hδ, hgen⟩ := thm_upperboundErrProb_general
    hF hLx hLy hlam hd₀ hP hσ hε hv hw hv_lo hv_hi hw_lo hw_hi hkx hky
    hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  refine ⟨δ, hδ, fun n hn ↦ ?_⟩
  set ν_var : ℝ≥0 := ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩
  have hn₁ : ∀ k i, HasLaw (pilotNoiseRe (n := n) k i) (gaussianReal 0 ν_var)
      (pilotNoiseMeasure n hσ.le) := by
    intro k i
    have hmp := measurePreserving_eval
      (fun _ : PilotNoiseIdx n ↦ gaussianReal 0 ν_var) (k, i, false)
    exact ⟨(measurable_pi_apply _).aemeasurable, hmp.map_eq⟩
  have hn₂ : ∀ k i, HasLaw (pilotNoiseIm (n := n) k i) (gaussianReal 0 ν_var)
      (pilotNoiseMeasure n hσ.le) := by
    intro k i
    have hmp := measurePreserving_eval
      (fun _ : PilotNoiseIdx n ↦ gaussianReal 0 ν_var) (k, i, true)
    exact ⟨(measurable_pi_apply _).aemeasurable, hmp.map_eq⟩
  have hprob : ∀ _ : PilotNoiseIdx n, IsProbabilityMeasure (gaussianReal 0 ν_var) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ν_var
  have hindep_all : iIndepFun (fun idx : PilotNoiseIdx n ↦ fun ω : PilotSampleSpace n ↦ ω idx)
      (pilotNoiseMeasure n hσ.le) :=
    @iIndepFun_pi (PilotNoiseIdx n) inferInstance (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      _ hprob (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hindep_k : ∀ k : Fin 5,
      iIndepFun (fun p : Fin n × Bool ↦
        if p.2 then pilotNoiseIm (n := n) k p.1 else pilotNoiseRe (n := n) k p.1)
        (pilotNoiseMeasure n hσ.le) := by
    intro k
    have hinj : Function.Injective (fun p : Fin n × Bool ↦ (k, p.1, p.2)) := by
      intro p q h
      cases p; cases q; cases h; rfl
    have hpre := hindep_all.precomp hinj
    convert hpre using 1
    funext p ω
    cases p.2 <;> rfl
  have hinst := hgen (μ := pilotNoiseMeasure n hσ.le) n hn
    (pilotNoiseRe (n := n)) (pilotNoiseIm (n := n)) hn₁ hn₂ hindep_k
  simpa only [pilotTwoStageEstimate_def, pilotRSS_def, pilotAWGN_def] using hinst

/-- **Asymptotic Error Convergence (Section V.B)**: As the per-epoch pilot sample count `n → ∞`,
the estimation error probability `ℙ((β̂₁* - α₁)² + (β̂₂* - α₂)² ≥ ε)` converges to `0` for any
target accuracy `ε > 0`. -/
theorem tendsto_pilot_errorProb_zero
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w ε : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    Tendsto (fun n : ℕ ↦
      (pilotNoiseMeasure n hσ.le).real
        {ω | ε ≤
          ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).1 - α₁) ^ 2 +
          ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).2 - α₂) ^ 2})
      atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hbound⟩ := thm_upperboundErrProb_repaired
    hF hLx hLy hlam hd₀ hP hσ hε hv hw hv_lo hv_hi hw_lo hw_hi hkx hky
    hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  have hterm : ∀ k : Fin 5,
      Tendsto (fun n : ℕ ↦
        let pair := explorationSet β₁₀ β₂₀ v w k
        let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
        2 * Real.exp (-((n : ℝ) / 8) * min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ))
        atTop (𝓝 0) := by
    intro k
    dsimp only
    set pair := explorationSet β₁₀ β₂₀ v w k
    set lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
    have hlam_nn : 0 ≤ lam_k := noncentralityParam_nonneg hσ.le
    set rate : ℝ := min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ / 8
    have hrate_pos : 0 < rate := by
      dsimp [rate]
      positivity
    have hneg_tend : Tendsto (fun n : ℕ ↦ (-rate) * (n : ℝ)) atTop atBot :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hrate_pos)
    have hexp_tend : Tendsto (fun n : ℕ ↦ 2 * Real.exp ((-rate) * (n : ℝ))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg_tend).const_mul 2
    refine hexp_tend.congr fun n ↦ ?_
    congr 2
    dsimp [rate]
    ring
  have hlim_sum :
      Tendsto (fun n : ℕ ↦
        ∑ k : Fin 5,
          let pair := explorationSet β₁₀ β₂₀ v w k
          let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
          2 * Real.exp (-((n : ℝ) / 8) * min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ))
        atTop (𝓝 0) := by
    simp_rw [Fin.sum_univ_five]
    have hzero : (0 : ℝ) = (((0 + 0) + 0) + 0) + 0 := by ring
    rw [hzero]
    exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_sum
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

/-- **Asymptotic Error Convergence in Total Pilot Count (`N → ∞`)**: When `N` total pilot
symbols are split into five uniform-exploration epochs of `⌊N / 5⌋ = N / 5` slots each, the
estimation error probability converges to `0` as `N → ∞`. -/
theorem tendsto_pilot_errorProb_totalPilots_zero
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w ε : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀)
    (hP : 0 < P) (hσ : 0 < σ_sq) (hε : 0 < ε)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    Tendsto (fun N : ℕ ↦
      (pilotNoiseMeasure (N / 5) hσ.le).real
        {ω | ε ≤
          ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w (N / 5) ω).1 - α₁) ^ 2 +
          ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w (N / 5) ω).2 - α₂) ^ 2})
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun N : ℕ ↦ N / 5) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨5 * b, fun N hN ↦ (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)⟩
  exact (tendsto_pilot_errorProb_zero hF hLx hLy hlam hd₀ hP hσ hε hv hw
    hv_lo hv_hi hw_lo hw_hi hkx hky hx_nonint hy_nonint
    hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg).comp hdiv

/-! ### 4. Physical millimeter-wave HMT intended-domain non-vacuity witness (Table 1) -/

/-- **Intended-Domain Non-Vacuity Witness (Table 1)**: Instantiates all physical HMT channel,
exploration-step, and non-degeneracy hypotheses of Theorem 1 (`thm_actualmeansestimate`),
Repaired Theorem 2 (`thm_upperboundErrProb_repaired`), and `tendsto_pilot_errorProb_zero` on
concrete 30 GHz millimeter-wave system parameters (`F = 1`, `Lx = Ly = 1 m`, `λ = 0.01 m`,
`d₀ = 10 m`, `P = 0.1 W`, `σ² = 10⁻¹⁴ W`, `(θ, φ) = (π / 4, π / 4)`). -/
theorem table1_intended_domain_witness :
    let F : ℝ := 1
    let Lx : ℝ := 1
    let Ly : ℝ := 1
    let lam : ℝ := 1 / 100
    let d₀ : ℝ := 10
    let P : ℝ := 1 / 10
    let σ_sq : ℝ := 1 / 10 ^ 14
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := Real.pi / 4
    let α₁ : ℝ := directionCosine₁ θ φ
    let α₂ : ℝ := directionCosine₂ θ φ
    let β₁₀ : ℝ := 247 / 500
    let β₂₀ : ℝ := 247 / 500
    let v : ℝ := 1 / 100
    let w : ℝ := 1 / 100
    let ε : ℝ := 1 / 10 ^ 4
    have hσ : 0 < σ_sq := by norm_num
    α₁ ∈ Icc (-1) 1 ∧ α₂ ∈ Icc (-1) 1 ∧
      β₁₀ ∈ Icc (-1) 1 ∧ β₂₀ ∈ Icc (-1) 1 ∧
      estimatePhaseShifts β₁₀ β₂₀ v w σ_sq
        (fun k : Fin 5 ↦
          let pair := explorationSet β₁₀ β₂₀ v w k
          expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2) = (α₁, α₂) ∧
      (∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (_hn : 1 ≤ n),
          (pilotNoiseMeasure n hσ.le).real
            {ω | ε ≤
              ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).1 - α₁) ^ 2 +
              ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).2 - α₂) ^ 2} ≤
            ∑ k : Fin 5,
              let pair := explorationSet β₁₀ β₂₀ v w k
              let lam_k := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
              2 * Real.exp (-((n : ℝ) / 8) * min (δ ^ 2 / (2 + 2 * lam_k) ^ 2) δ)) ∧
      Tendsto (fun n : ℕ ↦
        (pilotNoiseMeasure n hσ.le).real
          {ω | ε ≤
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).1 - α₁) ^ 2 +
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).2 - α₂) ^ 2})
        atTop (𝓝 0) := by
  dsimp only
  have hF : (0 : ℝ) < 1 := by norm_num
  have hLx : (0 : ℝ) < 1 := by norm_num
  have hLy : (0 : ℝ) < 1 := by norm_num
  have hlam : (0 : ℝ) < 1 / 100 := by norm_num
  have hd₀ : (0 : ℝ) < 10 := by norm_num
  have hP : (0 : ℝ) < 1 / 10 := by norm_num
  have hσ : (0 : ℝ) < 1 / 10 ^ 14 := by norm_num
  have hε : (0 : ℝ) < 1 / 10 ^ 4 := by norm_num
  have hv : (1 / 100 : ℝ) ≠ 0 := by norm_num
  have hw : (1 / 100 : ℝ) ≠ 0 := by norm_num
  have hv_lo : |(247 / 500 : ℝ) - 1 / 100| ≤ 1 := by norm_num
  have hv_hi : |(247 / 500 : ℝ) + 1 / 100| ≤ 1 := by norm_num
  have hw_lo : |(247 / 500 : ℝ) - 1 / 100| ≤ 1 := by norm_num
  have hw_hi : |(247 / 500 : ℝ) + 1 / 100| ≤ 1 := by norm_num
  have hkx : electricalSize 1 (1 / 100) * (1 / 100) = ((1 : ℤ) : ℝ) := by
    rw [electricalSize_def]; norm_num
  have hky : electricalSize 1 (1 / 100) * (1 / 100) = ((1 : ℤ) : ℝ) := by
    rw [electricalSize_def]; norm_num
  have hα₁ : directionCosine₁ (Real.pi / 4) (Real.pi / 4) = 1 / 2 := by
    rw [directionCosine₁_def, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring_nf
    norm_num
  have hα₂ : directionCosine₂ (Real.pi / 4) (Real.pi / 4) = 1 / 2 := by
    rw [directionCosine₂_def, Real.sin_pi_div_four]
    ring_nf
    norm_num
  have hx_nonint : ∀ m : ℤ,
      electricalSize 1 (1 / 100) *
        (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 247 / 500) ≠ (m : ℝ) := by
    intro m hm
    have hval : electricalSize 1 (1 / 100) *
        (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 247 / 500) = 3 / 5 := by
      rw [electricalSize_def, hα₁]; norm_num
    rw [hval] at hm
    have hm' : (3 : ℝ) = ((5 * m : ℤ) : ℝ) := by push_cast; linarith
    have hm_int : (3 : ℤ) = 5 * m := Int.cast_injective hm'
    omega
  have hy_nonint : ∀ m : ℤ,
      electricalSize 1 (1 / 100) *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 247 / 500) ≠ (m : ℝ) := by
    intro m hm
    have hval : electricalSize 1 (1 / 100) *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 247 / 500) = 3 / 5 := by
      rw [electricalSize_def, hα₂]; norm_num
    rw [hval] at hm
    have hm' : (3 : ℝ) = ((5 * m : ℤ) : ℝ) := by push_cast; linarith
    have hm_int : (3 : ℤ) = 5 * m := Int.cast_injective hm'
    omega
  have hxhalf_pos : directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 247 / 500 ≠ (1 / 100) / 2 := by
    rw [hα₁]; norm_num
  have hxhalf_neg :
      directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 247 / 500 ≠ -((1 / 100) / 2) := by
    rw [hα₁]; norm_num
  have hyhalf_pos : directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 247 / 500 ≠ (1 / 100) / 2 := by
    rw [hα₂]; norm_num
  have hyhalf_neg :
      directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 247 / 500 ≠ -((1 / 100) / 2) := by
    rw [hα₂]; norm_num
  refine ⟨directionCosine₁_mem_Icc _ _, directionCosine₂_mem_Icc _ _,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact thm_actualmeansestimate hF hLx hLy hlam hd₀ hP hv hw hv_lo hv_hi hw_lo hw_hi
      hkx hky hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  · exact thm_upperboundErrProb_repaired hF hLx hLy hlam hd₀ hP hσ hε hv hw
      hv_lo hv_hi hw_lo hw_hi hkx hky hx_nonint hy_nonint
      hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg
  · exact tendsto_pilot_errorProb_zero hF hLx hLy hlam hd₀ hP hσ hε hv hw
      hv_lo hv_hi hw_lo hw_hi hkx hky hx_nonint hy_nonint
      hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg

end Papers.arxiv_2301_03371
