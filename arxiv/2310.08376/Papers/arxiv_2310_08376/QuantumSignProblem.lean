module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.ForwardMonteCarlo
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantum Sign Problem, Short-Time Behavior, and Markovian Time Splitting

This module formalizes Section 4 (`\label{discussionSection}`, lines 895–936) of Clemens Etl,
Mauro Ballicchia, Mihail Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic
fields* (`arXiv:2310.08376v2`), together with a non-degenerate normalized 4D Gaussian joint witness
for `linearLorentzPhaseFlow`:

* Exponential weight growth `|s| = 41^n` (`abs_algoFWWeight_eq_forty_one_pow`) and backward
  weight factorization `abs_algoBWWeight_eq`, plus the exact `15^n` count of active scattering
  paths (`card_activeStencilPairs`, `card_piFinset_activeStencilPairs`).
* Short-time asymptotic dominance of the zeroth-order term
  (`tendsto_poissonScatteringProb_zero_right`,
  `tendsto_volume_Ioo_invTransformExpSample_zero_right`), exponential–factorial bounds on the
  observable resolvent terms (`abs_fwObservableResolventTerm_le`,
  `abs_bwObservableResolventTerm_le`), and the alternating-sign Taylor cancellation model
  (`tsum_neg_pow_div_factorial`).
* Uniform continuity of the resolvent series `continuousOn_tsum_bwWignerResolventTerm`, uniqueness
  of bounded continuous solutions to the damped stencil Fredholm equation
  (`eq_of_solves_damped_fredholm`), and the Markovian time-splitting semigroup theorem
  `tsum_bwWignerResolventTerm_add` (and its specialization to `linearLorentzPhaseFlow`).
* Joint non-degenerate 4D Gaussian witness `linearLorentzPhaseFlow_mc_joint_witness` with `B₁ = 1`.

## Main declarations

* `Papers.arxiv_2310_08376.abs_algoFWWeight_eq_pow`,
  `Papers.arxiv_2310_08376.abs_algoFWWeight_eq_forty_one_pow`,
  `Papers.arxiv_2310_08376.abs_algoBWWeight_eq`,
  `Papers.arxiv_2310_08376.activeStencilPairs`,
  `Papers.arxiv_2310_08376.card_activeStencilPairs`,
  `Papers.arxiv_2310_08376.card_piFinset_activeStencilPairs`
* `Papers.arxiv_2310_08376.abs_fwObservableResolventTerm_le`,
  `Papers.arxiv_2310_08376.abs_bwObservableResolventTerm_le`,
  `Papers.arxiv_2310_08376.tendsto_poissonScatteringProb_zero_right`,
  `Papers.arxiv_2310_08376.tsum_neg_pow_div_factorial`,
  `Papers.arxiv_2310_08376.abs_tsum_bwWignerResolventTerm_le`
* `Papers.arxiv_2310_08376.continuousOn_tsum_bwWignerResolventTerm`,
  `Papers.arxiv_2310_08376.eq_of_solves_damped_fredholm`,
  `Papers.arxiv_2310_08376.IsTimeAutonomousFlow`,
  `Papers.arxiv_2310_08376.tsum_bwWignerResolventTerm_add`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_tsum_bwWignerResolventTerm_add`
* `Papers.arxiv_2310_08376.gaussianNormalizedPhaseDensity`,
  `Papers.arxiv_2310_08376.integral_gaussianNormalizedPhaseDensity`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_mc_joint_witness`

## Source correspondence

* Section 4 (`\label{discussionSection}`, lines 895–936 of `arXiv:2310.08376v2`).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2310_08376

/-! ### Quantum particle weight growth and active-path explosion (Section 4) -/

section WeightGrowthAndActivePaths

/-- For every active `n`-step stencil path (`∀ k, α_{i_k, j_k} ≠ 0`), the absolute value of the
Algorithm 3.2 weight grows multiplicatively as `|α|^n` (Section 4, line 921). -/
theorem abs_algoFWWeight_eq_pow (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (h : ∀ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2 ≠ 0) :
    |algoFWWeight n ij| = wignerStencilAbsSum ^ n := by
  rw [algoFWWeight_eq, abs_mul, Finset.abs_prod]
  have hsign : (∏ k : Fin n, |stencilSign (ij k).1 (ij k).2|) = 1 :=
    Finset.prod_eq_one fun k _ ↦ abs_stencilSign_of_ne_zero (h k)
  rw [hsign, mul_one, abs_of_nonneg (pow_nonneg wignerStencilAbsSum_pos.le n)]

/-- Explicit base-41 weight growth `|s| = 41^n` along every active `n`-step stencil trajectory. -/
theorem abs_algoFWWeight_eq_forty_one_pow (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (h : ∀ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2 ≠ 0) :
    |algoFWWeight n ij| = (41 : ℝ) ^ n := by
  rw [abs_algoFWWeight_eq_pow n ij h, wignerStencilAbsSum_eq]

/-- Absolute-value factorization of the Algorithm 3.1 backward particle weight along active
scattering paths when `0 ≤ γ`, `0 ≤ T`, and `0 ≤ t i`. -/
theorem abs_algoBWWeight_eq (n : ℕ) {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {t : Fin n → ℝ} (ht : ∀ i : Fin n, 0 ≤ t i)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (h : ∀ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2 ≠ 0) :
    |algoBWWeight n γ T t ij| = γ ^ n * (41 : ℝ) ^ n * bwTimeLengthProd n T t := by
  rw [algoBWWeight_eq, abs_mul, Finset.abs_prod]
  have hsign : (∏ k : Fin n, |stencilSign (ij k).1 (ij k).2|) = 1 :=
    Finset.prod_eq_one fun k _ ↦ abs_stencilSign_of_ne_zero (h k)
  have hprod_nonneg : 0 ≤ bwTimeLengthProd n T t := by
    cases n with
    | zero => simp
    | succ m =>
      rw [bwTimeLengthProd_succ]
      exact mul_nonneg hT (Finset.prod_nonneg fun i _ ↦ ht (Fin.castSucc i))
  rw [hsign, mul_one, wignerStencilAbsSum_eq,
    abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hγ n) (by positivity)) hprod_nonneg)]

/-- Active scattering index pairs `(i, j) ∈ stencilPairs` having nonzero stencil weight
`α_{i, j} ≠ 0` (Section 2.2.2, line 440; Section 4, line 930). -/
def activeStencilPairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  stencilPairs.filter (fun ij ↦ wignerStencilAlphaInt ij.1 ij.2 ≠ 0)

theorem activeStencilPairs_def :
    activeStencilPairs = stencilPairs.filter (fun ij ↦ wignerStencilAlphaInt ij.1 ij.2 ≠ 0) := by
  rfl

/-- Membership characterization for `activeStencilPairs` in terms of `wignerStencilAlpha`. -/
@[simp, grind =]
theorem mem_activeStencilPairs_iff {ij : (Fin 2 → ℤ) × (Fin 2 → ℤ)} :
    ij ∈ activeStencilPairs ↔ ij ∈ stencilPairs ∧ wignerStencilAlpha ij.1 ij.2 ≠ 0 := by
  rw [activeStencilPairs_def, Finset.mem_filter, wignerStencilAlpha_def, Int.cast_ne_zero]

/-- There are exactly 15 active scattering directions at each scattering event. -/
@[simp, grind =]
theorem card_activeStencilPairs : activeStencilPairs.card = 15 :=
  card_filter_wignerStencilAlphaInt_ne_zero

/-- Exponential path explosion (Section 2.2.2, line 440; Appendix A;
Section 4, line 930): there are exactly `15^n` active `n`-step scattering sequences. -/
theorem card_piFinset_activeStencilPairs (n : ℕ) :
    (Fintype.piFinset (fun _ : Fin n ↦ activeStencilPairs)).card = 15 ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_activeStencilPairs]

/-- Restricting stencil sums over `Fintype.piFinset (fun _ ↦ stencilPairs)` to active tuples
leaves any sum weighted by `∏ k, wignerStencilAlpha (ij k).1 (ij k).2` unchanged. -/
theorem sum_piFinset_activeStencilPairs_eq (n : ℕ)
    (g : (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ℝ) :
    (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ activeStencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) * g ij) =
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) * g ij := by
  refine Finset.sum_subset (fun ij hij ↦ Fintype.mem_piFinset.mpr fun k ↦
      (mem_activeStencilPairs_iff.mp (Fintype.mem_piFinset.mp hij k)).1) fun ij hij hnot ↦ ?_
  simp only [Fintype.mem_piFinset, mem_activeStencilPairs_iff, not_forall, not_and,
    not_not] at hij hnot
  obtain ⟨k, hk⟩ := hnot
  have hzero : wignerStencilAlpha (ij k).1 (ij k).2 = 0 := hk (hij k)
  rw [Finset.prod_eq_zero (Finset.mem_univ k) hzero, zero_mul]

end WeightGrowthAndActivePaths

/-! ### Short-time bounds, asymptotic zeroth-term dominance, and sign cancellation -/

section ShortTimeAndSignProblem

private lemma abs_iteratedFwTimeIntegralFrom_le_qsp :
    ∀ (k : ℕ) {a b M : ℝ}, a ≤ b → 0 ≤ M →
      {f : (Fin k → ℝ) → ℝ} → Continuous f → (∀ s ∈ fwSimplex k a b, |f s| ≤ M) →
      |iteratedFwTimeIntegralFrom k a b f| ≤ (b - a) ^ k / (k.factorial : ℝ) * M := by
  intro k a b M hab _ f hf_cont hf_le
  rw [← setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom k hab f hf_cont,
    ← iteratedFwTimeIntegralFrom_const k hab M,
    ← setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom k hab _ continuous_const]
  have hf_int : IntegrableOn f (fwSimplex k a b) volume := by
    have hcomp : IsCompact (Set.univ.pi (fun _ : Fin k ↦ Set.Icc a b)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (hf_cont.continuousOn.integrableOn_compact hcomp).mono_set
      fun _ hs m _ ↦ ⟨((mem_fwSimplex_iff.mp hs).1 m).1.le, ((mem_fwSimplex_iff.mp hs).1 m).2.le⟩
  have hM_int : IntegrableOn (fun _ : Fin k → ℝ ↦ M) (fwSimplex k a b) volume :=
    integrableOn_const (hs := (volume_fwSimplex_lt_top k a b).ne)
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ s in fwSimplex k a b, f s‖
      ≤ ∫ s in fwSimplex k a b, ‖f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in fwSimplex k a b, M :=
        setIntegral_mono_on hf_int.norm hM_int (measurableSet_fwSimplex k a b) fun s hs ↦ by
          simpa [Real.norm_eq_abs] using hf_le s hs

private lemma sum_abs_prod_wignerStencilAlpha_qsp (n : ℕ) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| = (41 : ℝ) ^ n := by
  have h : (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      ∏ k : Fin n, |wignerStencilAlpha (ij k).1 (ij k).2|) =
      ∏ _ : Fin n, ∑ pq ∈ stencilPairs, |wignerStencilAlpha pq.1 pq.2| :=
    (Finset.prod_univ_sum (fun _ : Fin n ↦ stencilPairs)
      (fun (_ : Fin n) (pq : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ↦
        |wignerStencilAlpha pq.1 pq.2|)).symm
  simp only [Finset.abs_prod, h, sum_abs_wignerStencilAlpha, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma continuous_singleScatterEquiv_symm_qsp {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (singleScatterEquiv Φ ΔP ΔX q.1 i j).symm q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  exact hfin.congr fun q ↦ (singleScatterEquiv_symm_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_symm_qsp {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        (bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)
  | 0, _ => continuous_fst.congr fun q ↦ by simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv_symm_qsp hflow ΔP ΔX k
      (fun j ↦ ij (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last k))
          (ij (Fin.last k)).1 (ij (Fin.last k)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm_qsp hflow ΔP ΔX
        (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_symm_qsp {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_bwScatterChainEquiv_symm_qsp hflow ΔP ΔX n ij)))
  exact hfin.congr fun q ↦ by
    rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

/-- Exponential–factorial bound on `fwObservableResolventTerm`: for `0 ≤ γ`, `0 ≤ T`, jointly
continuous `Φ.flow`, bounded continuous observable `A (·) T` (`|A z T| ≤ C`), and `L¹` initial
Wigner function `fw₀`, `|⟨A⟩_n(T)| ≤ (41 * γ * T)^n / n! * e^{-γ T} * (C * ∫ ‖fw₀‖)`. -/
theorem abs_fwObservableResolventTerm_le {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    |fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n| ≤
      (41 * γ * T) ^ n / (n.factorial : ℝ) *
        (Real.exp (-γ * T) * (C * ∫ z₀, ‖fw₀ z₀‖)) := by
  have hC : 0 ≤ C := (abs_nonneg (A 0 T)).trans (hA_bd 0)
  let S_fw : (Fin n → ℝ) → ℝ := fun s ↦
    γ ^ n * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T
  have hrev_cont : Continuous (fun s : Fin n → ℝ ↦ fun l : Fin n ↦ s (Fin.rev l)) :=
    continuous_pi fun l ↦ continuous_apply (Fin.rev l)
  have hS_fw_cont : Continuous S_fw := by
    refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
    have hmap : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm q.1) T) :=
      hA_cont.comp ((continuous_scatteredFlowEquiv_symm_qsp hflow ΔP ΔX T n
        (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
    refine continuous_of_dominated (bound := fun z₀ ↦ C * ‖fw₀ z₀‖)
      (fun s ↦ hfw₀_int.aestronglyMeasurable.mul
        (hmap.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun s ↦ Filter.Eventually.of_forall fun z₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul (hA_bd _) le_rfl (abs_nonneg _) hC)
      (hfw₀_int.norm.const_mul C)
      (Filter.Eventually.of_forall fun z₀ ↦ continuous_const.mul
        (hmap.comp (continuous_const.prodMk continuous_id)))
  have hfw_sur : ∀ s ∈ fwSimplex n 0 T,
      S_fw s = fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n s := fun s hs ↦ by
    have hmem := mem_fwSimplex_iff.mp hs
    have hanti : StrictAnti (fun l : Fin n ↦ s (Fin.rev l)) :=
      fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)
    have hT' : ∀ l : Fin n, s (Fin.rev l) < T := fun l ↦ (hmem.1 (Fin.rev l)).2
    dsimp only [S_fw]
    rw [fwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
    have hinv := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀
      hanti hT' (fun l ↦ ij (Fin.rev l))
    simpa [Fin.rev_rev] using congrArg (fun u ↦ fw₀ z₀ * A u T) hinv.symm
  have heq_it : fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n =
      iteratedFwTimeIntegralFrom n 0 T S_fw := by
    rw [fwObservableResolventTerm_def, iteratedFwTimeIntegral_def]
    exact (iteratedFwTimeIntegralFrom_eq_of_strictMono n hT hfw_sur).symm
  have hbd_S : ∀ s ∈ fwSimplex n 0 T,
      |S_fw s| ≤ γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖) := fun s _ ↦ by
    dsimp only [S_fw]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le :
        |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                (fun l ↦ ij (Fin.rev l))).symm z₀) T| ≤
          (41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖) := by
      calc
        |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                (fun l ↦ ij (Fin.rev l))).symm z₀) T|
          ≤ ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              |(∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
                ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                  (fun l ↦ ij (Fin.rev l))).symm z₀) T| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                (C * ∫ z₀, ‖fw₀ z₀‖) := by
            refine Finset.sum_le_sum fun ij _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc
              |∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                  (fun l ↦ ij (Fin.rev l))).symm z₀) T|
                = ‖∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                    (fun l ↦ ij (Fin.rev l))).symm z₀) T‖ := (Real.norm_eq_abs _).symm
              _ ≤ ∫ z₀, ‖fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                    (fun l ↦ ij (Fin.rev l))).symm z₀) T‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ z₀, C * ‖fw₀ z₀‖ := by
                  refine integral_mono ?_ (hfw₀_int.norm.const_mul C) fun z₀ ↦ ?_
                  · have hmap_c : Continuous (fun z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
                        A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                          (fun l ↦ ij (Fin.rev l))).symm z₀) T) :=
                      hA_cont.comp ((continuous_scatteredFlowEquiv_symm_qsp hflow ΔP ΔX T n
                        (fun l ↦ ij (Fin.rev l))).comp (continuous_id.prodMk continuous_const))
                    exact ((hfw₀_int.norm.const_mul C).mono'
                      (hfw₀_int.aestronglyMeasurable.mul hmap_c.aestronglyMeasurable)
                      (Filter.Eventually.of_forall fun z₀ ↦ by
                        change |fw₀ z₀ * _| ≤ C * ‖fw₀ z₀‖
                        rw [abs_mul, mul_comm |fw₀ z₀|]
                        exact mul_le_mul (hA_bd _) le_rfl (abs_nonneg _) hC)).norm
                  · rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
                    exact mul_le_mul (hA_bd _) le_rfl (abs_nonneg _) hC
              _ = C * ∫ z₀, ‖fw₀ z₀‖ := integral_const_mul C _
        _ = (41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖) := by
            rw [← Finset.sum_mul, sum_abs_prod_wignerStencilAlpha_qsp]
    calc
      γ ^ n * Real.exp (-γ * T) *
          |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
                ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                  (fun l ↦ ij (Fin.rev l))).symm z₀) T|
        ≤ γ ^ n * Real.exp (-γ * T) * ((41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖) := by ring
  have hM_nonneg : 0 ≤ γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * (C * ∫ z₀, ‖fw₀ z₀‖) :=
    mul_nonneg (by positivity) (mul_nonneg hC (integral_nonneg fun _ ↦ norm_nonneg _))
  rw [heq_it]
  refine (abs_iteratedFwTimeIntegralFrom_le_qsp n (a := 0) (b := T) hT hM_nonneg
    hS_fw_cont hbd_S).trans_eq ?_
  rw [sub_zero, mul_pow, mul_pow]
  ring
where
  iteratedFwTimeIntegralFrom_eq_of_strictMono :
      ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
        (∀ s ∈ fwSimplex k a b, f s = g s) →
        iteratedFwTimeIntegralFrom k a b f = iteratedFwTimeIntegralFrom k a b g
    | 0, _, _, _, _, _, h => by
      rw [iteratedFwTimeIntegralFrom_zero, iteratedFwTimeIntegralFrom_zero]
      exact h Fin.elim0 (mem_fwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
    | m + 1, f, g, a, b, hab, h => by
      rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
      refine iteratedFwTimeIntegralFrom_eq_of_strictMono m
        (f := fun σ ↦ f (Fin.cons s₁ σ)) (g := fun σ ↦ g (Fin.cons s₁ σ)) hs₁.2.le fun σ hσ ↦ ?_
      have hmem := mem_fwSimplex_iff.mp hσ
      refine h (Fin.cons s₁ σ) (mem_fwSimplex_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩)
      · cases k using Fin.cases with
        | zero => exact hs₁
        | succ l => exact ⟨hs₁.1.trans (hmem.1 l).1, (hmem.1 l).2⟩
      · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
        · cases j' using Fin.cases with
          | zero => exact (lt_irrefl 0 h').elim
          | succ l => simpa using (hmem.1 l).1
        · cases j' using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ h').elim
          | succ l => simpa using hmem.2 (Fin.succ_lt_succ_iff.mp h')

/-- Exponential–factorial bound on `bwObservableResolventTerm` for volume-preserving `Φ`. -/
theorem abs_bwObservableResolventTerm_le {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX : ℝ) {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    |bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n| ≤
      (41 * γ * T) ^ n / (n.factorial : ℝ) *
        (Real.exp (-γ * T) * (C * ∫ z₀, ‖fw₀ z₀‖)) := by
  rw [bwObservableResolventTerm_eq_fwObservableResolventTerm hflow hΦ ΔP ΔX γ hT hA_cont
    hfw₀_int hA_bd n]
  exact abs_fwObservableResolventTerm_le Φ hflow ΔP ΔX hγ hT hA_cont hfw₀_int hA_bd n

/-- Short-time zeroth-order dominance in the Poisson scattering-count distribution (Section 2.4.3,
line 656; Section 4, line 933): as `T → 0⁺`, the no-scattering probability
`poissonScatteringProb 0 γ T` tends to `1`. -/
theorem tendsto_poissonScatteringProb_zero_right (γ : ℝ) :
    Filter.Tendsto (fun T ↦ poissonScatteringProb 0 γ T) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hev : ∀ᶠ T in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      poissonScatteringProb 0 γ T = Real.exp (-γ * T) := by
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    rw [poissonScatteringProb_eq 0 γ hT.le]
    simp
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : Continuous (fun T : ℝ ↦ Real.exp (-γ * T)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)

/-- Short-time dominance of `t' > T` in Algorithm 3.2 exponential sampling (Section 2.4.3, line
656; Section 4, line 933): for `γ > 0`, as `T → 0⁺`, the probability that the first
inverse-transform scattering sample exceeds `T` tends to `1`. -/
theorem tendsto_volume_Ioo_invTransformExpSample_zero_right {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto
      (fun T ↦ volume {r ∈ Set.Ioo (0 : ℝ) 1 | T < invTransformExpSample γ r})
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ≥0∞)) := by
  have hev : ∀ᶠ T in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      volume {r ∈ Set.Ioo (0 : ℝ) 1 | T < invTransformExpSample γ r} =
        ENNReal.ofReal (Real.exp (-γ * T)) := by
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    exact volume_Ioo_inter_lt_invTransformExpSample hγ hT.le
  refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : Continuous (fun T : ℝ ↦ ENNReal.ofReal (Real.exp (-γ * T))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)

/-- Taylor-series sign cancellation prototype (Section 4, line 934): for `x > 0`, the alternating
terms `(-1)^n x^n / n!` sum to `e^{-x} < 1`, whereas the absolute sums `x^n / n!` grow
exponentially to `e^x`. -/
theorem tsum_neg_pow_div_factorial (x : ℝ) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) = Real.exp (-x) := by
  have heq : (fun n : ℕ ↦ (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) =
      fun n ↦ (-x) ^ n / (n.factorial : ℝ) := by
    ext n; rw [show -x = (-1) * x by ring, mul_pow]
  rw [heq, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (-x)).tsum_eq

/-- For `x > 0`, the alternating Taylor sum `∑' n, (-1)^n x^n / n! < 1` while the absolute-value
series sums to `e^x > 1`. -/
theorem tsum_neg_pow_div_factorial_lt_one {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)) < 1 ∧
      1 < (∑' n : ℕ, |(-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)|) := by
  rw [tsum_neg_pow_div_factorial x]
  refine ⟨Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx), ?_⟩
  have heq : (fun n : ℕ ↦ |(-1 : ℝ) ^ n * x ^ n / (n.factorial : ℝ)|) =
      fun n ↦ x ^ n / (n.factorial : ℝ) := by
    ext n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hx.le n), Nat.abs_cast]
  rw [heq, (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq, ← Real.exp_eq_exp_ℝ]
  exact Real.one_lt_exp_iff.mpr hx

/-- Uniform exponential growth bound `|∑' n, f_n(z, t)| ≤ e^{40 γ t} M` on the full backward
Wigner resolvent series. -/
theorem abs_tsum_bwWignerResolventTerm_le {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ t M : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    |∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t| ≤
      Real.exp (40 * γ * t) * M := by
  have hpow : Summable (fun n : ℕ ↦ ((41 * γ * t) ^ n / (n.factorial : ℝ)) *
      (Real.exp (-γ * t) * M)) :=
    (Real.summable_pow_div_factorial (41 * γ * t)).mul_right _
  have hsum : Summable (fun n : ℕ ↦ bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) :=
    summable_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht hM hfw₀ hbd z
  have hnorm : ‖∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t‖ ≤
      ∑' n : ℕ, ((41 * γ * t) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * t) * M) := by
    refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
    refine hsum.norm.tsum_le_tsum (fun n ↦ ?_) hpow
    rw [Real.norm_eq_abs]
    refine (abs_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ ht hM hfw₀ hbd n z).trans_eq ?_
    rw [mul_pow, mul_pow]; ring
  have htsum_eq :
      (∑' n : ℕ, ((41 * γ * t) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * t) * M)) =
        Real.exp (40 * γ * t) * M := by
    have hs : HasSum (fun n : ℕ ↦ (41 * γ * t) ^ n / (n.factorial : ℝ))
        (Real.exp (41 * γ * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (41 * γ * t)
    rw [(hs.mul_right (Real.exp (-γ * t) * M)).tsum_eq, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rwa [Real.norm_eq_abs, htsum_eq] at hnorm

end ShortTimeAndSignProblem

/-! ### Resolvent continuity, Fredholm uniqueness, and Markovian time splitting (Section 4) -/

section MarkovianTimeSplitting

/-- Joint continuity on `Set.univ ×ˢ Set.Icc 0 T` of the backward Wigner resolvent series
`u(z, t) = ∑' n, f_n(z, t)` via uniform M-test convergence (`continuousOn_tsum`). -/
theorem continuousOn_tsum_bwWignerResolventTerm {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T M : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M) :
    ContinuousOn
      (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T) := by
  let u : ℕ → ℝ := fun n ↦ (41 * γ * T) ^ n / (n.factorial : ℝ) * M
  have hu : Summable u := (Real.summable_pow_div_factorial (41 * γ * T)).mul_right M
  refine continuousOn_tsum (u := u) (fun n ↦ ?_) hu fun n q hq ↦ ?_
  · exact (continuousOn_bwWignerResolventTerm Φ hflow ΔP ΔX γ hfw₀ n).mono
      (Set.prod_mono Subset.rfl Set.Icc_subset_Ici_self)
  · rw [Real.norm_eq_abs]
    have ht : q.2 ∈ Set.Icc (0 : ℝ) T := hq.2
    have h1 := abs_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ ht.1 hM hfw₀ hbd n q.1
    have hexp : Real.exp (-γ * q.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
    have hpow : (41 * γ * q.2) ^ n ≤ (41 * γ * T) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hγ) ht.1)
        (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (by positivity) hγ)) n
    refine h1.trans ?_
    have heq : q.2 ^ n / (n.factorial : ℝ) * (γ ^ n * Real.exp (-γ * q.2) * (41 : ℝ) ^ n * M) =
        ((41 * γ * q.2) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * q.2) * M) := by
      rw [mul_pow, mul_pow]; ring
    rw [heq]
    calc
      ((41 * γ * q.2) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * q.2) * M)
        ≤ ((41 * γ * T) ^ n / (n.factorial : ℝ)) * (1 * M) := by gcongr
      _ = u n := by simp [u]

/-- Phase-space continuity of `z ↦ ∑' n, f_n(z, t)` for every fixed `t ≥ 0`. -/
theorem continuous_tsum_bwWignerResolventTerm {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ t M : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M) :
    Continuous (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) := by
  have hcontOn := continuousOn_tsum_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht hM hfw₀ hbd
  rw [← continuousOn_univ]
  exact hcontOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun z _ ↦ ⟨Set.mem_univ z, ⟨ht, le_rfl⟩⟩

private lemma continuousOn_bwShiftFlow {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ)
    (ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun t₁ : ℝ ↦
      (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
       phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2)) := by
  have hbw : Continuous (fun t₁ : ℝ ↦ Φ.flow t₁ t z) :=
    hflow.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  simp_rw [bwFlow_def]
  refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
  · have ha : Continuous (fun t₁ : ℝ ↦ (Φ.flow t₁ t z).1 a) :=
      (continuous_apply a).comp (continuous_fst.comp hbw)
    simp only [phaseShift1D_apply]
    change Continuous (fun t₁ ↦ (Φ.flow t₁ t z).1 a + (ij₁.1 a : ℝ) * ΔP)
    exact continuous_add.comp (ha.prodMk continuous_const)
  · have ha : Continuous (fun t₁ : ℝ ↦ (Φ.flow t₁ t z).2 a) :=
      (continuous_apply a).comp (continuous_snd.comp hbw)
    simp only [phaseShift1D_apply]
    change Continuous (fun t₁ ↦ (Φ.flow t₁ t z).2 a + (ij₁.2 a : ℝ) * ΔX)
    exact continuous_add.comp (ha.prodMk continuous_const)

private lemma intervalIntegrable_damped_stencil_op {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ T : ℝ)
    {f : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hf_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ f q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable
      (fun t₁ : ℝ ↦ γ * Real.exp (-γ * (t - t₁)) *
        ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
          f (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
             phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁)
      volume 0 t := by
  have hcont : ContinuousOn
      (fun t₁ : ℝ ↦ γ * Real.exp (-γ * (t - t₁)) *
        ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
          f (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
             phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁)
      (Set.Icc 0 t) := by
    refine ((continuous_const.mul (Real.continuous_exp.comp
      (by fun_prop : Continuous fun t₁ ↦ -γ * (t - t₁)))).continuousOn).mul ?_
    refine continuousOn_finsetSum stencilPairs fun ij₁ _ ↦ continuousOn_const.mul ?_
    refine hf_cont.comp ((continuousOn_bwShiftFlow Φ hflow ΔP ΔX z t ij₁).prodMk
      continuous_id).continuousOn ?_
    intro t₁ ht₁
    exact ⟨Set.mem_univ _, ht₁.1, ht₁.2.trans ht.2⟩
  exact hcont.intervalIntegrable_of_Icc ht.1

/-- **Uniqueness of Bounded Continuous Solutions to the Damped Stencil Fredholm Equation**:
any two functions continuous and uniformly bounded on `Set.univ ×ˢ Set.Icc 0 T` that satisfy
Eq. `\label{eq:fh1}` with the same initial datum `fw_init` agree identically on
`Set.univ ×ˢ Set.Icc 0 T`. -/
theorem eq_of_solves_damped_fredholm {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T M₀ : ℝ} (hγ : 0 ≤ γ)
    (fw_init : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    {f₁ f₂ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hf₁_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ f₁ q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hf₂_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ f₂ q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hf₁_bd : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) T, |f₁ z t| ≤ M₀)
    (hf₂_bd : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) T, |f₂ z t| ≤ M₀)
    (hf₁_sol : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) T,
      f₁ z t = Real.exp (-γ * t) * fw_init (bwFlow Φ 0 z.1 z.2 t) +
        ∫ t₁ in (0 : ℝ)..t, γ * Real.exp (-γ * (t - t₁)) *
          ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
            f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁)
    (hf₂_sol : ∀ z, ∀ t ∈ Set.Icc (0 : ℝ) T,
      f₂ z t = Real.exp (-γ * t) * fw_init (bwFlow Φ 0 z.1 z.2 t) +
        ∫ t₁ in (0 : ℝ)..t, γ * Real.exp (-γ * (t - t₁)) *
          ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
            f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    f₁ z t = f₂ z t := by
  have hiter : ∀ k : ℕ, ∀ z', ∀ s ∈ Set.Icc (0 : ℝ) T,
      |f₁ z' s - f₂ z' s| ≤ (41 * γ * s) ^ k / (k.factorial : ℝ) * (2 * M₀) := by
    intro k
    induction k with
    | zero =>
      intro z' s hs
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      calc
        |f₁ z' s - f₂ z' s|
          ≤ |f₁ z' s| + |f₂ z' s| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add (hf₁_bd z' s hs) (hf₂_bd z' s hs)
        _ = 2 * M₀ := by ring
    | succ k ih =>
      intro z' s hs
      rw [hf₁_sol z' s hs, hf₂_sol z' s hs, add_sub_add_left_eq_sub]
      have hint₁ := intervalIntegrable_damped_stencil_op Φ hflow ΔP ΔX γ T hf₁_cont z' hs
      have hint₂ := intervalIntegrable_damped_stencil_op Φ hflow ΔP ΔX γ T hf₂_cont z' hs
      rw [← intervalIntegral.integral_sub hint₁ hint₂]
      let B : ℝ → ℝ := fun t₁ ↦ 41 * γ * ((41 * γ * t₁) ^ k / (k.factorial : ℝ) * (2 * M₀))
      have hB_cont : Continuous B := by fun_prop
      have hnorm_le : ∀ t₁ ∈ Set.Icc (0 : ℝ) s,
          ‖(γ * Real.exp (-γ * (s - t₁)) *
              ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
                f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                    phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁) -
            (γ * Real.exp (-γ * (s - t₁)) *
              ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
                f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                    phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁)‖ ≤
            B t₁ := fun t₁ ht₁ ↦ by
        rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (mul_nonneg hγ (Real.exp_pos _).le)]
        have hexp_le : Real.exp (-γ * (s - t₁)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht₁.2])
        have hsub_sum :
            |∑ ij₁ ∈ stencilPairs,
                (wignerStencilAlpha ij₁.1 ij₁.2 *
                  f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                      phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁ -
                 wignerStencilAlpha ij₁.1 ij₁.2 *
                  f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                      phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁)| ≤
              (41 : ℝ) * ((41 * γ * t₁) ^ k / (k.factorial : ℝ) * (2 * M₀)) := by
          calc
            |∑ ij₁ ∈ stencilPairs,
                (wignerStencilAlpha ij₁.1 ij₁.2 *
                  f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                      phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁ -
                 wignerStencilAlpha ij₁.1 ij₁.2 *
                  f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                      phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁)|
              ≤ ∑ ij₁ ∈ stencilPairs,
                  |wignerStencilAlpha ij₁.1 ij₁.2 *
                    (f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                        phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁ -
                     f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                        phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁)| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                  refine Finset.sum_congr rfl fun ij₁ _ ↦ by ring_nf
            _ ≤ ∑ ij₁ ∈ stencilPairs,
                  |wignerStencilAlpha ij₁.1 ij₁.2| *
                    ((41 * γ * t₁) ^ k / (k.factorial : ℝ) * (2 * M₀)) := by
                  refine Finset.sum_le_sum fun ij₁ _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (ih _ t₁ ⟨ht₁.1, ht₁.2.trans hs.2⟩) (abs_nonneg _)
            _ = (41 : ℝ) * ((41 * γ * t₁) ^ k / (k.factorial : ℝ) * (2 * M₀)) := by
                  rw [← Finset.sum_mul, sum_abs_wignerStencilAlpha]
        have hstep1 :
            γ * Real.exp (-γ * (s - t₁)) *
                |∑ ij₁ ∈ stencilPairs,
                  (wignerStencilAlpha ij₁.1 ij₁.2 *
                    f₁ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                        phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁ -
                   wignerStencilAlpha ij₁.1 ij₁.2 *
                    f₂ (phaseShift1D ΔP (bwFlow Φ t₁ z'.1 z'.2 s).1 ij₁.1,
                        phaseShift1D ΔX (bwFlow Φ t₁ z'.1 z'.2 s).2 ij₁.2) t₁)| ≤
              (γ * 1) * ((41 : ℝ) * ((41 * γ * t₁) ^ k / (k.factorial : ℝ) * (2 * M₀))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hγ) hsub_sum (abs_nonneg _)
            (mul_nonneg hγ zero_le_one)
        exact hstep1.trans_eq (by dsimp only [B]; ring)
      have hderiv : ∀ t₁ ∈ uIcc (0 : ℝ) s,
          HasDerivAt (fun r : ℝ ↦ (41 * γ * r) ^ (k + 1) / ((k + 1).factorial : ℝ) * (2 * M₀))
            (B t₁) t₁ := fun t₁ _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ 41 * γ * r) (41 * γ) t₁ := by
          simpa using (hasDerivAt_id t₁).const_mul (41 * γ)
        have hpow := (hlin.pow (k + 1)).div_const ((k + 1).factorial : ℝ) |>.mul_const (2 * M₀)
        refine hpow.congr_deriv ?_
        dsimp only [B]
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      have hint_B :
          (∫ t₁ in (0 : ℝ)..s, B t₁) =
            (41 * γ * s) ^ (k + 1) / ((k + 1).factorial : ℝ) * (2 * M₀) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hB_cont.intervalIntegrable 0 s)]
        simp [zero_pow (Nat.succ_ne_zero k)]
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le hs.1
        (Filter.Eventually.of_forall fun t₁ ht₁ ↦ hnorm_le t₁ ⟨ht₁.1.le, ht₁.2⟩)
        (hB_cont.intervalIntegrable 0 s)).trans_eq hint_B
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ (41 * γ * t) ^ k / (k.factorial : ℝ) * (2 * M₀))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.summable_pow_div_factorial (41 * γ * t)).tendsto_atTop_zero.mul_const
      (2 * M₀))
  have hle_zero : |f₁ z t - f₂ z t| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun k ↦ hiter k z t ht)
  have hzero : |f₁ z t - f₂ z t| = 0 := le_antisymm hle_zero (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- A phase-space flow `Φ` is time-autonomous if shifting both time arguments by any `t₀ : ℝ`
leaves `Φ.flow` unchanged: `Φ.flow (τ + t₀) (t + t₀) z = Φ.flow τ t z`. -/
def IsTimeAutonomousFlow {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) : Prop :=
  ∀ τ t t₀ : ℝ, ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), Φ.flow (τ + t₀) (t + t₀) z = Φ.flow τ t z

theorem isTimeAutonomousFlow_def {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) :
    IsTimeAutonomousFlow Φ ↔
      ∀ τ t t₀ : ℝ, ∀ z : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        Φ.flow (τ + t₀) (t + t₀) z = Φ.flow τ t z := by rfl

/-- The constant-force phase-space flow is time-autonomous. -/
theorem isTimeAutonomousFlow_constantForcePhaseFlow (m : ℝ) (F₀ : Fin 2 → ℝ) :
    IsTimeAutonomousFlow (constantForcePhaseFlow m F₀) := fun τ t t₀ z ↦ by
  simp [constantForcePhaseFlow_flow]

/-- The 2D linear-field Lorentz phase-space flow `linearLorentzPhaseFlow` is time-autonomous for
all parameters `(e, m, B₀, B₁, E_x, E_y)`. -/
theorem isTimeAutonomousFlow_linearLorentzPhaseFlow (e m B₀ B₁ E_x E_y : ℝ) :
    IsTimeAutonomousFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) := by
  intro τ t t₀ z
  let Φ := linearLorentzPhaseFlow e m B₀ B₁ E_x E_y
  let P : ℝ → (Fin 2 → ℝ) := fun s ↦ (Φ.flow (s + t₀) (t + t₀) z).1
  let X : ℝ → (Fin 2 → ℝ) := fun s ↦ (Φ.flow (s + t₀) (t + t₀) z).2
  have htraj_base := continuous_linearLorentzPhaseFlow_traj e m B₀ B₁ E_x E_y (t + t₀) z
  have hP : Continuous P :=
    continuous_fst.comp (htraj_base.comp (continuous_id.add continuous_const))
  have hX : Continuous X :=
    continuous_snd.comp (htraj_base.comp (continuous_id.add continuous_const))
  have hbw := isBackwardNewtonianTrajectory_iff.mp (Φ.isBackward_flow (t + t₀) z)
  have htraj :
      IsBackwardNewtonianTrajectory m (linearLorentzForce2D e m B₀ B₁ E_x E_y) z.1 z.2 t P X := by
    rw [isBackwardNewtonianTrajectory_iff]
    refine ⟨fun s i ↦ ?_, fun s i ↦ ?_⟩
    · have hs := hbw.1 (s + t₀) i
      have hshift :
          (∫ u in s..t, P u i / m) =
            ∫ w in (s + t₀)..(t + t₀), (Φ.flow w (t + t₀) z).1 i / m :=
        intervalIntegral.integral_comp_add_right (fun w ↦ (Φ.flow w (t + t₀) z).1 i / m) t₀
      dsimp only [P, X] at hshift ⊢
      rw [hshift]
      exact hs
    · have hs := hbw.2 (s + t₀) i
      have hshift :
          (∫ u in s..t, linearLorentzForce2D e m B₀ B₁ E_x E_y (P u) (X u) i) =
            ∫ w in (s + t₀)..(t + t₀),
              linearLorentzForce2D e m B₀ B₁ E_x E_y
                (Φ.flow w (t + t₀) z).1 (Φ.flow w (t + t₀) z).2 i :=
        intervalIntegral.integral_comp_add_right
          (fun w ↦ linearLorentzForce2D e m B₀ B₁ E_x E_y
            (Φ.flow w (t + t₀) z).1 (Φ.flow w (t + t₀) z).2 i) t₀
      dsimp only [P, X] at hshift ⊢
      rw [hshift]
      exact hs
  exact eq_linearLorentzPhaseFlow_of_isBackwardNewtonianTrajectory hP hX htraj τ

/-- **Markovian Time-Splitting Semigroup Theorem** (Section 4, lines 934–935): for any
time-autonomous flow `Φ` with jointly continuous `Φ.flow`, `0 ≤ γ`, `0 ≤ t₁`, `0 ≤ t₂`, and
continuous bounded initial datum `fw₀`, evolving first over `[0, t₁]` to obtain `f_w(·, t₁)` and
using that full phase-space snapshot as initial datum over `[0, t₂]` recovers `f_w(z, t₁ + t₂)`
identically. -/
theorem tsum_bwWignerResolventTerm_add {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hauto : IsTimeAutonomousFlow Φ)
    (ΔP ΔX : ℝ) {γ M t₁ t₂ : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ
        (fun z' ↦ ∑' k : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ k z' t₁) n z t₂) =
      ∑' m : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ m z (t₁ + t₂) := by
  let u : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ :=
    fun z' t ↦ ∑' k : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ k z' t
  let fw₁ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := fun z' ↦ u z' t₁
  let M₁ : ℝ := Real.exp (40 * γ * t₁) * M
  have hM₁ : 0 ≤ M₁ := mul_nonneg (Real.exp_pos _).le hM
  have hfw₁_cont : Continuous fw₁ :=
    continuous_tsum_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht₁ hM hfw₀ hbd
  have hfw₁_bd : ∀ z', |fw₁ z'| ≤ M₁ :=
    abs_tsum_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ ht₁ hM hfw₀ hbd
  let f₁ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ :=
    fun z' r ↦ ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₁ n z' r
  let f₂ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ :=
    fun z' r ↦ u z' (t₁ + r)
  let M₀ : ℝ := Real.exp (40 * γ * (t₁ + t₂)) * M
  have hf₁_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ f₁ q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) t₂) :=
    continuousOn_tsum_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht₂ hM₁ hfw₁_cont hfw₁_bd
  have hu_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ u q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) (t₁ + t₂)) :=
    continuousOn_tsum_bwWignerResolventTerm Φ hflow ΔP ΔX hγ (add_nonneg ht₁ ht₂) hM hfw₀ hbd
  have hf₂_cont : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ f₂ q.1 q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) t₂) :=
    hu_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn
      fun q hq ↦ ⟨Set.mem_univ _, add_nonneg ht₁ hq.2.1, add_le_add_right hq.2.2 t₁⟩
  have hf₁_bd : ∀ z', ∀ r ∈ Set.Icc (0 : ℝ) t₂, |f₁ z' r| ≤ M₀ := fun z' r hr ↦ by
    refine (abs_tsum_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ hr.1 hM₁ hfw₁_cont hfw₁_bd
      z').trans ?_
    have hexp_eq : Real.exp (40 * γ * r) * M₁ = Real.exp (40 * γ * (t₁ + r)) * M := by
      dsimp only [M₁]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hexp_eq]
    have hle : 40 * γ * (t₁ + r) ≤ 40 * γ * (t₁ + t₂) := by nlinarith [hr.2]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hM
  have hf₂_bd : ∀ z', ∀ r ∈ Set.Icc (0 : ℝ) t₂, |f₂ z' r| ≤ M₀ := fun z' r hr ↦ by
    refine (abs_tsum_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ (add_nonneg ht₁ hr.1) hM
      hfw₀ hbd z').trans ?_
    have hle : 40 * γ * (t₁ + r) ≤ 40 * γ * (t₁ + t₂) := by nlinarith [hr.2]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hM
  have hf₁_sol : ∀ z', ∀ r ∈ Set.Icc (0 : ℝ) t₂,
      f₁ z' r = Real.exp (-γ * r) * fw₁ (bwFlow Φ 0 z'.1 z'.2 r) +
        ∫ r' in (0 : ℝ)..r, γ * Real.exp (-γ * (r - r')) *
          ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
            f₁ (phaseShift1D ΔP (bwFlow Φ r' z'.1 z'.2 r).1 ij₁.1,
                phaseShift1D ΔX (bwFlow Φ r' z'.1 z'.2 r).2 ij₁.2) r' := fun z' r hr ↦
    tsum_bwWignerResolventTerm_solves_fredholm Φ hflow ΔP ΔX hγ hM₁ hfw₁_cont hfw₁_bd z' hr.1
  have hf₂_sol : ∀ z', ∀ r ∈ Set.Icc (0 : ℝ) t₂,
      f₂ z' r = Real.exp (-γ * r) * fw₁ (bwFlow Φ 0 z'.1 z'.2 r) +
        ∫ r' in (0 : ℝ)..r, γ * Real.exp (-γ * (r - r')) *
          ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
            f₂ (phaseShift1D ΔP (bwFlow Φ r' z'.1 z'.2 r).1 ij₁.1,
                phaseShift1D ΔX (bwFlow Φ r' z'.1 z'.2 r).2 ij₁.2) r' := fun z' r hr ↦ by
    have hsol_tot := tsum_bwWignerResolventTerm_solves_fredholm Φ hflow ΔP ΔX hγ hM hfw₀ hbd
      z' (add_nonneg ht₁ hr.1)
    let K : ℝ → ℝ := fun s ↦
      γ * Real.exp (-γ * (t₁ + r - s)) *
        ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
          u (phaseShift1D ΔP (bwFlow Φ s z'.1 z'.2 (t₁ + r)).1 ij₁.1,
             phaseShift1D ΔX (bwFlow Φ s z'.1 z'.2 (t₁ + r)).2 ij₁.2) s
    have hK_int₁ : IntervalIntegrable K volume 0 t₁ := by
      have hsub := intervalIntegrable_damped_stencil_op Φ hflow ΔP ΔX γ (t₁ + t₂) hu_cont z'
        ⟨add_nonneg ht₁ hr.1, add_le_add_right hr.2 t₁⟩
      exact hsub.mono_set (by
        rw [Set.uIcc_of_le ht₁, Set.uIcc_of_le (add_nonneg ht₁ hr.1)]
        exact Set.Icc_subset_Icc_right (le_add_of_nonneg_right hr.1))
    have hK_int₂ : IntervalIntegrable K volume t₁ (t₁ + r) := by
      have hsub := intervalIntegrable_damped_stencil_op Φ hflow ΔP ΔX γ (t₁ + t₂) hu_cont z'
        ⟨add_nonneg ht₁ hr.1, add_le_add_right hr.2 t₁⟩
      exact hsub.mono_set (by
        rw [Set.uIcc_of_le (le_add_of_nonneg_right hr.1), Set.uIcc_of_le (add_nonneg ht₁ hr.1)]
        exact Set.Icc_subset_Icc_left ht₁)
    have hadj : (∫ s in (0 : ℝ)..(t₁ + r), K s) =
        (∫ s in (0 : ℝ)..t₁, K s) + ∫ s in t₁..(t₁ + r), K s :=
      (intervalIntegral.integral_add_adjacent_intervals hK_int₁ hK_int₂).symm
    let w : (Fin 2 → ℝ) × (Fin 2 → ℝ) := bwFlow Φ 0 z'.1 z'.2 r
    have hbw_split : bwFlow Φ t₁ z'.1 z'.2 (t₁ + r) = w := by
      dsimp only [w]
      rw [bwFlow_def, bwFlow_def]
      simpa [zero_add, add_comm] using hauto 0 r t₁ z'
    have hbw_comp : ∀ s : ℝ, bwFlow Φ s z'.1 z'.2 (t₁ + r) = bwFlow Φ s w.1 w.2 t₁ := fun s ↦ by
      rw [bwFlow_def, bwFlow_def, ← hbw_split, bwFlow_def, Φ.flow_trans]
    have hfirst :
        Real.exp (-γ * (t₁ + r)) * fw₀ (bwFlow Φ 0 z'.1 z'.2 (t₁ + r)) +
            ∫ s in (0 : ℝ)..t₁, K s =
          Real.exp (-γ * r) * fw₁ w := by
      have hcongr : ∀ s ∈ uIcc (0 : ℝ) t₁,
          K s = Real.exp (-γ * r) * (γ * Real.exp (-γ * (t₁ - s)) *
            ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
              u (phaseShift1D ΔP (bwFlow Φ s w.1 w.2 t₁).1 ij₁.1,
                 phaseShift1D ΔX (bwFlow Φ s w.1 w.2 t₁).2 ij₁.2) s) := fun s _ ↦ by
        dsimp only [K]
        rw [hbw_comp s]
        have hexp : Real.exp (-γ * (t₁ + r - s)) =
            Real.exp (-γ * r) * Real.exp (-γ * (t₁ - s)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hbw_comp 0,
        show Real.exp (-γ * (t₁ + r)) = Real.exp (-γ * r) * Real.exp (-γ * t₁) by
          rw [← Real.exp_add]; congr 1; ring,
        mul_assoc, ← mul_add, ← tsum_bwWignerResolventTerm_solves_fredholm Φ hflow ΔP ΔX hγ hM
          hfw₀ hbd w ht₁]
    have hsecond :
        (∫ s in t₁..(t₁ + r), K s) =
          ∫ r' in (0 : ℝ)..r, γ * Real.exp (-γ * (r - r')) *
            ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
              f₂ (phaseShift1D ΔP (bwFlow Φ r' z'.1 z'.2 r).1 ij₁.1,
                  phaseShift1D ΔX (bwFlow Φ r' z'.1 z'.2 r).2 ij₁.2) r' := by
      have hshift : (∫ r' in (0 : ℝ)..r, K (t₁ + r')) = ∫ s in t₁..(t₁ + r), K s := by
        rw [intervalIntegral.integral_comp_add_left K t₁, add_zero]
      rw [← hshift]
      refine intervalIntegral.integral_congr fun r' _ ↦ ?_
      dsimp only [K, f₂]
      have hauto_r : bwFlow Φ (t₁ + r') z'.1 z'.2 (t₁ + r) = bwFlow Φ r' z'.1 z'.2 r := by
        rw [bwFlow_def, bwFlow_def]
        simpa [add_comm] using hauto r' r t₁ z'
      rw [hauto_r, show t₁ + r - (t₁ + r') = r - r' by ring]
    rw [show f₂ z' r = ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z' (t₁ + r) from rfl,
      hsol_tot, hadj, ← add_assoc, hfirst, hsecond]
  exact eq_of_solves_damped_fredholm Φ hflow ΔP ΔX hγ fw₁
    hf₁_cont hf₂_cont hf₁_bd hf₂_bd hf₁_sol hf₂_sol z ⟨ht₂, le_rfl⟩

/-- Markovian time-splitting semigroup property specialized to the full 2D linear-field Lorentz
flow `linearLorentzPhaseFlow e m B₀ B₁ E_x E_y` (including `B₁ ≠ 0`). -/
theorem linearLorentzPhaseFlow_tsum_bwWignerResolventTerm_add
    (e m B₀ B₁ E_x E_y ΔP ΔX : ℝ) {γ M t₁ t₂ : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (∑' n : ℕ, bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ
        (fun z' ↦ ∑' k : ℕ, bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
          ΔP ΔX γ fw₀ k z' t₁) n z t₂) =
      ∑' m' : ℕ, bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
        ΔP ΔX γ fw₀ m' z (t₁ + t₂) :=
  tsum_bwWignerResolventTerm_add (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
    (continuous_linearLorentzPhaseFlow_uncurry e m B₀ B₁ E_x E_y)
    (isTimeAutonomousFlow_linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
    ΔP ΔX hγ hM ht₁ ht₂ hfw₀ hbd z

end MarkovianTimeSplitting

/-! ### Non-degenerate normalized Gaussian joint witness on `linearLorentzPhaseFlow` -/

section GaussianNonVacuityWitness

private noncomputable def gaussian1D (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)

private lemma continuous_gaussian1D : Continuous gaussian1D := by
  unfold gaussian1D; fun_prop

private lemma gaussian1D_pos (x : ℝ) : 0 < gaussian1D x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)

private lemma gaussian1D_le (x : ℝ) : |gaussian1D x| ≤ (Real.sqrt Real.pi)⁻¹ := by
  rw [abs_of_pos (gaussian1D_pos x), gaussian1D]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

private lemma integrable_gaussian1D : Integrable gaussian1D volume := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  have h2 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := by
    simpa [neg_one_mul] using h1
  exact h2.const_mul (Real.sqrt Real.pi)⁻¹

private lemma integral_gaussian1D : (∫ x : ℝ, gaussian1D x) = 1 := by
  have hg : (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt Real.pi := by
    simpa [neg_one_mul, div_one] using integral_gaussian 1
  simp_rw [gaussian1D]
  rw [integral_const_mul, hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

private noncomputable def gaussian2D (v : Fin 2 → ℝ) : ℝ :=
  gaussian1D (v 0) * gaussian1D (v 1)

private lemma integrable_gaussian2D : Integrable gaussian2D volume := by
  have hprod : Integrable (fun q : ℝ × ℝ ↦ gaussian1D q.1 * gaussian1D q.2) volume := by
    rw [Measure.volume_eq_prod]
    exact integrable_gaussian1D.mul_prod integrable_gaussian1D
  exact ((volume_preserving_finTwoArrow ℝ).integrable_comp_emb
    (g := fun q : ℝ × ℝ ↦ gaussian1D q.1 * gaussian1D q.2)
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mpr hprod

private lemma integral_gaussian2D : (∫ v : Fin 2 → ℝ, gaussian2D v) = 1 := by
  have heq : (fun v : Fin 2 → ℝ ↦ gaussian2D v) =
      fun v ↦ (fun q : ℝ × ℝ ↦ gaussian1D q.1 * gaussian1D q.2)
        (MeasurableEquiv.finTwoArrow v) := rfl
  rw [heq, (volume_preserving_finTwoArrow ℝ).integral_comp' (g := fun q : ℝ × ℝ ↦
    gaussian1D q.1 * gaussian1D q.2), Measure.volume_eq_prod, integral_prod_mul,
    integral_gaussian1D, mul_one]

/-- Normalized 4D phase-space Gaussian probability density
`P(p, x) = (√π)⁻⁴ exp(-(p_x² + p_y² + x² + y²))`. -/
noncomputable def gaussianNormalizedPhaseDensity (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ((Real.sqrt Real.pi)⁻¹) ^ 4 *
    Real.exp (-(z.1 0 ^ 2 + z.1 1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2))

theorem gaussianNormalizedPhaseDensity_def (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gaussianNormalizedPhaseDensity z =
      ((Real.sqrt Real.pi)⁻¹) ^ 4 *
        Real.exp (-(z.1 0 ^ 2 + z.1 1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2)) := by rfl

private lemma gaussianNormalizedPhaseDensity_eq_prod (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    gaussianNormalizedPhaseDensity z = gaussian2D z.1 * gaussian2D z.2 := by
  rw [gaussianNormalizedPhaseDensity_def, gaussian2D, gaussian2D, gaussian1D, gaussian1D,
    gaussian1D, gaussian1D]
  have hexp :
      Real.exp (-(z.1 0 ^ 2 + z.1 1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2)) =
        Real.exp (-z.1 0 ^ 2) * Real.exp (-z.1 1 ^ 2) *
          Real.exp (-z.2 0 ^ 2) * Real.exp (-z.2 1 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]; ring

/-- Continuity of `gaussianNormalizedPhaseDensity`. -/
theorem continuous_gaussianNormalizedPhaseDensity : Continuous gaussianNormalizedPhaseDensity := by
  unfold gaussianNormalizedPhaseDensity; fun_prop

/-- Strict positivity of `gaussianNormalizedPhaseDensity` everywhere on phase space. -/
theorem gaussianNormalizedPhaseDensity_pos (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    0 < gaussianNormalizedPhaseDensity z := by
  rw [gaussianNormalizedPhaseDensity_def]
  exact mul_pos (pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) 4) (Real.exp_pos _)

/-- Uniform pointwise bound `|gaussianNormalizedPhaseDensity z| ≤ (√π)⁻⁴`. -/
theorem gaussianNormalizedPhaseDensity_le (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    |gaussianNormalizedPhaseDensity z| ≤ ((Real.sqrt Real.pi)⁻¹) ^ 4 := by
  rw [abs_of_pos (gaussianNormalizedPhaseDensity_pos z), gaussianNormalizedPhaseDensity_def]
  have hnonpos : -(z.1 0 ^ 2 + z.1 1 ^ 2 + z.2 0 ^ 2 + z.2 1 ^ 2) ≤ 0 :=
    neg_nonpos.mpr (by positivity)
  exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 4)
    (Real.exp_le_one_iff.mpr hnonpos)

/-- Phase-space `L¹` integrability of `gaussianNormalizedPhaseDensity`. -/
theorem integrable_gaussianNormalizedPhaseDensity :
    Integrable gaussianNormalizedPhaseDensity volume := by
  have heq : gaussianNormalizedPhaseDensity = fun z ↦ gaussian2D z.1 * gaussian2D z.2 :=
    funext gaussianNormalizedPhaseDensity_eq_prod
  rw [heq, Measure.volume_eq_prod]
  exact integrable_gaussian2D.mul_prod integrable_gaussian2D

/-- Exact phase-space probability normalization `∫ z, gaussianNormalizedPhaseDensity z = 1`. -/
theorem integral_gaussianNormalizedPhaseDensity :
    (∫ z, gaussianNormalizedPhaseDensity z) = 1 := by
  have heq : gaussianNormalizedPhaseDensity = fun z ↦ gaussian2D z.1 * gaussian2D z.2 :=
    funext gaussianNormalizedPhaseDensity_eq_prod
  rw [heq, Measure.volume_eq_prod, integral_prod_mul, integral_gaussian2D, mul_one]

/-- **Joint Non-Degenerate Witness on the Full 2D Linear-Field Lorentz System**:
for parameters `e = 1, m = 1, B₀ = 1, B₁ = 1 ≠ 0, E_x = 1, E_y = 1, ΔP = 1, ΔX = 1, ħ = 1`
(so `γ = 1/96 > 0`), horizon `T = 1`, normalized 4D Gaussian initial Wigner density
`P = fw₀ = gaussianNormalizedPhaseDensity`, and unit observable `A ≡ 1`, ALL joint hypotheses
hold simultaneously: positive damping rate `γ > 0`, Liouville volume preservation of
`linearLorentzPhaseFlow`, forward and backward Monte Carlo normalization to `1`, backward–forward
Monte Carlo unbiasedness equivalence across all scattering orders `n : ℕ`, and the Markovian
time-splitting semigroup identity. -/
theorem linearLorentzPhaseFlow_mc_joint_witness :
    let γ := wignerDampingGamma 1 1 1 1 1 1
    let Φ := linearLorentzPhaseFlow 1 1 1 1 1 1
    let P := gaussianNormalizedPhaseDensity
    let A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ := fun _ _ ↦ 1
    0 < γ ∧
      IsVolumePreservingFlow Φ ∧
      (∀ z, 0 < P z) ∧
      (∫ z, P z) = 1 ∧
      (∑' n : ℕ, ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          ∫ p in Set.univ ×ˢ fwSimplex n 0 1, forwardMCDensity n γ 1 P p.1 ij) = 1 ∧
      (∀ n : ℕ,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          ∫ p in Set.univ ×ˢ bwSimplex n 0 1, backwardMCDensity n P 1 p.1 p.2 ij = 1) ∧
      (∀ n : ℕ,
        (∫ p in Set.univ ×ˢ bwSimplex n 0 1,
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            backwardMCDensity n P 1 p.1 p.2 ij *
              concreteBackwardMCEstimator Φ 1 1 n γ 1 A P P p.1 p.2 ij) =
          ∫ p in Set.univ ×ˢ fwSimplex n 0 1,
            ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              forwardMCDensity n γ 1 P p.1 ij *
                concreteForwardMCEstimator Φ 1 1 n 1 A P P p.1 p.2 ij) ∧
      (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ → ∀ z,
        (∑' n : ℕ, bwWignerResolventTerm Φ 1 1 γ
            (fun z' ↦ ∑' k : ℕ, bwWignerResolventTerm Φ 1 1 γ P k z' t₁) n z t₂) =
          ∑' m' : ℕ, bwWignerResolventTerm Φ 1 1 γ P m' z (t₁ + t₂)) := by
  intro γ Φ P A
  have hγ : 0 < γ := by dsimp only [γ]; rw [wignerDampingGamma_def]; norm_num
  have hΦ : IsVolumePreservingFlow Φ := isVolumePreservingFlow_linearLorentzPhaseFlow 1 1 1 1 1 1
  have hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2) :=
    continuous_linearLorentzPhaseFlow_uncurry 1 1 1 1 1 1
  have hP_pos : ∀ z, 0 < P z := gaussianNormalizedPhaseDensity_pos
  have hP_ne : ∀ᵐ z ∂volume, P z ≠ 0 := Filter.Eventually.of_forall fun z ↦ (hP_pos z).ne'
  have hP_int : Integrable P volume := integrable_gaussianNormalizedPhaseDensity
  have hP_one : ∫ z, P z = 1 := integral_gaussianNormalizedPhaseDensity
  have hP_cont : Continuous P := continuous_gaussianNormalizedPhaseDensity
  have hP_bd : ∀ z, |P z| ≤ ((Real.sqrt Real.pi)⁻¹) ^ 4 := gaussianNormalizedPhaseDensity_le
  have hM : 0 ≤ ((Real.sqrt Real.pi)⁻¹) ^ 4 :=
    pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) 4
  refine ⟨hγ, hΦ, hP_pos, hP_one, ?_, ?_, ?_, ?_⟩
  · exact tsum_sum_integral_fwSimplex_forwardMCDensity γ zero_le_one hP_one
  · intro n
    exact sum_integral_bwSimplex_backwardMCDensity n hP_one zero_lt_one
  · intro n
    exact integral_backwardMCDensity_mul_concrete_eq_forward hflow hΦ 1 1 γ zero_lt_one
      continuous_const hP_cont hP_int (C := 1) (fun _ ↦ by norm_num) hP_ne n
  · intro t₁ t₂ ht₁ ht₂ z
    exact linearLorentzPhaseFlow_tsum_bwWignerResolventTerm_add 1 1 1 1 1 1 1 1
      hγ.le hM ht₁ ht₂ hP_cont hP_bd z

end GaussianNonVacuityWitness

end Papers.arxiv_2310_08376
