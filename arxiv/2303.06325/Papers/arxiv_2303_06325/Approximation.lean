module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksis Vuoksenmaa, "Dynamics of the
   infinite discrete nonlinear Schr\"odinger equation", arXiv:2303.06325 (v1),
   https://arxiv.org/abs/2303.06325v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2303_06325.Defs
public import Papers.arxiv_2303_06325.Existence
public import Papers.arxiv_2303_06325.EquilibriumMeasures

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2303_06325.FiniteSystem
import Papers.arxiv_2303_06325.LocalParticleDensity
import Papers.arxiv_2303_06325.Uniqueness

/-!
# Finite-Box Approximation, Global Flow Semigroup, and Main Well-Posedness Theorem

Uniform-on-compacts approximation of infinite-lattice discrete nonlinear Schrödinger (DNLS)
trajectories starting in `X_{1/2 - c}` (`c > 0`) by finite periodic box evolutions (`Lemma 6.3`,
`Lemma 6.1`, `Remark 6.2`), construction of the global forward semigroup `dnlsFlow`, the main
deterministic well-posedness and approximation theorem (`Theorem 2.6`), and the combined
random-data well-posedness corollary (`Theorem 2.6` + `Theorem 7.3`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_06325.trajStepDiff`, `Papers.arxiv_2303_06325.ballStepDiff`,
  `Papers.arxiv_2303_06325.truncDeviation` — consecutive finite-box discrepancies
  `Δ_x^L(t)` and `Δ̄_k^L(t)`, and initial deviation `d^L(t)`.
* `Papers.arxiv_2303_06325.uniform_cauchy_condition` — `Lemma 6.3`: exponential decay
  `Δ̄_k^L(t) < A^{-L}` for `L ≥ L_k` and `t ∈ [0, T]` when `ψ₀ ∈ X_{1/2 - c}` (`c > 0`).
* `Papers.arxiv_2303_06325.approximation_of_limit`,
  `Papers.arxiv_2303_06325.tendsto_finiteTruncTrajectory` — `Lemma 6.1` and `Remark 6.2`:
  uniform convergence on `[0, T] × Λ_k` and pointwise convergence everywhere on `[0, ∞) × ℤ^d`.
* `Papers.arxiv_2303_06325.dnlsFlow`, `Papers.arxiv_2303_06325.dnlsFlow_zero`,
  `Papers.arxiv_2303_06325.dnlsFlow_add`,
  `Papers.arxiv_2303_06325.existence_uniqueness_approximation` — `Theorem 2.6`: canonical
  forward semigroup `(φ_t)_{t ≥ 0}` on `X_{1/2 - c}` yielding the unique global DNLS solution
  uniformly approximated on compact space-time regions by finite periodic truncations.
* `Papers.arxiv_2303_06325.almost_sure_existence_uniqueness_approximation` — combined
  random-data well-posedness and finite-box approximation for Gaussian, microcanonical, and grand
  canonical Gibbs initial measures.

## Source correspondence

* `arXiv:2303.06325v1`, Section 2 (`sec:setup-and-problem-statement`), lines 349–355:
  `Theorem 2.6` (`thm:existence-uniqueness-approximation`).
* `arXiv:2303.06325v1`, Section 6 (`sec:approximation-of-dynamics`), lines 767–894:
  quantities `Δ_x^L(t)`, `Δ̄_k^L(t)`, `d^L(t)` (`L802–807`), `Lemma 6.3`
  (`lemma:uniform-cauchy-condition`), `Lemma 6.1` (`lemma:approximation`), and `Remark 6.2`.

## Formalization Notes

* `dynamics-of-DNLS-arxiv-v1.tex:847–875`: the proof of `Lemma 6.3` assumes interaction range
  `ℓ = 1` "for the sake of simplicity" (`L847`) and writes `(k + i)^{1 - 2c}` without the
  dimensional constant `√d`; here `Lemma 6.3` is proved for all finite ranges `ℓ ≥ 1` and all
  dimensions `d ≥ 1` with step size `ℓ` and explicit `(1 + √d * (k + ℓ))^{max (1 - 2c) 0}`
  growth factors.
-/

public section

open scoped BigOperators ComplexConjugate Interval Topology
open Complex Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2303_06325

/-! ### Consecutive step discrepancies `Δ_x^L(t)`, `Δ̄_k^L(t)`, and deviation `d^L(t)` -/

/-- Site-wise supremum-in-time discrepancy
`Δ_x^L(t) = sup_{s ∈ [0, t]} |ψ_s^{L+1}(x) - ψ_s^L(x)|` between consecutive finite-box periodic
trajectories (`L803`). Returns `0` for `t < 0`. -/
noncomputable def trajStepDiff {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) (x : Fin d → ℤ) : ℝ :=
  sSup ((fun s : ℝ ↦
    ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x -
      finiteTruncTrajectory α lam ψ₀ L s x‖) '' Icc 0 t)

theorem trajStepDiff_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) (x : Fin d → ℤ) :
    trajStepDiff α lam ψ₀ L t x =
      sSup ((fun s : ℝ ↦
        ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x -
          finiteTruncTrajectory α lam ψ₀ L s x‖) '' Icc 0 t) := by rfl

/-- Box supremum `Δ̄_k^L(t) = sup_{x ∈ Λ_k} Δ_x^L(t)` of consecutive finite-box discrepancies
over `Λ_k = {x ∈ ℤ^d : |x|_∞ ≤ k}` (`L804`). -/
noncomputable def ballStepDiff (d : ℕ) (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (k L : ℕ) (t : ℝ) : ℝ :=
  (latticeBall d 0 k).sup' (latticeBall_nonempty 0 k) fun x ↦
    trajStepDiff α lam ψ₀ L t x

theorem ballStepDiff_def (d : ℕ) (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (k L : ℕ) (t : ℝ) :
    ballStepDiff d α lam ψ₀ k L t =
      (latticeBall d 0 k).sup' (latticeBall_nonempty 0 k) fun x ↦
        trajStepDiff α lam ψ₀ L t x := by rfl

/-- Maximum deviation `d^L(t) = sup_{s ∈ [0, t]} sup_{x ∈ Λ_L} |ψ_s^L(x) - ψ_0^L(x)|` of the
`L`-periodic trajectory from its initial datum (`L806`). -/
noncomputable def truncDeviation (d : ℕ) (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦
    (latticeBall d 0 L).sup' (latticeBall_nonempty 0 L) fun x ↦
      ‖finiteTruncTrajectory α lam ψ₀ L s x -
        finiteTruncTrajectory α lam ψ₀ L 0 x‖) '' Icc 0 t)

theorem truncDeviation_def (d : ℕ) (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) :
    truncDeviation d α lam ψ₀ L t =
      sSup ((fun s : ℝ ↦
        (latticeBall d 0 L).sup' (latticeBall_nonempty 0 L) fun x ↦
          ‖finiteTruncTrajectory α lam ψ₀ L s x -
            finiteTruncTrajectory α lam ψ₀ L 0 x‖) '' Icc 0 t) := by rfl

private lemma finiteTruncTrajectory_continuousOn' {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (x : Fin d → ℤ) :
    ContinuousOn (fun t ↦ finiteTruncTrajectory α lam ψ₀ L t x) (Ici 0) := by
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  rcases (isFiniteSolution_iff α lam L (truncPeriodic d L ψ₀) _).mp hsol with ⟨_, hc1, _⟩
  have hpi : ContinuousOn (fun t ↦ finiteFlow α lam L (truncPeriodic d L ψ₀) t (torusProj L x))
      (Ici 0) := by
    convert continuousOn_pi.mp hc1.continuousOn (torusProj L x)
  simpa only [finiteTruncTrajectory_apply] using hpi

private lemma continuousOn_finset_sup'' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (J : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) J) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ f i t)) J := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have ha := hf a (Finset.mem_insert_self a s)
      have hs' := ih hs_ne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun t ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i t)) =
          fun t ↦ max (f a t) (s.sup' hs_ne (fun i ↦ f i t)) := by
        ext t; rw [Finset.sup'_insert]
      rw [heq]
      exact (continuous_fst.max continuous_snd).comp_continuousOn (ha.prodMk hs')

private lemma continuousOn_sSup_Icc_of_continuousOn {f : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun t ↦ sSup (f '' Icc 0 t)) (Icc 0 T) := by
  let g : ℝ → ℝ := fun t ↦ sSup (f '' Icc 0 t)
  have hbdd : ∀ t ∈ Icc 0 T, BddAbove (f '' Icc 0 t) := fun t ht ↦
    (isCompact_Icc.image_of_continuousOn (hf.mono (Icc_subset_Icc_right ht.2))).bddAbove
  have hne : ∀ t ∈ Icc 0 T, (f '' Icc 0 t).Nonempty := fun t ht ↦ ⟨f 0, 0, ⟨le_rfl, ht.1⟩, rfl⟩
  have hmono : MonotoneOn g (Icc 0 T) := fun t₁ ht₁ t₂ ht₂ h12 ↦
    csSup_le_csSup (hbdd t₂ ht₂) (hne t₁ ht₁) (image_mono (Icc_subset_Icc_right h12))
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hstep : ∀ {a b : ℝ}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → dist a b < δ →
      g b - g a ≤ ε / 2 := by
    intro a b ha hb hab hdist_ab
    have hba_lt : b - a < δ := by
      rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hdist_ab
    have hbd_b : g b ≤ g a + ε / 2 := by
      refine csSup_le (hne b hb) ?_
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsa : s ≤ a
      · have hle : f s ≤ g a := le_csSup (hbdd a ha) ⟨s, ⟨hs.1, hsa⟩, rfl⟩
        linarith
      · have has : a < s := lt_of_not_ge hsa
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hb.2⟩
        have hs_dist : dist s a < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr has)]
          linarith [hs.2]
        have hdiff := hδ_uc s hsT a ha hs_dist
        rw [Real.dist_eq] at hdiff
        have hfa : f a ≤ g a := le_csSup (hbdd a ha) ⟨a, ⟨ha.1, le_rfl⟩, rfl⟩
        linarith [(abs_lt.mp hdiff).2]
    linarith
  rw [Real.dist_eq]
  rcases le_total t t₀ with hle | hle
  · have hsub := hstep ht ht₀ hle hdist
    have hg_le : g t ≤ g t₀ := hmono ht ht₀ hle
    rw [abs_of_nonpos (sub_nonpos.mpr hg_le)]
    linarith
  · have hsub := hstep ht₀ ht hle (by simpa [dist_comm] using hdist)
    have hg_le : g t₀ ≤ g t := hmono ht₀ ht hle
    rw [abs_of_nonneg (sub_nonneg.mpr hg_le)]
    linarith

private lemma continuousOn_Ici_of_Icc' {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (h : ∀ T : ℕ, ContinuousOn f (Icc 0 (T : ℝ))) : ContinuousOn f (Ici 0) := by
  intro t ht
  obtain ⟨T : ℕ, hT⟩ := exists_nat_gt t
  have hnhds : Icc 0 (T : ℝ) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (T : ℝ), isOpen_Iio, hT, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact (h T t ⟨ht, hT.le⟩).mono_of_mem_nhdsWithin hnhds

theorem trajStepDiff_nonneg {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) (x : Fin d → ℤ) :
    0 ≤ trajStepDiff α lam ψ₀ L t x := by
  rw [trajStepDiff_def]
  exact Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_nonneg _

theorem ballStepDiff_nonneg {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (k L : ℕ) (t : ℝ) :
    0 ≤ ballStepDiff d α lam ψ₀ k L t := by
  rw [ballStepDiff_def]
  exact (trajStepDiff_nonneg α lam ψ₀ L t 0).trans
    (Finset.le_sup' (fun x ↦ trajStepDiff α lam ψ₀ L t x) (self_mem_latticeBall 0 k))

theorem norm_finiteTruncTrajectory_succ_sub_le_trajStepDiff {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ)
    {s t : ℝ} (hs : s ∈ Icc 0 t) (x : Fin d → ℤ) :
    ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x - finiteTruncTrajectory α lam ψ₀ L s x‖ ≤
      trajStepDiff α lam ψ₀ L t x := by
  rw [trajStepDiff_def]
  have hcont : ContinuousOn (fun r : ℝ ↦
      ‖finiteTruncTrajectory α lam ψ₀ (L + 1) r x -
        finiteTruncTrajectory α lam ψ₀ L r x‖) (Icc 0 t) :=
    (((finiteTruncTrajectory_continuousOn' hα_even lam ψ₀ (L + 1) x).sub
      (finiteTruncTrajectory_continuousOn' hα_even lam ψ₀ L x)).norm).mono Icc_subset_Ici_self
  exact le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove ⟨s, hs, rfl⟩

theorem norm_finiteTruncTrajectory_succ_sub_le_ballStepDiff {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) (k L : ℕ)
    {s t : ℝ} (hs : s ∈ Icc 0 t) {x : Fin d → ℤ} (hx : x ∈ latticeBall d 0 k) :
    ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x - finiteTruncTrajectory α lam ψ₀ L s x‖ ≤
      ballStepDiff d α lam ψ₀ k L t :=
  (norm_finiteTruncTrajectory_succ_sub_le_trajStepDiff hα_even lam ψ₀ L hs x).trans
    (Finset.le_sup' (fun y ↦ trajStepDiff α lam ψ₀ L t y) hx)

theorem trajStepDiff_le {d : ℕ} {α : (Fin d → ℤ) → ℝ} (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) {t B : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ)
    (hB : ∀ s ∈ Icc 0 t,
      ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x - finiteTruncTrajectory α lam ψ₀ L s x‖ ≤ B) :
    trajStepDiff α lam ψ₀ L t x ≤ B := by
  rw [trajStepDiff_def]
  exact csSup_le ⟨_, 0, ⟨le_rfl, ht⟩, rfl⟩ fun _ ⟨s, hs, heq⟩ ↦ heq ▸ hB s hs

theorem ballStepDiff_continuousOn {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) (k L : ℕ) :
    ContinuousOn (ballStepDiff d α lam ψ₀ k L) (Ici 0) := by
  refine continuousOn_Ici_of_Icc' fun T ↦ ?_
  change ContinuousOn (fun t ↦ (latticeBall d 0 k).sup' (latticeBall_nonempty 0 k) fun x ↦
    trajStepDiff α lam ψ₀ L t x) (Icc 0 (T : ℝ))
  refine continuousOn_finset_sup'' (latticeBall d 0 k) (latticeBall_nonempty 0 k) _ (Icc 0 T)
    fun x _ ↦ ?_
  have hcont : ContinuousOn (fun s : ℝ ↦
      ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x -
        finiteTruncTrajectory α lam ψ₀ L s x‖) (Icc 0 (T : ℝ)) :=
    (((finiteTruncTrajectory_continuousOn' hα_even lam ψ₀ (L + 1) x).sub
      (finiteTruncTrajectory_continuousOn' hα_even lam ψ₀ L x)).norm).mono Icc_subset_Ici_self
  simpa only [trajStepDiff_def] using continuousOn_sSup_Icc_of_continuousOn hcont

theorem truncDeviation_nonneg {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (t : ℝ) :
    0 ≤ truncDeviation d α lam ψ₀ L t := by
  rw [truncDeviation_def]
  refine Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ ?_
  exact (norm_nonneg _).trans
    (Finset.le_sup' (fun x ↦ ‖finiteTruncTrajectory α lam ψ₀ L s x -
      finiteTruncTrajectory α lam ψ₀ L 0 x‖) (self_mem_latticeBall 0 L))

theorem truncDeviation_le_of_mem_expSpace {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ expSpace d q) (L : ℕ) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ M : ℝ, 0 ≤ M ∧ truncDeviation d α lam ψ₀ L t ≤ M * t := by
  let BL : ℝ := expTrajectoryBound d ℓ α q ψ₀ T * Real.exp (q * (L : ℝ))
  let M : ℝ := ((2 * L + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * BL + |lam| * BL ^ 3
  have hBL_nn : 0 ≤ BL := mul_nonneg (expTrajectoryBound_nonneg hψ₀ T) (Real.exp_pos _).le
  have hM_nn : 0 ≤ M := by
    have := hoppingSupNorm_nonneg ℓ α
    positivity
  refine ⟨M, hM_nn, ?_⟩
  rw [truncDeviation_def]
  refine csSup_le ⟨_, 0, ⟨le_rfl, ht.1⟩, rfl⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hdiff : finiteTruncTrajectory α lam ψ₀ L s x - finiteTruncTrajectory α lam ψ₀ L 0 x =
      ∫ r in (0 : ℝ)..s,
        (-I * finiteDnlsRHS α lam L
          (finiteFlow α lam L (truncPeriodic d L ψ₀) r) (torusProj L x)) := by
    rw [finiteTruncTrajectory_apply, finiteTruncTrajectory_apply,
      hsol.duhamel_first_order s hs.1 (torusProj L x), finiteFlow_zero, add_sub_cancel_left]
  have hpt : ∀ r ∈ Ι (0 : ℝ) s,
      ‖-I * finiteDnlsRHS α lam L
          (finiteFlow α lam L (truncPeriodic d L ψ₀) r) (torusProj L x)‖ ≤ M := by
    intro r hr
    have hr' : r ∈ Icc 0 s := by
      have := Set.uIoc_subset_uIcc hr
      rwa [Set.uIcc_of_le hs.1] at this
    have hrT : r ∈ Icc 0 T := ⟨hr'.1, hr'.2.trans hsT.2⟩
    have hsite_bd : ∀ y : PeriodicBox d L,
        ‖finiteFlow α lam L (truncPeriodic d L ψ₀) r y‖ ≤ BL := fun y ↦ by
      have h1 := norm_finiteTruncTrajectory_le hα_even hα_range hℓ lam hq hψ₀ L hrT
        (torusEmbed y)
      rw [finiteTruncTrajectory_apply, torusProj_torusEmbed] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (expTrajectoryBound_nonneg hψ₀ T))
      have hyL : (latticeInfNorm (torusEmbed y) : ℝ) ≤ (L : ℝ) := by
        rw [← torusInfNorm_def]
        exact_mod_cast torusInfNorm_le d L y
      exact mul_le_mul_of_nonneg_left hyL hq.1.le
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, finiteDnlsRHS_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ y : PeriodicBox d L,
              (periodicHopping α L (torusProj L x - y) : ℂ) *
                finiteFlow α lam L (truncPeriodic d L ψ₀) r y‖
          ≤ ∑ y : PeriodicBox d L,
              ‖(periodicHopping α L (torusProj L x - y) : ℂ) *
                finiteFlow α lam L (truncPeriodic d L ψ₀) r y‖ := norm_sum_le _ _
        _ ≤ ∑ _y : PeriodicBox d L, hoppingSupNorm ℓ α * BL := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, periodicHopping_apply]
            exact mul_le_mul (abs_apply_le_hoppingSupNorm hα_range _) (hsite_bd y)
              (norm_nonneg _) (hoppingSupNorm_nonneg ℓ α)
        _ = ((2 * L + 1) ^ d : ℝ) * hoppingSupNorm ℓ α * BL := by
            rw [Finset.sum_const, Finset.card_univ, card_periodicBox, nsmul_eq_mul]
            push_cast; ring
    · calc ‖(lam : ℂ) * (‖finiteFlow α lam L (truncPeriodic d L ψ₀) r (torusProj L x)‖ ^ 2 : ℝ) *
              finiteFlow α lam L (truncPeriodic d L ψ₀) r (torusProj L x)‖
          = |lam| * ‖finiteFlow α lam L (truncPeriodic d L ψ₀) r (torusProj L x)‖ ^ 3 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_of_nonneg (sq_nonneg _)]; ring
        _ ≤ |lam| * BL ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsite_bd _) 3)
              (abs_nonneg _)
  have hint_bd : ‖finiteTruncTrajectory α lam ψ₀ L s x - finiteTruncTrajectory α lam ψ₀ L 0 x‖ ≤
      M * |s - 0| := by
    rw [hdiff]
    exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hs.1] at hint_bd
  exact hint_bd.trans (mul_le_mul_of_nonneg_left hs.2 hM_nn)

/-! ### Duhamel recursion and iterated factorial decay (`Lemma 6.3`) -/

private lemma finiteTruncTrajectory_duhamel' {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) {L : ℕ} {x : Fin d → ℤ} (hL : latticeInfNorm x + ℓ ≤ L)
    {t : ℝ} (ht : 0 ≤ t) :
    finiteTruncTrajectory α lam ψ₀ L t x =
      ψ₀ x + ∫ s in (0 : ℝ)..t, (-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L s) x) := by
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  have h0 : truncPeriodic d L ψ₀ (torusProj L x) = ψ₀ x := by
    simpa using embedPeriodic_truncPeriodic_of_le ψ₀ ((Nat.le_add_right _ _).trans hL)
  rw [finiteTruncTrajectory_apply, hsol.duhamel_first_order t ht (torusProj L x), h0]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [finiteDnlsRHS_eq_dnlsRHS_embedPeriodic hα_range lam _ hL, finiteTruncTrajectory_def]

private lemma continuousOn_dnlsRHS_finiteTrunc {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (L : ℕ) (x : Fin d → ℤ) :
    ContinuousOn (fun s ↦ -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L s) x) (Ici 0) := by
  have heq : (fun s ↦ -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L s) x) = fun s ↦
      -I * ((∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * finiteTruncTrajectory α lam ψ₀ L s y) +
        (lam : ℂ) * (‖finiteTruncTrajectory α lam ψ₀ L s x‖ ^ 2 : ℝ) *
          finiteTruncTrajectory α lam ψ₀ L s x) := by
    ext s; rw [dnlsRHS_eq_sum hα_range]
  rw [heq]
  have hcont : ∀ y, ContinuousOn (fun s ↦ finiteTruncTrajectory α lam ψ₀ L s y) (Ici 0) :=
    finiteTruncTrajectory_continuousOn' hα_even lam ψ₀ L
  have hlin : ContinuousOn (fun s ↦ ∑ y ∈ latticeBall d x ℓ,
      (α (x - y) : ℂ) * finiteTruncTrajectory α lam ψ₀ L s y) (Ici 0) :=
    continuousOn_finsetSum (latticeBall d x ℓ) fun y _ ↦ continuousOn_const.mul (hcont y)
  have hnorm : ContinuousOn (fun s ↦ ((‖finiteTruncTrajectory α lam ψ₀ L s x‖ ^ 2 : ℝ) : ℂ))
      (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn ((hcont x).norm.pow 2)
  exact continuousOn_const.mul (hlin.add ((continuousOn_const.mul hnorm).mul (hcont x)))

private lemma norm_sq_mul_sub_sq_mul_le' {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤ 3 * R ^ 2 * ‖a - b‖ := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b := by
    rw [Complex.ofReal_sub]; ring
  have hdiff : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * R * ‖a - b‖ := by
    calc |‖a‖ ^ 2 - ‖b‖ ^ 2|
        = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
          rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
      _ ≤ ‖a - b‖ * (R + R) := mul_le_mul (abs_norm_sub_norm_le a b) (add_le_add ha hb)
            (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg _)
      _ = 2 * R * ‖a - b‖ := by ring
  rw [hid]
  calc ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖
      ≤ ‖((‖a‖ ^ 2 : ℝ) : ℂ) * (a - b)‖ + ‖((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * b‖ :=
        norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖b‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a‖)]
    _ ≤ R ^ 2 * ‖a - b‖ + (2 * R * ‖a - b‖) * R := by gcongr
    _ = 3 * R ^ 2 * ‖a - b‖ := by ring

private lemma norm_finiteTruncTrajectory_powerLaw_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {p : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d p)
    {T : ℝ} (L : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {x : Fin d → ℤ} (hx : latticeInfNorm x ≤ L) :
    let M : ℝ := powerLawPropConst d ℓ p *
      Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * T) * powerLawNorm d p ψ₀
    ‖finiteTruncTrajectory α lam ψ₀ L t x‖ ≤ M * japaneseBracket x ^ p := by
  intro M
  have hsol := isFiniteSolution_finiteFlow hα_even lam L (truncPeriodic d L ψ₀)
  have htorus := powerLaw_torus_bound hα_even hα_range hℓ hsol hψ₀ ht.1 (torusProj L x)
  rw [torusEmbed_torusProj_of_le hx, ← finiteTruncTrajectory_apply] at htorus
  have hrate : 0 ≤ localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) :=
    localGrowthRate_nonneg (by positivity)
  have hexp : Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) ≤
      Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate)
  have hnorm_nn : 0 ≤ powerLawNorm d p ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le)
      (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀)
  have hM_bound : ‖finiteTruncTrajectory α lam ψ₀ L t x‖ * powerLawWeight d p x ≤ M :=
    htorus.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (powerLawPropConst_nonneg d ℓ p)) hnorm_nn)
  rw [powerLawWeight_apply, Real.rpow_neg (japaneseBracket_pos x).le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (japaneseBracket_pos x) p)] at hM_bound
  exact hM_bound

private lemma powerLawNorm_nonneg_of_mem {d : ℕ} {p : ℝ} {ψ : (Fin d → ℤ) → ℂ}
    (hψ : ψ ∈ powerLawSpace d p) : 0 ≤ powerLawNorm d p ψ := by
  rw [powerLawNorm_def]
  exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d p u).le)
    (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ)

private lemma ballStepDiff_duhamel_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {c : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c))
    {T : ℝ} {k L : ℕ} (hkL : k + ℓ ≤ L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let M : ℝ := powerLawPropConst d ℓ (1 / 2 - c) *
      Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * T) * powerLawNorm d (1 / 2 - c) ψ₀
    let C : ℝ := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α + 3 * |lam| * M ^ 2
    let γ : ℝ := max (1 - 2 * c) 0
    ballStepDiff d α lam ψ₀ k L t ≤
      C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
        ∫ s in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L s := by
  intro M C γ
  have hM_nn : 0 ≤ M := mul_nonneg
    (mul_nonneg (powerLawPropConst_nonneg d ℓ _) (Real.exp_pos _).le)
    (powerLawNorm_nonneg_of_mem hψ₀)
  have hγ_nn : 0 ≤ γ := le_max_right _ _
  have hC_nn : 0 ≤ C := by
    have hsup := hoppingSupNorm_nonneg ℓ α
    positivity
  have hK_ge1 : (1 : ℝ) ≤ 1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ) := by
    have : 0 ≤ Real.sqrt d * ((k + ℓ : ℕ) : ℝ) := by positivity
    linarith
  have hKγ_ge1 : (1 : ℝ) ≤ (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ :=
    Real.one_le_rpow hK_ge1 hγ_nn
  have hball_int : IntervalIntegrable (ballStepDiff d α lam ψ₀ (k + ℓ) L) volume 0 t :=
    ((ballStepDiff_continuousOn hα_even lam ψ₀ (k + ℓ) L).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
  have hball_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ballStepDiff_nonneg α lam ψ₀ (k + ℓ) L s
  rw [ballStepDiff_def]
  refine Finset.sup'_le _ _ fun x hx ↦ ?_
  have hx_norm : latticeInfNorm x ≤ k := by
    simpa [zero_sub, latticeInfNorm_neg] using mem_latticeBall_iff.mp hx
  have hxL : latticeInfNorm x + ℓ ≤ L := (Nat.add_le_add_right hx_norm ℓ).trans hkL
  have hxL1 : latticeInfNorm x + ℓ ≤ L + 1 := hxL.trans (Nat.le_succ L)
  have hx_le_L : latticeInfNorm x ≤ L := (Nat.le_add_right _ _).trans hxL
  have hx_le_L1 : latticeInfNorm x ≤ L + 1 := hx_le_L.trans (Nat.le_succ L)
  refine trajStepDiff_le lam ψ₀ L ht.1 x fun s hs ↦ ?_
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hduhL := finiteTruncTrajectory_duhamel' hα_even hα_range lam ψ₀ hxL hs.1
  have hduhL1 := finiteTruncTrajectory_duhamel' hα_even hα_range lam ψ₀ hxL1 hs.1
  have hcontL := (continuousOn_dnlsRHS_finiteTrunc hα_even hα_range lam ψ₀ L x).mono
    (Icc_subset_Ici_self (a := s) (b := 0))
  have hcontL1 := (continuousOn_dnlsRHS_finiteTrunc hα_even hα_range lam ψ₀ (L + 1) x).mono
    (Icc_subset_Ici_self (a := s) (b := 0))
  have hsub_int : finiteTruncTrajectory α lam ψ₀ (L + 1) s x -
      finiteTruncTrajectory α lam ψ₀ L s x =
      ∫ r in (0 : ℝ)..s,
        (-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ (L + 1) r) x -
          -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L r) x) := by
    rw [hduhL1, hduhL, add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub (hcontL1.intervalIntegrable_of_Icc hs.1)
      (hcontL.intervalIntegrable_of_Icc hs.1)).symm
  have hdiff_cont : ContinuousOn (fun r ↦
      ‖-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ (L + 1) r) x -
        -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L r) x‖) (Icc 0 s) :=
    (hcontL1.sub hcontL).norm
  have hscale_cont : ContinuousOn (fun r ↦
      C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
        ballStepDiff d α lam ψ₀ (k + ℓ) L r) (Icc 0 s) :=
    continuousOn_const.mul
      ((ballStepDiff_continuousOn hα_even lam ψ₀ (k + ℓ) L).mono Icc_subset_Ici_self)
  have hpt_bound : ∀ r ∈ Icc 0 s,
      ‖-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ (L + 1) r) x -
        -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L r) x‖ ≤
      C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
        ballStepDiff d α lam ψ₀ (k + ℓ) L r := by
    intro r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hsT.2⟩
    have hr_self : r ∈ Icc 0 r := ⟨hr.1, le_rfl⟩
    set ψ₁ := finiteTruncTrajectory α lam ψ₀ (L + 1) r
    set ψ₂ := finiteTruncTrajectory α lam ψ₀ L r
    set δ := ballStepDiff d α lam ψ₀ (k + ℓ) L r
    have hδ_nn : 0 ≤ δ := ballStepDiff_nonneg α lam ψ₀ (k + ℓ) L r
    have hmem_ball : ∀ y ∈ latticeBall d x ℓ, y ∈ latticeBall d 0 (k + ℓ) := by
      intro y hy
      rw [mem_latticeBall_iff, zero_sub, latticeInfNorm_neg]
      rw [mem_latticeBall_iff] at hy
      have htri := latticeInfNorm_add_le x (y - x)
      rw [show x + (y - x) = y by abel, latticeInfNorm_sub_comm] at htri
      exact htri.trans (Nat.add_le_add hx_norm hy)
    have hdiff_ball : ∀ y ∈ latticeBall d x ℓ, ‖ψ₁ y - ψ₂ y‖ ≤ δ := fun y hy ↦
      norm_finiteTruncTrajectory_succ_sub_le_ballStepDiff hα_even lam ψ₀ (k + ℓ) L hr_self
        (hmem_ball y hy)
    have hdiff_x : ‖ψ₁ x - ψ₂ x‖ ≤ δ := hdiff_ball x (self_mem_latticeBall x ℓ)
    have hlin_bd : ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)‖ ≤
        (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * δ := by
      calc ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)‖
          ≤ ∑ y ∈ latticeBall d x ℓ, ‖(α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)‖ := norm_sum_le _ _
        _ ≤ ∑ _y ∈ latticeBall d x ℓ, hoppingSupNorm ℓ α * δ := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (abs_apply_le_hoppingSupNorm hα_range (x - y)) (hdiff_ball y hy)
              (norm_nonneg _) (hoppingSupNorm_nonneg ℓ α)
        _ = (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * δ := by
            simp [card_latticeBall, mul_assoc]
    have hx_bd1 : ‖ψ₁ x‖ ≤ M * japaneseBracket x ^ (1 / 2 - c) :=
      norm_finiteTruncTrajectory_powerLaw_le hα_even hα_range hℓ lam hψ₀ (L + 1) hrT hx_le_L1
    have hx_bd2 : ‖ψ₂ x‖ ≤ M * japaneseBracket x ^ (1 / 2 - c) :=
      norm_finiteTruncTrajectory_powerLaw_le hα_even hα_range hℓ lam hψ₀ L hrT hx_le_L
    have hnl_bd : ‖(lam : ℂ) * (‖ψ₁ x‖ ^ 2 : ℝ) * ψ₁ x -
        (lam : ℂ) * (‖ψ₂ x‖ ^ 2 : ℝ) * ψ₂ x‖ ≤
        3 * |lam| * M ^ 2 * japaneseBracket x ^ (1 - 2 * c) * δ := by
      have hid : (lam : ℂ) * (‖ψ₁ x‖ ^ 2 : ℝ) * ψ₁ x - (lam : ℂ) * (‖ψ₂ x‖ ^ 2 : ℝ) * ψ₂ x =
          (lam : ℂ) * (((‖ψ₁ x‖ ^ 2 : ℝ) : ℂ) * ψ₁ x - ((‖ψ₂ x‖ ^ 2 : ℝ) : ℂ) * ψ₂ x) := by ring
      rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hc := norm_sq_mul_sub_sq_mul_le' hx_bd1 hx_bd2
      have hRsq : (M * japaneseBracket x ^ (1 / 2 - c)) ^ 2 =
          M ^ 2 * japaneseBracket x ^ (1 - 2 * c) := by
        rw [mul_pow, ← Real.rpow_natCast (japaneseBracket x ^ (1 / 2 - c)) 2,
          ← Real.rpow_mul (japaneseBracket_pos x).le]
        congr 2; ring
      rw [hRsq] at hc
      calc |lam| * ‖((‖ψ₁ x‖ ^ 2 : ℝ) : ℂ) * ψ₁ x - ((‖ψ₂ x‖ ^ 2 : ℝ) : ℂ) * ψ₂ x‖
          ≤ |lam| * (3 * (M ^ 2 * japaneseBracket x ^ (1 - 2 * c)) * ‖ψ₁ x - ψ₂ x‖) :=
            mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        _ ≤ |lam| * (3 * (M ^ 2 * japaneseBracket x ^ (1 - 2 * c)) * δ) := by
            have hjp_nn : 0 ≤ japaneseBracket x ^ (1 - 2 * c) :=
              Real.rpow_nonneg (japaneseBracket_pos x).le _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiff_x (by positivity)) (abs_nonneg _)
        _ = 3 * |lam| * M ^ 2 * japaneseBracket x ^ (1 - 2 * c) * δ := by ring
    have hjb_le : japaneseBracket x ^ (1 - 2 * c) ≤
        (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ := by
      have hjb1 : japaneseBracket x ≤ 1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ) := by
        have h1 : japaneseBracket x ≤ 1 + Real.sqrt d * (latticeInfNorm x : ℝ) := by
          simpa using japaneseBracket_add_le (0 : Fin d → ℤ) x
        have hcast : (latticeInfNorm x : ℝ) ≤ ((k + ℓ : ℕ) : ℝ) := by
          exact_mod_cast hx_norm.trans (Nat.le_add_right k ℓ)
        have hsqd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
        nlinarith
      calc japaneseBracket x ^ (1 - 2 * c)
          ≤ japaneseBracket x ^ γ :=
            Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (le_max_left _ _)
        _ ≤ (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ :=
            Real.rpow_le_rpow (japaneseBracket_pos x).le hjb1 hγ_nn
    have halg : -I * dnlsRHS α lam ψ₁ x - -I * dnlsRHS α lam ψ₂ x =
        -I * ((∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)) +
          ((lam : ℂ) * (‖ψ₁ x‖ ^ 2 : ℝ) * ψ₁ x - (lam : ℂ) * (‖ψ₂ x‖ ^ 2 : ℝ) * ψ₂ x)) := by
      rw [dnlsRHS_eq_sum hα_range, dnlsRHS_eq_sum hα_range]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [halg, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc ‖(∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)) +
            ((lam : ℂ) * (‖ψ₁ x‖ ^ 2 : ℝ) * ψ₁ x - (lam : ℂ) * (‖ψ₂ x‖ ^ 2 : ℝ) * ψ₂ x)‖
        ≤ ‖∑ y ∈ latticeBall d x ℓ, (α (x - y) : ℂ) * (ψ₁ y - ψ₂ y)‖ +
            ‖(lam : ℂ) * (‖ψ₁ x‖ ^ 2 : ℝ) * ψ₁ x - (lam : ℂ) * (‖ψ₂ x‖ ^ 2 : ℝ) * ψ₂ x‖ :=
          norm_add_le _ _
      _ ≤ (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) * δ +
            3 * |lam| * M ^ 2 * japaneseBracket x ^ (1 - 2 * c) * δ := add_le_add hlin_bd hnl_bd
      _ ≤ (((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α) *
              ((1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ * δ) +
            3 * |lam| * M ^ 2 * ((1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ * δ) := by
          have hhop_nn : 0 ≤ hoppingSupNorm ℓ α := hoppingSupNorm_nonneg ℓ α
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left hδ_nn hKγ_ge1) (by positivity)
          · rw [mul_assoc (3 * |lam| * M ^ 2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hjb_le hδ_nn) (by positivity)
      _ = C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ * δ := by dsimp [C]; ring
  have hint_s_le_t :
      (∫ r in (0 : ℝ)..s, ballStepDiff d α lam ψ₀ (k + ℓ) L r) ≤
        ∫ r in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L r :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Filter.Eventually.of_forall fun _ ↦ ballStepDiff_nonneg α lam ψ₀ (k + ℓ) L _)
      hball_int
  calc ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x - finiteTruncTrajectory α lam ψ₀ L s x‖
      ≤ ∫ r in (0 : ℝ)..s,
          ‖-I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ (L + 1) r) x -
            -I * dnlsRHS α lam (finiteTruncTrajectory α lam ψ₀ L r) x‖ := by
        rw [hsub_int]; exact intervalIntegral.norm_integral_le_integral_norm hs.1
    _ ≤ ∫ r in (0 : ℝ)..s,
          C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
            ballStepDiff d α lam ψ₀ (k + ℓ) L r :=
        intervalIntegral.integral_mono_on hs.1
          (hdiff_cont.intervalIntegrable_of_Icc hs.1)
          (hscale_cont.intervalIntegrable_of_Icc hs.1) hpt_bound
    _ = C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
          ∫ r in (0 : ℝ)..s, ballStepDiff d α lam ψ₀ (k + ℓ) L r :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ C * (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ *
          ∫ r in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L r :=
        mul_le_mul_of_nonneg_left hint_s_le_t (by positivity)

private lemma ballStepDiff_iterated_le {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ)
    (lam : ℝ) {c : ℝ} {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c))
    {T : ℝ} (k m L : ℕ) (hkmL : k + m * ℓ ≤ L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let M : ℝ := powerLawPropConst d ℓ (1 / 2 - c) *
      Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * T) * powerLawNorm d (1 / 2 - c) ψ₀
    let C : ℝ := ((2 * ℓ + 1) ^ d : ℝ) * hoppingSupNorm ℓ α + 3 * |lam| * M ^ 2
    let γ : ℝ := max (1 - 2 * c) 0
    let B : ℝ := C * (1 + Real.sqrt d * (L : ℝ)) ^ γ
    let D : ℝ := 2 * M * (1 + Real.sqrt d * (L : ℝ)) ^ (max (1 / 2 - c) 0)
    ballStepDiff d α lam ψ₀ k L t ≤ D * ((B * t) ^ m / (m.factorial : ℝ)) := by
  intro M C γ B D
  have hM_nn : 0 ≤ M := mul_nonneg
    (mul_nonneg (powerLawPropConst_nonneg d ℓ _) (Real.exp_pos _).le)
    (powerLawNorm_nonneg_of_mem hψ₀)
  have hγ_nn : 0 ≤ γ := le_max_right _ _
  have hC_nn : 0 ≤ C := by have := hoppingSupNorm_nonneg ℓ α; positivity
  have hB_nn : 0 ≤ B := by positivity
  have hD_nn : 0 ≤ D := by positivity
  induction m generalizing k t with
  | zero =>
    simp only [Nat.zero_mul, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at hkmL ⊢
    rw [ballStepDiff_def]
    refine Finset.sup'_le _ _ fun x hx ↦ ?_
    have hx_norm : latticeInfNorm x ≤ k := by
      simpa [zero_sub, latticeInfNorm_neg] using mem_latticeBall_iff.mp hx
    have hxL : latticeInfNorm x ≤ L := hx_norm.trans hkmL
    have hxL1 : latticeInfNorm x ≤ L + 1 := hxL.trans (Nat.le_succ L)
    refine trajStepDiff_le lam ψ₀ L ht.1 x fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hbd1 := norm_finiteTruncTrajectory_powerLaw_le hα_even hα_range hℓ lam hψ₀ (L + 1) hsT hxL1
    have hbd2 := norm_finiteTruncTrajectory_powerLaw_le hα_even hα_range hℓ lam hψ₀ L hsT hxL
    have hjb : japaneseBracket x ≤ 1 + Real.sqrt d * (L : ℝ) := by
      have h1 : japaneseBracket x ≤ 1 + Real.sqrt d * (latticeInfNorm x : ℝ) := by
        simpa using japaneseBracket_add_le (0 : Fin d → ℤ) x
      have hcast : (latticeInfNorm x : ℝ) ≤ (L : ℝ) := by exact_mod_cast hxL
      have hsqd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
      nlinarith
    have hrpow : japaneseBracket x ^ (1 / 2 - c) ≤
        (1 + Real.sqrt d * (L : ℝ)) ^ max (1 / 2 - c) 0 :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket x) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (japaneseBracket_pos x).le hjb (le_max_right _ _))
    calc ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x - finiteTruncTrajectory α lam ψ₀ L s x‖
        ≤ ‖finiteTruncTrajectory α lam ψ₀ (L + 1) s x‖ +
            ‖finiteTruncTrajectory α lam ψ₀ L s x‖ := norm_sub_le _ _
      _ ≤ M * japaneseBracket x ^ (1 / 2 - c) + M * japaneseBracket x ^ (1 / 2 - c) :=
          add_le_add hbd1 hbd2
      _ = 2 * M * japaneseBracket x ^ (1 / 2 - c) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left hrpow (by positivity)
  | succ m ih =>
    have hkmL' : (k + ℓ) + m * ℓ ≤ L := by
      rw [Nat.succ_mul] at hkmL; omega
    have hkL : k + ℓ ≤ L := (Nat.le_add_right (k + ℓ) (m * ℓ)).trans hkmL'
    have hstep := ballStepDiff_duhamel_le hα_even hα_range hℓ lam hψ₀ hkL ht
    have hball_int : IntervalIntegrable (ballStepDiff d α lam ψ₀ (k + ℓ) L) volume 0 t :=
      ((ballStepDiff_continuousOn hα_even lam ψ₀ (k + ℓ) L).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
    have hK_le_L : (1 + Real.sqrt d * ((k + ℓ : ℕ) : ℝ)) ^ γ ≤
        (1 + Real.sqrt d * (L : ℝ)) ^ γ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hγ_nn
      have hcast : ((k + ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
      have hsqd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
      nlinarith
    have hstep_B : ballStepDiff d α lam ψ₀ k L t ≤
        B * ∫ s in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L s := by
      refine hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le_L hC_nn) ?_)
      exact intervalIntegral.integral_nonneg ht.1 fun s _ ↦ ballStepDiff_nonneg α lam ψ₀ (k + ℓ) L s
    let coeff : ℝ := D * (B ^ m / (m.factorial : ℝ))
    have hcont_rhs : Continuous (fun s : ℝ ↦ coeff * s ^ m) :=
      continuous_const.mul (continuous_pow m)
    have hint_mono :
        (∫ s in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L s) ≤
          ∫ s in (0 : ℝ)..t, coeff * s ^ m := by
      refine intervalIntegral.integral_mono_on ht.1 hball_int (hcont_rhs.intervalIntegrable 0 t)
        fun s hs ↦ ?_
      exact (ih (k + ℓ) hkmL' ⟨hs.1, hs.2.trans ht.2⟩).trans_eq
        (by dsimp [coeff]; rw [mul_pow]; ring)
    have hint_pow : (∫ s in (0 : ℝ)..t, coeff * s ^ m) =
        coeff * (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, Nat.cast_add, Nat.cast_one]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    calc ballStepDiff d α lam ψ₀ k L t
        ≤ B * ∫ s in (0 : ℝ)..t, ballStepDiff d α lam ψ₀ (k + ℓ) L s := hstep_B
      _ ≤ B * (coeff * (t ^ (m + 1) / ((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hint_mono.trans_eq hint_pow) hB_nn
      _ = D * ((B * t) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          have hcoeff_eq : coeff = D * (B ^ m / (m.factorial : ℝ)) := rfl
          rw [hcoeff_eq, hfac, mul_pow, pow_succ]
          field_simp [hfac_ne, hm1_ne]
          dsimp [B]
          rw [mul_pow]
          ring

private lemma div_factorial_sublinear_rpow_tendsto {γ : ℝ} (hγ1 : γ < 1)
    {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * ((C * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ)))
      atTop (𝓝 0) := by
  have hgap : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨K₀ : ℕ, hK₀⟩ := exists_nat_gt (1 / (1 - γ))
  let K : ℕ := max K₀ 2
  have hK2 : 2 ≤ K := le_max_right K₀ 2
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK2
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_gt : 1 / (1 - γ) < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_left K₀ 2)
  have hKr_lt : (1 : ℝ) / (K : ℝ) < 1 - γ := by
    rw [div_lt_iff₀ hK_real_pos]
    linarith [(div_lt_iff₀ hgap).mp hK_gt]
  let r : ℝ := ((K - 1 : ℕ) : ℝ) / (K : ℝ)
  have hr_eq : r = 1 - (1 : ℝ) / (K : ℝ) := by
    dsimp [r]
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, sub_div, div_self hK_real_pos.ne']
  have hγ_lt_r : γ < r := by linarith
  have hdiv_tendsto :
      Tendsto (fun m : ℕ ↦ C * (K : ℝ) ^ r * (m : ℝ) ^ (-(r - γ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := C * (K : ℝ) ^ r)).mul
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ_lt_r)).comp tendsto_natCast_atTop_atTop)
  have hev_half : ∀ᶠ m : ℕ in atTop, C * (K : ℝ) ^ r * (m : ℝ) ^ (-(r - γ)) ≤ 1 / 2 :=
    (hdiv_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun _ hm ↦ hm
  have hfac_lb : ∀ m : ℕ, K ≤ m → ((m : ℝ) ^ r / (K : ℝ) ^ r) ^ m ≤ (m.factorial : ℝ) := by
    intro m hm
    let q : ℕ := m / K
    have hq_le : q ≤ m := Nat.div_le_self m K
    have hsub_ico : Finset.Ico q m ⊆ Finset.range m :=
      fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    have hm_lt_mul : (m : ℝ) < ((q + 1 : ℕ) : ℝ) * (K : ℝ) := by
      rw [mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ m hK_pos
    have hterm_ge : ∀ i ∈ Finset.Ico q m, (m : ℝ) / (K : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := fun i hi ↦ by
      have hi_ge : q ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_cast : ((q + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hi_ge 1
      exact (div_le_iff₀ hK_real_pos).mpr
        (hm_lt_mul.le.trans (mul_le_mul_of_nonneg_right hi_cast hK_real_pos.le))
    have hprod_ge : ((m : ℝ) / (K : ℝ)) ^ (m - q) ≤ (m.factorial : ℝ) := by
      have hfac_prod : (m.factorial : ℝ) = ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_eq_prod_range_add_one m
      rw [hfac_prod]
      have hdiv_prod :
          (∏ i ∈ Finset.range m \ Finset.Ico q m, ((i + 1 : ℕ) : ℝ)) *
              (∏ i ∈ Finset.Ico q m, ((i + 1 : ℕ) : ℝ)) =
            ∏ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) :=
        Finset.prod_sdiff hsub_ico
      have hrem_ge : 1 ≤ ∏ i ∈ Finset.range m \ Finset.Ico q m, ((i + 1 : ℕ) : ℝ) := by
        have hnat : 1 ≤ ∏ i ∈ Finset.range m \ Finset.Ico q m, (i + 1) :=
          Finset.prod_pos fun i _ ↦ Nat.succ_pos i
        exact_mod_cast hnat
      have hico_ge : ((m : ℝ) / (K : ℝ)) ^ (m - q) ≤
          ∏ i ∈ Finset.Ico q m, ((i + 1 : ℕ) : ℝ) := by
        calc ((m : ℝ) / (K : ℝ)) ^ (m - q)
            = ∏ _i ∈ Finset.Ico q m, ((m : ℝ) / (K : ℝ)) := by
              simp only [Finset.prod_const, Nat.card_Ico]
          _ ≤ ∏ i ∈ Finset.Ico q m, ((i + 1 : ℕ) : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_ge
      rw [← hdiv_prod]
      calc ((m : ℝ) / (K : ℝ)) ^ (m - q)
          = 1 * ((m : ℝ) / (K : ℝ)) ^ (m - q) := (one_mul _).symm
        _ ≤ (∏ i ∈ Finset.range m \ Finset.Ico q m, ((i + 1 : ℕ) : ℝ)) *
              (∏ i ∈ Finset.Ico q m, ((i + 1 : ℕ) : ℝ)) :=
            mul_le_mul hrem_ge hico_ge (by positivity) (by positivity)
    have hmq_ge : (K - 1) * m ≤ K * (m - q) := by
      have hkm : K * q ≤ m := Nat.mul_div_le m K
      have hK1m : (K - 1) * m = K * m - m := by simpa using Nat.sub_mul K 1 m
      rw [Nat.mul_sub_left_distrib, hK1m]
      omega
    have hmK_ge1 : (1 : ℝ) ≤ (m : ℝ) / (K : ℝ) :=
      (one_le_div hK_real_pos).mpr (by exact_mod_cast hm)
    have hexp_le : r * (m : ℝ) ≤ ((m - q : ℕ) : ℝ) := by
      dsimp [r]
      rw [div_mul_eq_mul_div, div_le_iff₀ hK_real_pos]
      exact_mod_cast hmq_ge.trans_eq (Nat.mul_comm K (m - q))
    calc ((m : ℝ) ^ r / (K : ℝ) ^ r) ^ m
        = (((m : ℝ) / (K : ℝ)) ^ r) ^ (m : ℝ) := by
          rw [Real.div_rpow (Nat.cast_nonneg m) hK_real_pos.le, Real.rpow_natCast]
      _ = ((m : ℝ) / (K : ℝ)) ^ (r * (m : ℝ)) := (Real.rpow_mul (by positivity) r (m : ℝ)).symm
      _ ≤ ((m : ℝ) / (K : ℝ)) ^ ((m - q : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hmK_ge1 hexp_le
      _ = ((m : ℝ) / (K : ℝ)) ^ (m - q) := Real.rpow_natCast _ _
      _ ≤ (m.factorial : ℝ) := hprod_ge
  have hev_le : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) * ((C * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ)) ≤
        ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop K, hev_half] with m hmK hm_half
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hK_pos hmK)
    have hpow_pos : 0 < ((m : ℝ) ^ r / (K : ℝ) ^ r) ^ m := by positivity
    have hterm_le : (C * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
      have hdiv_alg : C * (m : ℝ) ^ γ / ((m : ℝ) ^ r / (K : ℝ) ^ r) =
          C * (K : ℝ) ^ r * (m : ℝ) ^ (-(r - γ)) := by
        calc C * (m : ℝ) ^ γ / ((m : ℝ) ^ r / (K : ℝ) ^ r)
            = C * (K : ℝ) ^ r * ((m : ℝ) ^ γ / (m : ℝ) ^ r) := by
                rw [div_div_eq_mul_div]; ring
          _ = C * (K : ℝ) ^ r * (m : ℝ) ^ (-(r - γ)) := by
              rw [← Real.rpow_sub hm_pos]; congr 2; ring
      calc (C * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ)
          ≤ (C * (m : ℝ) ^ γ) ^ m / ((m : ℝ) ^ r / (K : ℝ) ^ r) ^ m :=
            div_le_div_of_nonneg_left (by positivity) hpow_pos (hfac_lb m hmK)
        _ = (C * (K : ℝ) ^ r * (m : ℝ) ^ (-(r - γ))) ^ m := by
            rw [← div_pow, hdiv_alg]
        _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hm_half m
    exact mul_le_mul_of_nonneg_left hterm_le (by positivity)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 (r := (1 / 2 : ℝ)) (by norm_num)
    simpa only [pow_one, pow_zero, add_mul, one_mul, add_zero] using h1.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ by positivity) hev_le

/-- Exponential Cauchy decay for consecutive finite-box differences (`Lemma 6.3`) for any base
`A > 1`: if `ψ₀ ∈ X_{1/2 - c}` with `c > 0`, then for every `k : ℕ` and `T ≥ 0`, there exists
`L₀ ≥ 1` such that `ballStepDiff d α lam ψ₀ k L t < A ^ (-(L : ℝ))` for all `L ≥ L₀` and
`t ∈ [0, T]`. -/
theorem uniform_cauchy_condition_of_base {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (lam : ℝ) {c : ℝ} (hc : 0 < c) {ψ₀ : (Fin d → ℤ) → ℂ}
    (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c)) (k : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ} (hA : 1 < A) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ t ∈ Icc 0 T,
      ballStepDiff d α lam ψ₀ k L t < A ^ (-(L : ℝ)) := by
  let ℓ' : ℕ := max ℓ 1
  have hℓ' : 0 < ℓ' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ℓ 1)
  have hα' : HasInteractionRange ℓ' α := hα_range.mono (le_max_left ℓ 1)
  let M : ℝ := powerLawPropConst d ℓ' (1 / 2 - c) *
    Real.exp (localGrowthRate d ℓ' α (1 / (4 * (ℓ' : ℝ))) * T) * powerLawNorm d (1 / 2 - c) ψ₀
  let C : ℝ := ((2 * ℓ' + 1) ^ d : ℝ) * hoppingSupNorm ℓ' α + 3 * |lam| * M ^ 2
  let γ : ℝ := max (1 - 2 * c) 0
  have hM_nn : 0 ≤ M := mul_nonneg
    (mul_nonneg (powerLawPropConst_nonneg d ℓ' _) (Real.exp_pos _).le)
    (powerLawNorm_nonneg_of_mem hψ₀)
  have hγ_nn : 0 ≤ γ := le_max_right _ _
  have hγ_lt : γ < 1 := max_lt (by linarith) zero_lt_one
  have hC_nn : 0 ≤ C := by have := hoppingSupNorm_nonneg ℓ' α; positivity
  have hA_pos : 0 < A := zero_lt_one.trans hA
  let K_fac : ℝ := 1 + Real.sqrt d * ((k + 2 * ℓ' : ℕ) : ℝ)
  have hK_ge1 : 1 ≤ K_fac := le_add_of_nonneg_right (by positivity)
  let p_exp : ℝ := max (1 / 2 - c) 0
  have hp_nn : 0 ≤ p_exp := le_max_right _ _
  have hp_le1 : p_exp ≤ 1 := max_le (by linarith) zero_le_one
  let D_const : ℝ := 2 * M * K_fac ^ p_exp * A ^ ((k + ℓ' : ℕ) : ℝ)
  let C_const : ℝ := C * K_fac ^ γ * T * A ^ (ℓ' : ℝ)
  have hD_nn : 0 ≤ D_const := by positivity
  have hC_const_nn : 0 ≤ C_const := by positivity
  have htend : Tendsto (fun m : ℕ ↦
      D_const * (((m : ℝ) + 1) * ((C_const * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := D_const)).mul
        (div_factorial_sublinear_rpow_tendsto hγ_lt hC_const_nn)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  let m₁ : ℕ := max m₀ 1
  let L₀ : ℕ := max (k + m₁ * ℓ') 1
  refine ⟨L₀, le_max_right _ _, fun L hL t ht ↦ ?_⟩
  have hkm : k + m₁ * ℓ' ≤ L := (le_max_left _ _).trans hL
  have hk_le_L : k ≤ L := (Nat.le_add_right k (m₁ * ℓ')).trans hkm
  let m : ℕ := (L - k) / ℓ'
  have hm_ge_m₁ : m₁ ≤ m := by
    have hsub : m₁ * ℓ' ≤ L - k := Nat.le_sub_of_add_le' hkm
    exact (Nat.le_div_iff_mul_le hℓ').mpr hsub
  have hm1 : 1 ≤ m := (le_max_right m₀ 1).trans hm_ge_m₁
  have hm₀_le : m₀ ≤ m := (le_max_left m₀ 1).trans hm_ge_m₁
  have hkmL : k + m * ℓ' ≤ L := by
    have hdm : m * ℓ' ≤ L - k := Nat.div_mul_le_self (L - k) ℓ'
    omega
  have hL_le : L ≤ k + (m + 1) * ℓ' := by
    have hlt := Nat.lt_mul_div_succ (L - k) hℓ'
    rw [Nat.mul_comm] at hlt
    change L - k < (m + 1) * ℓ' at hlt
    omega
  have hit := ballStepDiff_iterated_le hα_even hα' hℓ' lam hψ₀ k m L hkmL ht
  set B : ℝ := C * (1 + Real.sqrt d * (L : ℝ)) ^ γ
  set D : ℝ := 2 * M * (1 + Real.sqrt d * (L : ℝ)) ^ p_exp
  have hB_nn : 0 ≤ B := by positivity
  have hD_nn' : 0 ≤ D := by positivity
  have hL_lin : 1 + Real.sqrt d * (L : ℝ) ≤ K_fac * (m : ℝ) := by
    have hm_real_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hLm : (L : ℝ) ≤ ((k + 2 * ℓ' : ℕ) : ℝ) * (m : ℝ) := by
      have hL_nat : L ≤ (k + 2 * ℓ') * m := by
        calc L ≤ k + (m + 1) * ℓ' := hL_le
          _ = k + ℓ' + m * ℓ' := by ring
          _ ≤ k * m + ℓ' * m + m * ℓ' := by
              have hk : k ≤ k * m := Nat.le_mul_of_pos_right k hm1
              have hℓ1 : ℓ' ≤ ℓ' * m := Nat.le_mul_of_pos_right ℓ' hm1
              omega
          _ = (k + 2 * ℓ') * m := by ring
      exact_mod_cast hL_nat
    have hsqd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
    dsimp [K_fac]
    nlinarith
  have hγ_bd : (1 + Real.sqrt d * (L : ℝ)) ^ γ ≤ K_fac ^ γ * (m : ℝ) ^ γ := by
    calc (1 + Real.sqrt d * (L : ℝ)) ^ γ
        ≤ (K_fac * (m : ℝ)) ^ γ := Real.rpow_le_rpow (by positivity) hL_lin hγ_nn
      _ = K_fac ^ γ * (m : ℝ) ^ γ := Real.mul_rpow (by positivity) (Nat.cast_nonneg m)
  have hp_bd : (1 + Real.sqrt d * (L : ℝ)) ^ p_exp ≤ K_fac ^ p_exp * ((m : ℝ) + 1) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pow : (m : ℝ) ^ p_exp ≤ (m : ℝ) + 1 :=
      ((Real.rpow_le_rpow_of_exponent_le hm_ge1 hp_le1).trans_eq (Real.rpow_one _)).trans
        (by linarith)
    calc (1 + Real.sqrt d * (L : ℝ)) ^ p_exp
        ≤ (K_fac * (m : ℝ)) ^ p_exp := Real.rpow_le_rpow (by positivity) hL_lin hp_nn
      _ = K_fac ^ p_exp * (m : ℝ) ^ p_exp := Real.mul_rpow (by positivity) (Nat.cast_nonneg m)
      _ ≤ K_fac ^ p_exp * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hm_pow (by positivity)
  have hB_le : B * t * A ^ (ℓ' : ℝ) ≤ C_const * (m : ℝ) ^ γ := by
    dsimp [B, C_const]
    have hBt : B * t ≤ C * K_fac ^ γ * (m : ℝ) ^ γ * T := by
      have ht_le : t ≤ T := ht.2
      have ht_nn : 0 ≤ t := ht.1
      calc C * (1 + Real.sqrt d * (L : ℝ)) ^ γ * t
          ≤ C * (K_fac ^ γ * (m : ℝ) ^ γ) * T := by gcongr
        _ = C * K_fac ^ γ * (m : ℝ) ^ γ * T := by ring
    calc C * (1 + Real.sqrt d * (L : ℝ)) ^ γ * t * A ^ (ℓ' : ℝ)
        ≤ (C * K_fac ^ γ * (m : ℝ) ^ γ * T) * A ^ (ℓ' : ℝ) :=
          mul_le_mul_of_nonneg_right hBt (by positivity)
      _ = C * K_fac ^ γ * T * A ^ (ℓ' : ℝ) * (m : ℝ) ^ γ := by ring
  have hA_L_le : A ^ (L : ℝ) ≤ A ^ ((k + ℓ' : ℕ) : ℝ) * (A ^ (ℓ' : ℝ)) ^ m := by
    have hL_cast : (L : ℝ) ≤ ((k + ℓ' : ℕ) : ℝ) + (m : ℝ) * (ℓ' : ℝ) := by
      have h1 : L ≤ (k + ℓ') + m * ℓ' := by
        calc L ≤ k + (m + 1) * ℓ' := hL_le
          _ = (k + ℓ') + m * ℓ' := by ring
      exact_mod_cast h1
    calc A ^ (L : ℝ)
        ≤ A ^ (((k + ℓ' : ℕ) : ℝ) + (m : ℝ) * (ℓ' : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hA.le hL_cast
      _ = A ^ ((k + ℓ' : ℕ) : ℝ) * A ^ ((m : ℝ) * (ℓ' : ℝ)) := Real.rpow_add hA_pos _ _
      _ = A ^ ((k + ℓ' : ℕ) : ℝ) * (A ^ (ℓ' : ℝ)) ^ m := by
          rw [mul_comm (m : ℝ) (ℓ' : ℝ), Real.rpow_mul hA_pos.le]
          simp only [Real.rpow_natCast]
  have hprod_lt : ballStepDiff d α lam ψ₀ k L t * A ^ (L : ℝ) < 1 := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hBt_nn : 0 ≤ B * t := mul_nonneg hB_nn ht.1
    have hBtA_nn : 0 ≤ B * t * A ^ (ℓ' : ℝ) := mul_nonneg hBt_nn (Real.rpow_pos_of_pos hA_pos _).le
    have hdiv_nn : 0 ≤ (B * t * A ^ (ℓ' : ℝ)) ^ m / (m.factorial : ℝ) :=
      div_nonneg (pow_nonneg hBtA_nn m) hfac_pos.le
    have hpow_le : (B * t * A ^ (ℓ' : ℝ)) ^ m ≤ (C_const * (m : ℝ) ^ γ) ^ m :=
      pow_le_pow_left₀ hBtA_nn hB_le m
    have hD_le : D * A ^ ((k + ℓ' : ℕ) : ℝ) ≤ D_const * ((m : ℝ) + 1) := by
      dsimp [D, D_const]
      calc 2 * M * (1 + Real.sqrt d * (L : ℝ)) ^ p_exp * A ^ ((k + ℓ' : ℕ) : ℝ)
          ≤ 2 * M * (K_fac ^ p_exp * ((m : ℝ) + 1)) * A ^ ((k + ℓ' : ℕ) : ℝ) := by gcongr
        _ = 2 * M * K_fac ^ p_exp * A ^ ((k + ℓ' : ℕ) : ℝ) * ((m : ℝ) + 1) := by ring
    calc ballStepDiff d α lam ψ₀ k L t * A ^ (L : ℝ)
        ≤ (D * ((B * t) ^ m / (m.factorial : ℝ))) *
            (A ^ ((k + ℓ' : ℕ) : ℝ) * (A ^ (ℓ' : ℝ)) ^ m) :=
          mul_le_mul hit hA_L_le (by positivity)
            (mul_nonneg hD_nn' (div_nonneg (pow_nonneg hBt_nn m) hfac_pos.le))
      _ = (D * A ^ ((k + ℓ' : ℕ) : ℝ)) *
            ((B * t * A ^ (ℓ' : ℝ)) ^ m / (m.factorial : ℝ)) := by
          rw [mul_pow, mul_div_assoc']; ring
      _ ≤ (D_const * ((m : ℝ) + 1)) * ((C_const * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ)) := by
          gcongr
      _ = D_const * (((m : ℝ) + 1) * ((C_const * (m : ℝ) ^ γ) ^ m / (m.factorial : ℝ))) := by
          ring
      _ < 1 := hm₀ m hm₀_le
  have hAL_pos : 0 < A ^ (L : ℝ) := Real.rpow_pos_of_pos hA_pos _
  rw [Real.rpow_neg hA_pos.le, ← one_div, lt_div_iff₀ hAL_pos]
  exact hprod_lt

/-- Exponential Cauchy decay (`Lemma 6.3`): if `ψ₀ ∈ X_{1/2 - c}` with `c > 0`, then for every
`k : ℕ` and `T ≥ 0`, there exist `L₀ ≥ 1` and `A ≥ 2` (in fact `A = 2`) such that
`ballStepDiff d α lam ψ₀ k L t < A ^ (-(L : ℝ))` for all `L ≥ L₀` and `t ∈ [0, T]`. -/
theorem uniform_cauchy_condition {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (lam : ℝ) {c : ℝ} (hc : 0 < c) {ψ₀ : (Fin d → ℤ) → ℂ}
    (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c)) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (L₀ : ℕ) (A : ℝ), 1 ≤ L₀ ∧ 2 ≤ A ∧ ∀ L ≥ L₀, ∀ t ∈ Icc 0 T,
      ballStepDiff d α lam ψ₀ k L t < A ^ (-(L : ℝ)) := by
  obtain ⟨L₀, hL₀_one, hL₀⟩ := uniform_cauchy_condition_of_base hα_even hα_range lam hc hψ₀ k hT
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨L₀, 2, hL₀_one, le_rfl, hL₀⟩

/-! ### Uniform convergence on compacts (`Lemma 6.1` and `Remark 6.2`) -/

private lemma geometric_half_sum_le (a m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (a + j) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  have heq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (a + j) =
      2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ (a + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show a + (n + 1) = (a + n) + 1 by omega, pow_succ]
      ring
  rw [heq m]
  linarith [show 0 ≤ 2 * (1 / 2 : ℝ) ^ (a + m) by positivity]

/-- Uniform-on-compacts finite-box approximation (`Lemma 6.1`) for any trajectory `ψ` obtained as a
subsequential uniform-on-compacts limit of `finiteTruncTrajectory` from `ψ₀ ∈ X_{1/2 - c}`
(`c > 0`): for every `T ≥ 0`, `k : ℕ`, and `ε > 0`, there exists `L₀ ≥ 1` such that for all
`L ≥ L₀`, `s ∈ [0, T]`, and `x ∈ Λ_k`, `‖ψ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε`. -/
theorem approximation_of_limit {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (lam : ℝ) {c : ℝ} (hc : 0 < c) {ψ₀ : (Fin d → ℤ) → ℂ}
    (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c))
    {ψ : ℝ → (Fin d → ℤ) → ℂ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ (T : ℕ) (x : Fin d → ℤ),
      TendstoUniformlyOn (fun n t ↦ finiteTruncTrajectory α lam ψ₀ (σ n) t x)
        (fun t ↦ ψ t x) atTop (Icc 0 (T : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ s ∈ Icc 0 T, ∀ x ∈ latticeBall d 0 k,
      ‖ψ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε := by
  obtain ⟨L_c, _, hL_c⟩ := uniform_cauchy_condition_of_base hα_even hα_range lam hc hψ₀ k hT
    (by norm_num : (1 : ℝ) < 2)
  have hgeom : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp (hgeom.eventually (Iio_mem_nhds (half_pos hε)))
  let L₀ : ℕ := max L_c (max L₁ 1)
  refine ⟨L₀, (le_max_right _ _).trans (le_max_right _ _), fun L hL ↦ ?_⟩
  let Tn : ℕ := Nat.ceil T
  have hT_le : T ≤ (Tn : ℝ) := Nat.le_ceil T
  have hev_all : ∀ᶠ n : ℕ in atTop, ∀ x ∈ latticeBall d 0 k,
      ∀ s ∈ Icc 0 (Tn : ℝ),
        ‖ψ s x - finiteTruncTrajectory α lam ψ₀ (σ n) s x‖ < ε / 2 := by
    rw [Finset.eventually_all]
    intro x _
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim Tn x) (ε / 2) (half_pos hε)] with n hn
    intro s hs
    simpa only [Complex.dist_eq, norm_sub_rev] using hn s hs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  let N : ℕ := max N₀ L
  have hLN : L ≤ σ N := (le_max_right N₀ L).trans (hσ.id_le N)
  have hNN₀ : N₀ ≤ N := le_max_left N₀ L
  intro s hs x hx
  have hs_Tn : s ∈ Icc 0 (Tn : ℝ) := ⟨hs.1, hs.2.trans hT_le⟩
  have hsub1 : ‖ψ s x - finiteTruncTrajectory α lam ψ₀ (σ N) s x‖ < ε / 2 :=
    hN₀ N hNN₀ x hx s hs_Tn
  have hteles :
      (∑ j ∈ Finset.range (σ N - L),
          (finiteTruncTrajectory α lam ψ₀ (L + j + 1) s x -
            finiteTruncTrajectory α lam ψ₀ (L + j) s x)) =
        finiteTruncTrajectory α lam ψ₀ (σ N) s x - finiteTruncTrajectory α lam ψ₀ L s x := by
    simpa [Nat.add_assoc, Nat.add_sub_of_le hLN] using
      Finset.sum_range_sub (fun j ↦ finiteTruncTrajectory α lam ψ₀ (L + j) s x) (σ N - L)
  have hsub2_le : ‖finiteTruncTrajectory α lam ψ₀ (σ N) s x -
      finiteTruncTrajectory α lam ψ₀ L s x‖ ≤ 2 * (1 / 2 : ℝ) ^ L := by
    calc ‖finiteTruncTrajectory α lam ψ₀ (σ N) s x - finiteTruncTrajectory α lam ψ₀ L s x‖
        = ‖∑ j ∈ Finset.range (σ N - L),
            (finiteTruncTrajectory α lam ψ₀ (L + j + 1) s x -
              finiteTruncTrajectory α lam ψ₀ (L + j) s x)‖ := by rw [hteles]
      _ ≤ ∑ j ∈ Finset.range (σ N - L),
            ‖finiteTruncTrajectory α lam ψ₀ (L + j + 1) s x -
              finiteTruncTrajectory α lam ψ₀ (L + j) s x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (σ N - L), ballStepDiff d α lam ψ₀ k (L + j) T :=
          Finset.sum_le_sum fun j _ ↦
            norm_finiteTruncTrajectory_succ_sub_le_ballStepDiff hα_even lam ψ₀ k (L + j) hs hx
      _ ≤ ∑ j ∈ Finset.range (σ N - L), (1 / 2 : ℝ) ^ (L + j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hLj : L_c ≤ L + j := ((le_max_left L_c (max L₁ 1)).trans hL).trans
            (Nat.le_add_right L j)
          have hpow_eq : (2 : ℝ) ^ (-((L + j : ℕ) : ℝ)) = (1 / 2 : ℝ) ^ (L + j) := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_eq_one_div, one_div_pow]
          exact (hL_c (L + j) hLj T ⟨hT, le_rfl⟩).le.trans_eq hpow_eq
      _ ≤ 2 * (1 / 2 : ℝ) ^ L := geometric_half_sum_le L (σ N - L)
  have hL1_le : L₁ ≤ L := ((le_max_left L₁ 1).trans (le_max_right _ _)).trans hL
  have hsub2 : ‖finiteTruncTrajectory α lam ψ₀ (σ N) s x -
      finiteTruncTrajectory α lam ψ₀ L s x‖ < ε / 2 :=
    hsub2_le.trans_lt ((mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL1_le) zero_le_two).trans_lt
      (hL₁ L₁ le_rfl))
  calc ‖ψ s x - finiteTruncTrajectory α lam ψ₀ L s x‖
      ≤ ‖ψ s x - finiteTruncTrajectory α lam ψ₀ (σ N) s x‖ +
          ‖finiteTruncTrajectory α lam ψ₀ (σ N) s x -
            finiteTruncTrajectory α lam ψ₀ L s x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsub1 hsub2
    _ = ε := add_halves ε

/-- Pointwise limit convergence (`Remark 6.2`) for any trajectory `ψ` satisfying the uniform
finite-box approximation property: `finiteTruncTrajectory α lam ψ₀ L t x → ψ t x` as `L → ∞`
for every `t ≥ 0` and every lattice site `x ∈ ℤ^d`. -/
theorem tendsto_finiteTruncTrajectory_of_approx {d : ℕ} {α : (Fin d → ℤ) → ℝ} {lam : ℝ}
    {ψ₀ : (Fin d → ℤ) → ℂ} {ψ : ℝ → (Fin d → ℤ) → ℂ}
    (happrox : ∀ {T : ℝ}, 0 ≤ T → ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ s ∈ Icc 0 T, ∀ x ∈ latticeBall d 0 k,
        ‖ψ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε)
    {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    Tendsto (fun L ↦ finiteTruncTrajectory α lam ψ₀ L t x) atTop (𝓝 (ψ t x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, _, hL₀⟩ := happrox ht (latticeInfNorm x) hε
  refine ⟨L₀, fun L hL ↦ ?_⟩
  rw [Complex.dist_eq, norm_sub_rev]
  have hx : x ∈ latticeBall d 0 (latticeInfNorm x) := by simp
  exact hL₀ L hL t ⟨ht, le_rfl⟩ x hx

/-! ### Canonical global flow semigroup `dnlsFlow` and `Theorem 2.6` -/

/-- Witness existence of a subsequential limit DNLS solution with `U_r` and `X_p` bounds for any
finite-range even hopping potential `α` and `ψ₀ ∈ X_{1/2}`. -/
theorem exists_dnlsFlow_spec {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : ∃ ℓ : ℕ, HasInteractionRange ℓ α) (hα_even : Function.Even α)
    (lam : ℝ) {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2)) :
    ∃ (ψ : ℝ → (Fin d → ℤ) → ℂ) (σ : ℕ → ℕ) (ℓ₀ : ℕ),
      0 < ℓ₀ ∧ HasInteractionRange ℓ₀ α ∧ StrictMono σ ∧
        (∀ (T : ℕ) (x : Fin d → ℤ),
          TendstoUniformlyOn (fun n t ↦ finiteTruncTrajectory α lam ψ₀ (σ n) t x)
            (fun t ↦ ψ t x) atTop (Icc 0 (T : ℝ))) ∧
        IsSolution α lam ψ₀ ψ ∧
        (∀ r ∈ Ioo 0 (1 / (4 * (ℓ₀ : ℝ))), ∀ t ≥ 0,
          ψ t ∈ expSpace d r ∧
            expNorm d r (ψ t) ≤
              expPropConst d ℓ₀ r *
                Real.exp (localGrowthRate d ℓ₀ α (r + 1 / (4 * (ℓ₀ : ℝ))) * t) *
                expNorm d r ψ₀) ∧
        (∀ p : ℝ, ψ₀ ∈ powerLawSpace d p →
          ∀ t ≥ 0, ψ t ∈ powerLawSpace d p ∧
            powerLawNorm d p (ψ t) ≤
              powerLawPropConst d ℓ₀ p *
                Real.exp (localGrowthRate d ℓ₀ α (1 / (4 * (ℓ₀ : ℝ))) * t) *
                powerLawNorm d p ψ₀) := by
  rcases hα_range with ⟨ℓ, hα_ℓ⟩
  let ℓ₀ : ℕ := max ℓ 1
  have hℓ₀ : 0 < ℓ₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ℓ 1)
  have hα₀ : HasInteractionRange ℓ₀ α := hα_ℓ.mono (le_max_left ℓ 1)
  let q₀ : ℝ := 1 / (8 * (ℓ₀ : ℝ))
  have hℓ₀_pos : (0 : ℝ) < (ℓ₀ : ℝ) := Nat.cast_pos.mpr hℓ₀
  have hq₀ : q₀ ∈ Ioo 0 (1 / (4 * (ℓ₀ : ℝ))) := by
    refine ⟨by positivity, ?_⟩
    dsimp [q₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨ψ, σ, hσ, hlim, hsol, hexp, hpow⟩ :=
    exists_subseq_tendsto_isSolution hα_even hα₀ hℓ₀ lam hq₀
      (powerLawSpace_subset_expSpace (1 / 2) hq₀.1 hψ₀)
  exact ⟨ψ, σ, ℓ₀, hℓ₀, hα₀, hσ, hlim, hsol,
    fun r hr t ht ↦ hexp r hr (powerLawSpace_subset_expSpace (1 / 2) hr.1 hψ₀) t ht, hpow⟩

/-- Canonical global forward evolution operator `(φ_t)_{t ≥ 0}` of the infinite-lattice DNLS on
`X_{1/2}` (in particular on `X_{1/2 - c}` for all `c > 0`) for finite-range even hopping
potentials `α`, defaulting to the identity on configurations outside the well-posedness class. -/
noncomputable def dnlsFlow {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (t : ℝ) : (Fin d → ℤ) → ℂ :=
  @dite ((Fin d → ℤ) → ℂ)
    ((∃ ℓ : ℕ, HasInteractionRange ℓ α) ∧ Function.Even α ∧ ψ₀ ∈ powerLawSpace d (1 / 2))
    (Classical.propDecidable _)
    (fun h ↦ (exists_dnlsFlow_spec h.1 h.2.1 lam h.2.2).choose t)
    (fun _ ↦ ψ₀)

theorem dnlsFlow_def {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ)
    (ψ₀ : (Fin d → ℤ) → ℂ) (t : ℝ) :
    dnlsFlow α lam ψ₀ t =
      @dite ((Fin d → ℤ) → ℂ)
        ((∃ ℓ : ℕ, HasInteractionRange ℓ α) ∧ Function.Even α ∧ ψ₀ ∈ powerLawSpace d (1 / 2))
        (Classical.propDecidable _)
        (fun h ↦ (exists_dnlsFlow_spec h.1 h.2.1 lam h.2.2).choose t)
        (fun _ ↦ ψ₀) := by rfl

private lemma dnlsFlow_eq_witness {d : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_range : ∃ ℓ : ℕ, HasInteractionRange ℓ α) (hα_even : Function.Even α)
    (lam : ℝ) {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2)) :
    dnlsFlow α lam ψ₀ = (exists_dnlsFlow_spec hα_range hα_even lam hψ₀).choose := by
  ext t x
  rw [dnlsFlow_def, dite_eq_left_of_eq_true (eq_true ⟨hα_range, hα_even, hψ₀⟩)]

/-- Identity at `t = 0`: `dnlsFlow α lam ψ₀ 0 = ψ₀`. -/
@[simp]
theorem dnlsFlow_zero {d : ℕ} (α : (Fin d → ℤ) → ℝ) (lam : ℝ) (ψ₀ : (Fin d → ℤ) → ℂ) :
    dnlsFlow α lam ψ₀ 0 = ψ₀ := by
  classical
  by_cases h : (∃ ℓ : ℕ, HasInteractionRange ℓ α) ∧ Function.Even α ∧
      ψ₀ ∈ powerLawSpace d (1 / 2)
  · rw [dnlsFlow_eq_witness h.1 h.2.1 lam h.2.2]
    obtain ⟨_, _, _, _, _, _, hsol, _, _⟩ :=
      (exists_dnlsFlow_spec h.1 h.2.1 lam h.2.2).choose_spec
    exact funext ((isSolution_iff α lam ψ₀ _).mp hsol).1
  · rw [dnlsFlow_def, dite_eq_right_of_eq_false (eq_false h)]

/-- `t ↦ dnlsFlow α lam ψ₀ t` solves the infinite-lattice DNLS Cauchy problem on `[0, ∞)` whenever
`α` is even and finite-range and `ψ₀ ∈ X_{1/2}`. -/
theorem isSolution_dnlsFlow {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2)) :
    IsSolution α lam ψ₀ (dnlsFlow α lam ψ₀) := by
  rw [dnlsFlow_eq_witness ⟨ℓ, hα_range⟩ hα_even lam hψ₀]
  obtain ⟨_, _, _, _, _, _, hsol, _, _⟩ :=
    (exists_dnlsFlow_spec ⟨ℓ, hα_range⟩ hα_even lam hψ₀).choose_spec
  exact hsol

/-- Any infinite-lattice DNLS solution starting from `ψ₀ ∈ X_{1/2}` that is locally bounded in
`X_{1/2}` on compact time intervals `[0, T]` agrees with `dnlsFlow α lam ψ₀` for all `t ≥ 0`. -/
theorem eq_dnlsFlow_of_isSolution_powerLaw {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    {φ : ℝ → (Fin d → ℤ) → ℂ} (hφ : IsSolution α lam ψ₀ φ)
    (hbdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      φ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (φ t) ≤ M) :
    ∀ t ≥ 0, φ t = dnlsFlow α lam ψ₀ t := by
  have hsol_flow := isSolution_dnlsFlow hα_even hα_range lam hψ₀
  obtain ⟨_, ℓ₀, hℓ₀, hα₀, _, _, _, _, hpow⟩ :=
    (exists_dnlsFlow_spec ⟨ℓ, hα_range⟩ hα_even lam hψ₀).choose_spec
  rw [← dnlsFlow_eq_witness ⟨ℓ, hα_range⟩ hα_even lam hψ₀] at hpow
  refine uniqueness_of_solutions_global hα_range hψ₀ hφ hsol_flow fun T hT ↦ ?_
  obtain ⟨Mφ, hMφ⟩ := hbdd T hT
  let M_f : ℝ := powerLawPropConst d ℓ₀ (1 / 2) *
    Real.exp (localGrowthRate d ℓ₀ α (1 / (4 * (ℓ₀ : ℝ))) * T) * powerLawNorm d (1 / 2) ψ₀
  refine ⟨max Mφ M_f, fun t ht ↦ ⟨⟨(hMφ t ht).1, (hMφ t ht).2.trans (le_max_left _ _)⟩, ?_⟩⟩
  have hf := hpow (1 / 2) hψ₀ t ht.1
  have hrate : 0 ≤ localGrowthRate d ℓ₀ α (1 / (4 * (ℓ₀ : ℝ))) :=
    localGrowthRate_nonneg (by positivity)
  have hexp : Real.exp (localGrowthRate d ℓ₀ α (1 / (4 * (ℓ₀ : ℝ))) * t) ≤
      Real.exp (localGrowthRate d ℓ₀ α (1 / (4 * (ℓ₀ : ℝ))) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hrate)
  have hnorm : 0 ≤ powerLawNorm d (1 / 2) ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (1 / 2) u).le)
      (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀)
  have hf_le : powerLawNorm d (1 / 2) (dnlsFlow α lam ψ₀ t) ≤ M_f :=
    hf.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (powerLawPropConst_nonneg d ℓ₀ (1 / 2))) hnorm)
  exact ⟨hf.1, hf_le.trans (le_max_right _ _)⟩

/-- Any infinite-lattice DNLS solution starting from `ψ₀ ∈ X_{1/2}` that is locally bounded in
`U_q` on compact time intervals `[0, T]` (for some `q ∈ (0, 1 / (4ℓ))`) agrees with
`dnlsFlow α lam ψ₀` for all `t ≥ 0`. -/
theorem eq_dnlsFlow_of_isSolution_expBounded {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ) (lam : ℝ)
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    {φ : ℝ → (Fin d → ℤ) → ℂ} (hφ : IsSolution α lam ψ₀ φ)
    {q : ℝ} (hq : q ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))))
    (hbdd : ∀ T : ℝ, 0 ≤ T →
      ∃ M : ℝ, ∀ t ∈ Icc 0 T, φ t ∈ expSpace d q ∧ expNorm d q (φ t) ≤ M) :
    ∀ t ≥ 0, φ t = dnlsFlow α lam ψ₀ t := by
  refine eq_dnlsFlow_of_isSolution_powerLaw hα_even hα_range lam hψ₀ hφ fun T hT ↦ ?_
  let M : ℝ := powerLawPropConstInf d ℓ q (1 / 2) *
    Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * T) * powerLawNorm d (1 / 2) ψ₀
  refine ⟨M, fun t ht ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hε_nn : 0 ≤ q + 1 / (4 * (ℓ : ℝ)) := by
    linarith [hq.1, div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hℓ_pos)]
  have hexp_le : Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * t) ≤
      Real.exp (localGrowthRate d ℓ α (q + 1 / (4 * (ℓ : ℝ))) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (localGrowthRate_nonneg hε_nn))
  have hnorm_nn : 0 ≤ powerLawNorm d (1 / 2) ψ₀ := by
    rw [powerLawNorm_def]
    exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (1 / 2) u).le)
      (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀)
  have hbd := powerLawNorm_of_isSolution_expBounded hα_even hα_range hℓ hφ hq hT (hbdd T hT)
    hψ₀ ht
  exact ⟨hbd.1, hbd.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (powerLawPropConstInf_nonneg d ℓ q (1 / 2))) hnorm_nn)⟩

/-- Preservation and `X_p` norm bound for `dnlsFlow` with respect to any admissible finite range `ℓ`
when `ψ₀ ∈ X_{1/2} ∩ X_p`. -/
theorem dnlsFlow_mem_powerLawSpace {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (hℓ : 0 < ℓ) (lam : ℝ)
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀_half : ψ₀ ∈ powerLawSpace d (1 / 2))
    {p : ℝ} (hψ₀_p : ψ₀ ∈ powerLawSpace d p) {t : ℝ} (ht : 0 ≤ t) :
    dnlsFlow α lam ψ₀ t ∈ powerLawSpace d p ∧
      powerLawNorm d p (dnlsFlow α lam ψ₀ t) ≤
        powerLawPropConst d ℓ p *
          Real.exp (localGrowthRate d ℓ α (1 / (4 * (ℓ : ℝ))) * t) * powerLawNorm d p ψ₀ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let q₀ : ℝ := 1 / (8 * (ℓ : ℝ))
  have hq₀ : q₀ ∈ Ioo 0 (1 / (4 * (ℓ : ℝ))) := by
    refine ⟨by positivity, ?_⟩
    dsimp [q₀]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hψ₀_q₀ := powerLawSpace_subset_expSpace (1 / 2) hq₀.1 hψ₀_half
  obtain ⟨ψ, _, _, _, hsol, hexp, hpow⟩ :=
    exists_subseq_tendsto_isSolution hα_even hα_range hℓ lam hq₀ hψ₀_q₀
  have heq : ∀ s ≥ 0, ψ s = dnlsFlow α lam ψ₀ s := by
    refine eq_dnlsFlow_of_isSolution_expBounded hα_even hα_range hℓ lam hψ₀_half hsol hq₀
      fun T hT ↦ ?_
    refine ⟨expTrajectoryBound d ℓ α q₀ ψ₀ T, fun s hs ↦ ?_⟩
    have h1 := hexp q₀ hq₀ hψ₀_q₀ s hs.1
    have hrate : 0 ≤ localGrowthRate d ℓ α (q₀ + 1 / (4 * (ℓ : ℝ))) :=
      localGrowthRate_nonneg (by positivity)
    have hexp_le : Real.exp (localGrowthRate d ℓ α (q₀ + 1 / (4 * (ℓ : ℝ))) * s) ≤
        Real.exp (localGrowthRate d ℓ α (q₀ + 1 / (4 * (ℓ : ℝ))) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hrate)
    have hnorm : 0 ≤ expNorm d q₀ ψ₀ := by
      rw [expNorm_def]
      exact weightedNorm_nonneg (fun u ↦ (expWeight_pos d q₀ u).le)
        (mem_expSpace_iff_mem_weightedSpace.mp hψ₀_q₀)
    rw [expTrajectoryBound_def]
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (expPropConst_nonneg d ℓ q₀)) hnorm)⟩
  rw [← heq t ht]
  exact hpow p hψ₀_p t ht

/-- Autonomous forward semigroup property `φ_{s + t}(ψ₀) = φ_t(φ_s(ψ₀))` for `s, t ≥ 0` on
`X_{1/2}` (and hence on `X_{1/2 - c}` for all `c > 0`). -/
theorem dnlsFlow_add {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dnlsFlow α lam ψ₀ (s + t) = dnlsFlow α lam (dnlsFlow α lam ψ₀ s) t := by
  let ℓ' : ℕ := max ℓ 1
  have hℓ' : 0 < ℓ' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ℓ 1)
  have hα' : HasInteractionRange ℓ' α := hα_range.mono (le_max_left ℓ 1)
  have hsol_orig := isSolution_dnlsFlow hα_even hα' lam hψ₀
  have hs_mem : dnlsFlow α lam ψ₀ s ∈ powerLawSpace d (1 / 2) :=
    (dnlsFlow_mem_powerLawSpace hα_even hα' hℓ' lam hψ₀ hψ₀ hs).1
  let φ : ℝ → (Fin d → ℤ) → ℂ := fun τ ↦ dnlsFlow α lam ψ₀ (s + τ)
  have hφ_sol : IsSolution α lam (dnlsFlow α lam ψ₀ s) φ := by
    rcases (isSolution_iff α lam ψ₀ _).mp hsol_orig with ⟨_, hc1, hd⟩
    rw [isSolution_iff]
    have hmaps : MapsTo (fun τ : ℝ ↦ s + τ) (Ici 0) (Ici 0) := fun τ hτ ↦ add_nonneg hs hτ
    refine ⟨fun _ ↦ by simp [φ], fun x ↦ ?_, fun x τ hτ ↦ ?_⟩
    · exact (hc1 x).comp (contDiff_const.add contDiff_id).contDiffOn hmaps
    · have htrans : HasDerivWithinAt (fun u : ℝ ↦ s + u) 1 (Ici 0) τ := by
        simpa using ((hasDerivAt_id τ).const_add s).hasDerivWithinAt
      have hcomp := ((hd x (s + τ) (hmaps hτ)).hasFDerivWithinAt.comp τ
        htrans.hasFDerivWithinAt hmaps).hasDerivWithinAt
      simpa [φ, Function.comp_def] using hcomp
  have hφ_bdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ τ ∈ Icc 0 T,
      φ τ ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (φ τ) ≤ M := by
    intro T _
    let M : ℝ := powerLawPropConst d ℓ' (1 / 2) *
      Real.exp (localGrowthRate d ℓ' α (1 / (4 * (ℓ' : ℝ))) * (s + T)) *
      powerLawNorm d (1 / 2) ψ₀
    refine ⟨M, fun τ hτ ↦ ?_⟩
    have hbd := dnlsFlow_mem_powerLawSpace hα_even hα' hℓ' lam hψ₀ hψ₀ (add_nonneg hs hτ.1)
    have hrate : 0 ≤ localGrowthRate d ℓ' α (1 / (4 * (ℓ' : ℝ))) :=
      localGrowthRate_nonneg (by positivity)
    have hexp_le : Real.exp (localGrowthRate d ℓ' α (1 / (4 * (ℓ' : ℝ))) * (s + τ)) ≤
        Real.exp (localGrowthRate d ℓ' α (1 / (4 * (ℓ' : ℝ))) * (s + T)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hrate)
    have hnorm : 0 ≤ powerLawNorm d (1 / 2) ψ₀ := by
      rw [powerLawNorm_def]
      exact weightedNorm_nonneg (fun u ↦ (powerLawWeight_pos d (1 / 2) u).le)
        (mem_powerLawSpace_iff_mem_weightedSpace.mp hψ₀)
    exact ⟨hbd.1, hbd.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (powerLawPropConst_nonneg d ℓ' (1 / 2))) hnorm)⟩
  exact eq_dnlsFlow_of_isSolution_powerLaw hα_even hα' lam hs_mem hφ_sol hφ_bdd t ht

/-- Uniform-on-compacts finite-box approximation (`Lemma 6.1`) for the canonical global flow
`dnlsFlow α lam ψ₀` when `ψ₀ ∈ X_{1/2 - c}` (`c > 0`). -/
theorem approximation_dnlsFlow {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {c : ℝ} (hc : 0 < c) {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c))
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ s ∈ Icc 0 T, ∀ x ∈ latticeBall d 0 k,
      ‖dnlsFlow α lam ψ₀ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε := by
  have hψ₀_half : ψ₀ ∈ powerLawSpace d (1 / 2) := powerLawSpace_mono (by linarith) hψ₀
  obtain ⟨σ, _, _, _, hσ, hlim, _, _, _⟩ :=
    (exists_dnlsFlow_spec ⟨ℓ, hα_range⟩ hα_even lam hψ₀_half).choose_spec
  rw [dnlsFlow_eq_witness ⟨ℓ, hα_range⟩ hα_even lam hψ₀_half]
  exact approximation_of_limit hα_even hα_range lam hc hψ₀ hσ hlim hT k hε

/-- Main well-posedness and finite-box approximation theorem (`Theorem 2.6`) for the infinite
discrete nonlinear Schrödinger equation on `ℤ^d` with initial datum `ψ₀ ∈ X_{1/2 - c}` (`c > 0`):
the canonical forward semigroup `(φ_t)_{t ≥ 0}` (`dnlsFlow`) preserves `X_{1/2 - c}`, produces
the unique global DNLS solution locally bounded in `X_{1/2}` (or in any `U_q` for
`0 < q < 1/(4ℓ)`), is uniformly approximated on every compact space-time cylinder `[0, T] × Λ_k`
by periodic box truncations, and converges pointwise everywhere on `[0, ∞) × ℤ^d` (`Remark 6.2`). -/
theorem existence_uniqueness_approximation {d ℓ : ℕ} {α : (Fin d → ℤ) → ℝ}
    (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α) (lam : ℝ)
    {c : ℝ} (hc : 0 < c) {ψ₀ : (Fin d → ℤ) → ℂ} (hψ₀ : ψ₀ ∈ powerLawSpace d (1 / 2 - c)) :
    let ψ := dnlsFlow α lam ψ₀
    let ℓ' : ℕ := max ℓ 1
    (dnlsFlow α lam ψ₀ 0 = ψ₀) ∧
    (∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      dnlsFlow α lam ψ₀ (s + t) = dnlsFlow α lam (dnlsFlow α lam ψ₀ s) t) ∧
    (∀ t ≥ 0, ψ t ∈ powerLawSpace d (1 / 2 - c)) ∧
    IsSolution α lam ψ₀ ψ ∧
    (∀ φ : ℝ → (Fin d → ℤ) → ℂ, IsSolution α lam ψ₀ φ →
      (∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        φ t ∈ powerLawSpace d (1 / 2) ∧ powerLawNorm d (1 / 2) (φ t) ≤ M) →
      ∀ t ≥ 0, φ t = ψ t) ∧
    (∀ φ : ℝ → (Fin d → ℤ) → ℂ, IsSolution α lam ψ₀ φ →
      (∃ q ∈ Ioo 0 (1 / (4 * (ℓ' : ℝ))), ∀ T : ℝ, 0 ≤ T →
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, φ t ∈ expSpace d q ∧ expNorm d q (φ t) ≤ M) →
      ∀ t ≥ 0, φ t = ψ t) ∧
    (∀ {T : ℝ}, 0 ≤ T → ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ s ∈ Icc 0 T, ∀ x ∈ latticeBall d 0 k,
        ‖ψ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ x : Fin d → ℤ,
      Tendsto (fun L ↦ finiteTruncTrajectory α lam ψ₀ L t x) atTop (𝓝 (ψ t x))) := by
  intro ψ ℓ'
  have hℓ' : 0 < ℓ' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ℓ 1)
  have hα' : HasInteractionRange ℓ' α := hα_range.mono (le_max_left ℓ 1)
  have hψ₀_half : ψ₀ ∈ powerLawSpace d (1 / 2) := powerLawSpace_mono (by linarith) hψ₀
  refine ⟨dnlsFlow_zero α lam ψ₀,
    fun hs ht ↦ dnlsFlow_add hα_even hα_range lam hψ₀_half hs ht,
    fun t ht ↦ (dnlsFlow_mem_powerLawSpace hα_even hα' hℓ' lam hψ₀_half hψ₀ ht).1,
    isSolution_dnlsFlow hα_even hα_range lam hψ₀_half,
    fun φ hφ hbdd ↦ eq_dnlsFlow_of_isSolution_powerLaw hα_even hα_range lam hψ₀_half hφ hbdd,
    fun φ hφ ⟨q, hq, hbdd⟩ ↦
      eq_dnlsFlow_of_isSolution_expBounded hα_even hα' hℓ' lam hψ₀_half hφ hq hbdd,
    fun {_T} hT k {_ε} hε ↦ approximation_dnlsFlow hα_even hα_range lam hc hψ₀ hT k hε,
    ?_⟩
  exact tendsto_finiteTruncTrajectory_of_approx
    (fun {_T} hT k {_ε} hε ↦ approximation_dnlsFlow hα_even hα_range lam hc hψ₀ hT k hε)

/-- Combined random-data global well-posedness and finite-box approximation (`Theorem 2.6`
combined with `Theorem 7.3`): for every centered translation-invariant Gaussian measure on
`ℂ^{ℤ^d}`, every 1D microcanonical measure (`λ > 0`), and every 1D grand canonical Gibbs measure
(`λ > 0`), almost every initial configuration `ψ₀` lies in `X_{1/2 - c}` (`c ∈ (0, 1/4)`) and
generates the unique global DNLS trajectory `dnlsFlow α lam ψ₀` uniformly approximated on compacts
by `finiteTruncTrajectory α lam ψ₀ L`. -/
theorem almost_sure_existence_uniqueness_approximation {d ℓ : ℕ} [NeZero d]
    {α : (Fin d → ℤ) → ℝ} (hα_even : Function.Even α) (hα_range : HasInteractionRange ℓ α)
    (lam : ℝ) {μ : ProbabilityMeasure ((Fin d → ℤ) → ℂ)} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (1 / 4))
    (hμ : IsCenteredTranslationInvariantGaussian μ.toMeasure ∨
      (∃ (hd : d = 1) (ℓ_m : ℕ) (α_m : (Fin 1 → ℤ) → ℝ) (lam_m ρE ρN : ℝ),
        0 < lam_m ∧ HasInteractionRange ℓ_m α_m ∧
          IsMicrocanonicalMeasure α_m lam_m ρE ρN (hd ▸ μ)) ∨
      (∃ (hd : d = 1) (ℓ_g : ℕ) (α_g : (Fin 1 → ℤ) → ℝ) (lam_g beta nu : ℝ),
        HasInteractionRange ℓ_g α_g ∧
          IsGrandCanonicalGibbsMeasure α_g lam_g beta nu (hd ▸ μ))) :
    ∀ᵐ ψ₀ ∂μ.toMeasure,
      ψ₀ ∈ powerLawSpace d (1 / 2 - c) ∧
      IsSolution α lam ψ₀ (dnlsFlow α lam ψ₀) ∧
      (∀ t ≥ 0, dnlsFlow α lam ψ₀ t ∈ powerLawSpace d (1 / 2 - c)) ∧
      (∀ {T : ℝ}, 0 ≤ T → ∀ (k : ℕ) {ε : ℝ}, 0 < ε →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ s ∈ Icc 0 T, ∀ x ∈ latticeBall d 0 k,
          ‖dnlsFlow α lam ψ₀ s x - finiteTruncTrajectory α lam ψ₀ L s x‖ < ε) := by
  refine (almost_sure_initial_data hc hμ).mono fun ψ₀ hψ₀ ↦ ?_
  obtain ⟨_, _, hmem, hsol, _, _, happrox, _⟩ :=
    existence_uniqueness_approximation hα_even hα_range lam hc.1 hψ₀
  exact ⟨hψ₀, hsol, hmem, happrox⟩

end Papers.arxiv_2303_06325
