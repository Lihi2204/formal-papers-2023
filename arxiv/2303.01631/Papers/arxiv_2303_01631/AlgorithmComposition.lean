module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqiao Han, Ashkan Jasour, Brian Williams,
   "Real-Time Tube-Based Non-Gaussian Risk Bounded Motion Planning for Stochastic Nonlinear
   Systems in Uncertain Environments via Motion Primitives", arXiv:2303.01631 (v2),
   https://arxiv.org/abs/2303.01631. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour
public import Papers.arxiv_2303_01631.RiskBounds
public import Papers.arxiv_2303_01631.TubeVerification
public import Papers.arxiv_2303_01631.TubeConstruction
public import Papers.arxiv_2303_01631.OnlinePlanning

/-!
# End-to-End Offline-to-Online Pipeline Composition for Algorithm 1

This module composes the offline tube-construction certificates (`IsTubeContainmentValid` and
`IsDiscTubeContainmentValid`), multi-cycle conditional containment bounds
(`multiCycle_tube_containment_ge_of_cond`), and online SOS primitive selection
(`algorithm1_onlineSelection_soundness`, `algorithm1_closedLoop_soundness_of_div`) into end-to-end
closed-loop safety guarantees for Algorithm 1 of Han, Jasour, and Williams (`arXiv:2303.01631v2`).

## Main declarations

- `Papers.«arxiv-2303.01631».algorithm1_offlineToOnline_soundness_of_valid`: full `N`-cycle
  `K`-obstacle collision probability bound `≤ Δ` from horizon-wide validated tubes
  `IsTubeContainmentValid` and online minimum-cost SOS primitive selection.
- `Papers.«arxiv-2303.01631».algorithm1_offlineToOnline_soundness`: end-to-end composition from
  analytical Cantelli moment inequalities (`isTubeContainmentValid_of_cantelli_sq_le`) through
  online SOS primitive selection.
- `Papers.«arxiv-2303.01631».algorithm1_offlineDiscToOnline_soundness`: specialization to 2D
  isotropic disc tubes constructed via closed-form 2nd/4th positional error moments under total risk
  budget `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`.
- `Papers.«arxiv-2303.01631».algorithm1_offlineDiscToOnline_soundness_of_div`: per-obstacle
  threshold `Δ_o / K` variant under `(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`.

## Source correspondence

In `arXiv:2303.01631v2`, Section 3.6 (`sec/method/method_6_summary.tex`, Algorithm 1 `\label{algo}`
and `\eqref{eq:risk_allocation}`):
- Offline tube verification + online SOS primitive selection across `N ≤ M` cycles:
  `algorithm1_offlineToOnline_soundness_of_valid`, `algorithm1_offlineToOnline_soundness`,
  `algorithm1_offlineDiscToOnline_soundness`, `algorithm1_offlineDiscToOnline_soundness_of_div`.

## Formalization notes

The multi-cycle `N` and multi-obstacle `K` scaling factors from `RiskBounds.lean` and
`RiskContour.lean` are explicitly enforced in `hAlloc` and `Δ_o / K`.
-/

@[expose] public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set

section OfflineToOnlineComposition

/-- **Offline-to-Online Algorithm 1 Soundness from Validated Tubes**: composes horizon-wide
`IsTubeContainmentValid` per cycle, multi-cycle conditional containment
(`multiCycle_tube_containment_ge_of_cond`), and online SOS primitive selection
(`algorithm1_onlineSelection_soundness`) to bound the `N`-cycle `K`-obstacle collision probability
by `Δ` under `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem algorithm1_offlineToOnline_soundness_of_valid {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Fin (T + 1) → Ω_x → EuclideanSpace ℝ (Fin n))
    (hX : ∀ c < N, ∀ step : Fin (T + 1), Measurable (X c step))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (tStep : ℕ → Fin (T + 1)) (t t₀ tf : ℕ → ℝ)
    (ht_step : ∀ c < N, t c = ((tStep c : ℝ) / T))
    (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (feasible : ℕ → Fin L → Prop) [∀ c, DecidablePred (feasible c)]
    (hImp : ∀ c < N, ∀ k : Fin L, feasible c k →
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o (t₀ c) (tf c))
    (k_c : ℕ → Fin L)
    (hsel : ∀ c < N, selectBestFeasiblePrimitive (feasible c) lib.cost = some (k_c c))
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hValid : ∀ c < N,
      IsTubeContainmentValid P_x (X c) (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        Δ_tube)
    (hCond : ∀ c < N,
      P_x.real {ω_x | X c (tStep c) ω_x ∈
          ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)} *
        P_x.real (⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈
            ellipsoidTube (lib.shapeMatrices (k_c j)) (lib.trajectories (k_c j)) (t j)}) ≤
      P_x.real ({ω_x | X c (tStep c) ω_x ∈
          ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)} ∩
        ⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈
            ellipsoidTube (lib.shapeMatrices (k_c j)) (lib.trajectories (k_c j)) (t j)})) :
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
          {ω : Ω_x × Ω_w | X c (tStep c) ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      Δ := by
  let E : ℕ → Set Ω_x := fun c ↦
    {ω_x | X c (tStep c) ω_x ∈
      ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)}
  have hCont : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, E c) := by
    refine multiCycle_tube_containment_ge_of_cond P_x N E hΔ1 fun c hc ↦ ?_
    have hMarg : 1 - Δ_tube ≤ P_x.real (E c) := by
      have hv := (isTubeContainmentValid_iff P_x (X c)
        (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_tube).mp
        (hValid c hc) (tStep c)
      rwa [← ht_step c hc] at hv
    exact (mul_le_mul_of_nonneg_right hMarg measureReal_nonneg).trans (hCond c hc)
  exact algorithm1_onlineSelection_soundness P_x P_w hNM lib
    (fun c ω_x ↦ X c (tStep c) ω_x) (fun c hc ↦ hX c hc (tStep c))
    w hw p t t₀ tf ht hΔo hΔ0 hΔ1 feasible hImp k_c hsel hAlloc hmom hpos hCont

/-- **End-to-End Offline-to-Online Algorithm 1 Soundness**: composes offline analytical Cantelli
tube verification (`isTubeContainmentValid_of_cantelli_sq_le` and `IsTubeContainmentValid`),
multi-cycle conditional containment (`multiCycle_tube_containment_ge_of_cond`), and online SOS
primitive selection (`algorithm1_onlineSelection_soundness`) to bound the `N`-cycle `K`-obstacle
collision probability by `Δ` under `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem algorithm1_offlineToOnline_soundness {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L n m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary n m T L)
    (X : ℕ → Fin (T + 1) → Ω_x → EuclideanSpace ℝ (Fin n))
    (hX : ∀ c < N, ∀ step : Fin (T + 1), Measurable (X c step))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin n ⊕ Fin d ⊕ Unit) ℝ)
    (tStep : ℕ → Fin (T + 1)) (t t₀ tf : ℕ → ℝ)
    (ht_step : ∀ c < N, t c = ((tStep c : ℝ) / T))
    (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ0 : 0 ≤ Δ_tube) (hΔ1 : Δ_tube ≤ 1)
    (feasible : ℕ → Fin L → Prop) [∀ c, DecidablePred (feasible c)]
    (hImp : ∀ c < N, ∀ k : Fin L, feasible c k →
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o (t₀ c) (tf c))
    (k_c : ℕ → Fin L)
    (hsel : ∀ c < N, selectBestFeasiblePrimitive (feasible c) lib.cost = some (k_c c))
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hz : ∀ c < N, ∀ step : Fin (T + 1),
      MemLp (tubeDeviationRV (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        ((step : ℝ) / T) (X c step)) 2 P_x)
    (hmean : ∀ c < N, ∀ step : Fin (T + 1),
      (∫ ω_x, tubeDeviationRV (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        ((step : ℝ) / T) (X c step) ω_x ∂P_x) ≤ 0)
    (hsq_pos : ∀ c < N, ∀ step : Fin (T + 1),
      0 < ∫ ω_x, tubeDeviationRV (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        ((step : ℝ) / T) (X c step) ω_x ^ 2 ∂P_x)
    (hsq_le : ∀ c < N, ∀ step : Fin (T + 1),
      (1 - Δ_tube) * (∫ ω_x, tubeDeviationRV (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        ((step : ℝ) / T) (X c step) ω_x ^ 2 ∂P_x) ≤
      (∫ ω_x, tubeDeviationRV (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        ((step : ℝ) / T) (X c step) ω_x ∂P_x) ^ 2)
    (hCond : ∀ c < N,
      P_x.real {ω_x | X c (tStep c) ω_x ∈
          ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)} *
        P_x.real (⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈
            ellipsoidTube (lib.shapeMatrices (k_c j)) (lib.trajectories (k_c j)) (t j)}) ≤
      P_x.real ({ω_x | X c (tStep c) ω_x ∈
          ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)} ∩
        ⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈
            ellipsoidTube (lib.shapeMatrices (k_c j)) (lib.trajectories (k_c j)) (t j)})) :
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
          {ω : Ω_x × Ω_w | X c (tStep c) ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      Δ := by
  have hValid : ∀ c < N,
      IsTubeContainmentValid P_x (X c) (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c))
        Δ_tube := fun c hc ↦
    isTubeContainmentValid_of_cantelli_sq_le P_x (X c)
      (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) Δ_tube
      (fun step ↦ measurableSet_mem_ellipsoidTube (hX c hc step) _ _ _)
      (hz c hc) (hmean c hc) (hsq_pos c hc) (hsq_le c hc)
  exact algorithm1_offlineToOnline_soundness_of_valid P_x P_w hNM lib X hX w hw p
    tStep t t₀ tf ht_step ht hΔo hΔ0 hΔ1 feasible hImp k_c hsel hAlloc hmom hpos hValid hCond

private lemma multiCycle_discTube_containment_ge {Ω_x : Type*} [MeasurableSpace Ω_x]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x]
    {N L m T : ℕ} (lib : PrimitiveLibrary 2 m T L)
    (X : ℕ → Fin (T + 1) → Ω_x → EuclideanSpace ℝ (Fin 2))
    (tStep : ℕ → Fin (T + 1)) (t : ℕ → ℝ) (k_c : ℕ → Fin L)
    (r : Fin L → ℝ) {Δ_tube : ℝ} (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1)
    (hr : ∀ c < N, 0 < r (k_c c))
    (hShape : ∀ c < N, lib.shapeMatrices (k_c c) =
      (r (k_c c) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (ht_step : ∀ c < N, t c = ((tStep c : ℝ) / T))
    (hLp : ∀ c < N, ∀ step : Fin (T + 1),
      MemLp (fun ω_x ↦
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) 2 P_x)
    (hmomTube : ∀ c < N, ∀ step : Fin (T + 1),
      (∫ ω_x,
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2 ∂P_x) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube * variance (fun ω_x ↦
          ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) P_x) <
        r (k_c c) ^ 2)
    (hCond : ∀ c < N,
      P_x.real {ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} *
        P_x.real (⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)}) ≤
      P_x.real ({ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} ∩
        ⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)})) :
    (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N,
      {ω_x | X c (tStep c) ω_x ∈
        ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)}) := by
  have hDiscValid : ∀ c < N,
      IsDiscTubeContainmentValid P_x (X c) (lib.trajectories (k_c c)) (r (k_c c)) Δ_tube :=
    fun c hc ↦ isDiscTubeContainmentValid_of_moments P_x (X c) (lib.trajectories (k_c c))
      hΔ_pos hΔ_le (hr c hc) (hLp c hc) (hmomTube c hc)
  let E : ℕ → Set Ω_x := fun c ↦
    {ω_x | X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)}
  have hContDisc : (1 - Δ_tube) ^ N ≤ P_x.real (⋂ c ∈ Finset.range N, E c) := by
    refine multiCycle_tube_containment_ge_of_cond P_x N E hΔ_le fun c hc ↦ ?_
    have hMarg : 1 - Δ_tube ≤ P_x.real (E c) := by
      have hv := (isDiscTubeContainmentValid_iff P_x (X c)
        (lib.trajectories (k_c c)) (r (k_c c)) Δ_tube).mp (hDiscValid c hc) (tStep c)
      rwa [← ht_step c hc] at hv
    exact (mul_le_mul_of_nonneg_right hMarg measureReal_nonneg).trans (hCond c hc)
  have hSetEq : (⋂ c ∈ Finset.range N, E c) =
      ⋂ c ∈ Finset.range N, {ω_x | X c (tStep c) ω_x ∈
        ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) (t c)} := by
    refine Set.iInter₂_congr fun c hc ↦ ?_
    have hcN : c < N := Finset.mem_range.mp hc
    simp only [E]
    rw [discTube_eq_ellipsoidTube (lib.trajectories (k_c c)) (hr c hcN) (t c), ← hShape c hcN]
  rwa [hSetEq] at hContDisc

/-- **Offline-to-Online 2D Disc-Tube Algorithm 1 Soundness (Multi-Obstacle Budget)**: specializes
offline closed-form 2nd/4th-moment disc tube verification (`isDiscTubeContainmentValid_of_moments`
and `discTube_eq_ellipsoidTube`) into `algorithm1_onlineSelection_soundness` on
`EuclideanSpace ℝ (Fin 2)` under `(M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem algorithm1_offlineDiscToOnline_soundness {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary 2 m T L)
    (X : ℕ → Fin (T + 1) → Ω_x → EuclideanSpace ℝ (Fin 2))
    (tStep : ℕ → Fin (T + 1)) (hX : ∀ c < N, Measurable (X c (tStep c)))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin 2 ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ)
    (ht_step : ∀ c < N, t c = ((tStep c : ℝ) / T))
    (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1)
    (feasible : ℕ → Fin L → Prop) [∀ c, DecidablePred (feasible c)]
    (hImp : ∀ c < N, ∀ k : Fin L, feasible c k →
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) Δ_o (t₀ c) (tf c))
    (k_c : ℕ → Fin L)
    (hsel : ∀ c < N, selectBestFeasiblePrimitive (feasible c) lib.cost = some (k_c c))
    (r : Fin L → ℝ) (hr : ∀ c < N, 0 < r (k_c c))
    (hShape : ∀ c < N, lib.shapeMatrices (k_c c) =
      (r (k_c c) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hAlloc : (M : ℝ) * (K : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hLp : ∀ c < N, ∀ step : Fin (T + 1),
      MemLp (fun ω_x ↦
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) 2 P_x)
    (hmomTube : ∀ c < N, ∀ step : Fin (T + 1),
      (∫ ω_x,
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2 ∂P_x) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube * variance (fun ω_x ↦
          ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) P_x) <
        r (k_c c) ^ 2)
    (hCond : ∀ c < N,
      P_x.real {ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} *
        P_x.real (⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)}) ≤
      P_x.real ({ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} ∩
        ⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)})) :
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
          {ω : Ω_x × Ω_w | X c (tStep c) ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      Δ := by
  have hCont := multiCycle_discTube_containment_ge P_x lib X tStep t k_c r hΔ_pos hΔ_le
    hr hShape ht_step hLp hmomTube hCond
  exact algorithm1_onlineSelection_soundness P_x P_w hNM lib
    (fun c ω_x ↦ X c (tStep c) ω_x) hX w hw p t t₀ tf ht hΔo hΔ_pos.le hΔ_le feasible hImp k_c
    hsel hAlloc hmom hpos hCont

/-- **Offline-to-Online 2D Disc-Tube Algorithm 1 Soundness (Per-Obstacle Budget `Δ_o / K`)**:
specializes offline closed-form 2nd/4th-moment disc tube verification into
`algorithm1_closedLoop_soundness_of_div` on `EuclideanSpace ℝ (Fin 2)` under the per-obstacle
budget `(M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ`. -/
theorem algorithm1_offlineDiscToOnline_soundness_of_div {Ω_x Ω_w : Type*}
    [MeasurableSpace Ω_x] [MeasurableSpace Ω_w]
    (P_x : Measure Ω_x) [IsProbabilityMeasure P_x] (P_w : Measure Ω_w) [IsProbabilityMeasure P_w]
    {N M K L m d T : ℕ} (hNM : N ≤ M) (lib : PrimitiveLibrary 2 m T L)
    (X : ℕ → Fin (T + 1) → Ω_x → EuclideanSpace ℝ (Fin 2))
    (tStep : ℕ → Fin (T + 1)) (hX : ∀ c < N, Measurable (X c (tStep c)))
    (w : ℕ → Fin K → Ω_w → Fin d → ℝ) (hw : ∀ c < N, ∀ i : Fin K, Measurable (w c i))
    (p : ℕ → Fin K → MvPolynomial (Fin 2 ⊕ Fin d ⊕ Unit) ℝ)
    (t t₀ tf : ℕ → ℝ)
    (ht_step : ∀ c < N, t c = ((tStep c : ℝ) / T))
    (ht : ∀ c < N, t c ∈ Set.Icc (t₀ c) (tf c))
    {Δ_tube Δ_o Δ : ℝ} (hΔo : 0 ≤ Δ_o) (hΔ_pos : 0 < Δ_tube) (hΔ_le : Δ_tube ≤ 1)
    (feasible : ℕ → Fin L → Prop) [∀ c, DecidablePred (feasible c)]
    (hImp : ∀ c < N, ∀ k : Fin L, feasible c k →
      IsJointSOSTubeCertificate (fun i ↦ secondMomentPoly P_w (w c i) (p c i))
        (fun i ↦ firstMomentPoly P_w (w c i) (p c i))
        (lib.shapeMatrices k) (lib.trajectories k) (Δ_o / K) (t₀ c) (tf c))
    (k_c : ℕ → Fin L)
    (hsel : ∀ c < N, selectBestFeasiblePrimitive (feasible c) lib.cost = some (k_c c))
    (r : Fin L → ℝ) (hr : ∀ c < N, 0 < r (k_c c))
    (hShape : ∀ c < N, lib.shapeMatrices (k_c c) =
      (r (k_c c) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hAlloc : (M : ℝ) * Δ_o + (M : ℝ) * Δ_tube ≤ Δ)
    (hmom : ∀ c < N, ∀ (i : Fin K) (β : Fin d →₀ ℕ), β.degree ≤ 2 * (p c i).totalDegree →
      Integrable (fun ω_w ↦ ∏ j : Fin d, w c i ω_w j ^ β j) P_w)
    (hpos : ∀ c < N, ∀ i : Fin K, ∀ s ∈ Set.Icc (t₀ c) (tf c),
      ∀ x ∈ ellipsoidTube (lib.shapeMatrices (k_c c)) (lib.trajectories (k_c c)) s,
        0 < evalStateTimePoly (secondMomentPoly P_w (w c i) (p c i)) x s)
    (hLp : ∀ c < N, ∀ step : Fin (T + 1),
      MemLp (fun ω_x ↦
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) 2 P_x)
    (hmomTube : ∀ c < N, ∀ step : Fin (T + 1),
      (∫ ω_x,
        ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2 ∂P_x) +
        Real.sqrt ((1 - Δ_tube) / Δ_tube * variance (fun ω_x ↦
          ‖X c step ω_x - evalPolyTraj (lib.trajectories (k_c c)) ((step : ℝ) / T)‖ ^ 2) P_x) <
        r (k_c c) ^ 2)
    (hCond : ∀ c < N,
      P_x.real {ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} *
        P_x.real (⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)}) ≤
      P_x.real ({ω_x |
          X c (tStep c) ω_x ∈ discTube (lib.trajectories (k_c c)) (r (k_c c)) (t c)} ∩
        ⋂ j ∈ Finset.range c,
          {ω_x | X j (tStep j) ω_x ∈ discTube (lib.trajectories (k_c j)) (r (k_c j)) (t j)})) :
    (P_x.prod P_w).real
        (⋃ c ∈ Finset.range N, ⋃ i : Fin K,
          {ω : Ω_x × Ω_w | X c (tStep c) ω.1 ∈ obstacleSet (p c i) (w c i ω.2) (t c)}) ≤
      Δ := by
  have hCont := multiCycle_discTube_containment_ge P_x lib X tStep t k_c r hΔ_pos hΔ_le
    hr hShape ht_step hLp hmomTube hCond
  exact algorithm1_closedLoop_soundness_of_div P_x P_w hNM lib
    (fun c ω_x ↦ X c (tStep c) ω_x) hX w hw p t t₀ tf ht k_c
    hΔo hΔ_pos.le hΔ_le hAlloc hmom
    (fun c hc ↦ hImp c hc (k_c c) (selectBestFeasiblePrimitive_feasible (hsel c hc)))
    hpos hCont

end OfflineToOnlineComposition

end Papers.arxiv_2303_01631
