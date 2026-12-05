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
public import Papers.arxiv_2303_01631.MotionPrimitives
public import Papers.arxiv_2303_01631.RiskContour
public import Papers.arxiv_2303_01631.RiskBounds
public import Papers.arxiv_2303_01631.TubeVerification
public import Papers.arxiv_2303_01631.TubeConstruction

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Discrepancy Counterexample Suite for `arXiv:2303.01631v2`

This module provides a consolidated suite of Lean counterexamples and repaired safety certificates
for the five compiled-source discrepancies identified in Han, Jasour, and Williams
(`arXiv:2303.01631v2`), all proved on canonical `Mathlib` and `TauCeti` carriers under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.01631».erratum1_sos_sign_witness`: counterexample to the unnegated
  second-moment SOS equation in `\eqref{SOS_t_Cond1}` (`sec/method/method_2_tube_verification.tex`),
  showing unnegated SOS satisfaction alongside obstacle containment failure, absence of any
  repaired `IsSOSTubeCertificate` on the colliding nominal trajectory, and valid SOS certification
  on the safe shifted trajectory.
- `Papers.«arxiv-2303.01631».erratum2_disc_exponent_witness`: counterexample to the 2D disc-tube
  parameterization `\phi = r^{-1}` in `\eqref{eq:quad_tube}`
  (`sec/method/method_4_tube_construction.tex`), showing equality with `discTube` if and only if
  `r = 1`, failure of inclusion at `r = 2`, spurious inclusion at `r = 1 / 2`, and exact equality
  with `Q = (r ^ 2)⁻¹ • I₂`.
- `Papers.«arxiv-2303.01631».erratum3_multicycle_factor_N_witness`: counterexample to the missing
  cycle-count factor `N` in `\eqref{eq:N_cycle_bound_1}`--`\eqref{eq:risk_allocation}`
  (`sec/method/method_6_summary.tex`), together with the repaired `N * Δ_o + N * Δ_tube` bound.
- `Papers.«arxiv-2303.01631».erratum4_multiobstacle_missing_factor_M`: counterexample to the
  missing obstacle-count factor `M` in multi-obstacle risk contours
  (`sec/method/method_1_risk_contour.tex`), together with the repaired `M * Δ` union bound and
  `Δ / M` per-obstacle scaling.
- `Papers.«arxiv-2303.01631».erratum5_multicycle_unconditional_tube_counterexample`: counterexample
  to the unconditional product identity `\mathrm{Prob}(A_N) = \mathrm{Prob}(\mathbf{x}_t \in
  \mathcal{Q}(\bar{\mathbf{x}}(t)))^N` across correlated rollout cycles
  (`sec/method/method_6_summary.tex`, line 24), together with restoration via
  `multiCycle_tube_containment_ge_of_cond`.

## Source correspondence

Each theorem corresponds 1-to-1 with an entry in `README.md#formalization-notes` and the
compiled LaTeX sources of `arXiv:2303.01631v2`.
-/

@[expose] public section

namespace Papers.arxiv_2303_01631

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix

section SourceErrataSuite

private lemma rademacher_real_eq_half_of_singleton_bounds {S : Set ℝ} {a b : ℝ} (hab : a ≠ b)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) (hIn : a ∈ S) (hOut : b ∉ S) :
    TauCeti.Probability.rademacherMeasure.real S = 1 / 2 := by
  let P := TauCeti.Probability.rademacherMeasure
  have haAtom : P.real {a} = 1 / 2 := by
    rw [Measure.real]
    rcases ha with rfl | rfl <;>
      · rw [TauCeti.Probability.rademacherMeasure_singleton]
        norm_num
  have hbCompl : P.real ({b}ᶜ) = 1 / 2 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton b), Measure.real]
    rcases hb with rfl | rfl <;>
      · rw [TauCeti.Probability.rademacherMeasure_singleton]
        norm_num
  have hSub1 : {a} ⊆ S := Set.singleton_subset_iff.mpr hIn
  have hSub2 : S ⊆ {b}ᶜ := fun ω hω heq ↦ hOut (Set.mem_singleton_iff.mp heq ▸ hω)
  have hLo := measureReal_mono hSub1 (measure_ne_top P _)
  have hHi := measureReal_mono hSub2 (measure_ne_top P _)
  linarith

private lemma rademacher_real_pair_neg_one_one :
    TauCeti.Probability.rademacherMeasure.real {(-1 : ℝ), (1 : ℝ)} = 1 := by
  have hDisj : Disjoint {(-1 : ℝ)} {(1 : ℝ)} :=
    (Set.disjoint_singleton (a := (-1 : ℝ)) (b := (1 : ℝ))).mpr (by norm_num)
  rw [← Set.singleton_union, measureReal_union hDisj (MeasurableSet.singleton _),
    Measure.real, TauCeti.Probability.rademacherMeasure_singleton,
    Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
  norm_num

/-- **Erratum 1 Witness (Unnegated Second Moment in `SOS_t_Cond1`)**: on the unit-disc obstacle
`p(x, y, w, t) = x ^ 2 + y ^ 2 - 1` with `traj = 0`, `Q = 4 • 1` on `[0, 1]`, and `Δ = 1 / 10`:
1. The unnegated SOS equations hold while `ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t`
   fails for every `t ∈ [0, 1]` (`erratum_unsigned_sos_tube_counterexample`);
2. No negated `IsSOSTubeCertificate` exists on `(Q, traj)`;
3. On the shifted trajectory `trajSafe(t) = (2 + t, 0)`, `IsSOSTubeCertificate` holds and
   certifies `ellipsoidTube Q trajSafe t ⊆ riskContour μ w pSafe (1 / 10) t`. -/
theorem erratum1_sos_sign_witness :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let p : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
      MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 - 1
    let traj : PolyTrajectory 2 := 0
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∃ σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ : MvPolynomial (Unit ⊕ Fin 2) ℝ,
      IsSumSq σ₀ ∧ IsSumSq σ₁ ∧ IsSumSq σ₂ ∧ IsSumSq σ₃ ∧ IsSumSq σ₄ ∧ IsSumSq σ₅ ∧
      tubeSubstHom traj (firstMomentPoly μ w p) ^ 2 -
          MvPolynomial.C (1 - (1 : ℝ) / 10) * tubeSubstHom traj (secondMomentPoly μ w p) =
        σ₀ + σ₁ * timeIntervalPoly (n := 2) 0 1 + σ₂ * ellipsoidGenPoly Q ∧
      tubeSubstHom traj (firstMomentPoly μ w p) =
        σ₃ + σ₄ * timeIntervalPoly (n := 2) 0 1 + σ₅ * ellipsoidGenPoly Q) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (ellipsoidTube Q traj t ⊆ riskContour μ w p (1 / 10) t)) ∧
    ¬ IsSOSTubeCertificate (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj (1 / 10) 0 1 ∧
    (let wSafe : ℝ → Fin 1 → ℝ := fun ω _ ↦ (7 + ω) / 20
     let pSafe : MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ :=
       MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 -
         MvPolynomial.X (Sum.inr (Sum.inl 0)) ^ 2
     let trajSafe : PolyTrajectory 2 := ![Polynomial.X + Polynomial.C 2, 0]
     IsSOSTubeCertificate (secondMomentPoly μ wSafe pSafe) (firstMomentPoly μ wSafe pSafe)
       Q trajSafe (1 / 10) 0 1 ∧
     ∀ t ∈ Set.Icc (0 : ℝ) 1,
       ellipsoidTube Q trajSafe t ⊆ riskContour μ wSafe pSafe (1 / 10) t) := by
  intro μ w p traj Q
  obtain ⟨hUnneg, hFail⟩ := erratum_unsigned_sos_tube_counterexample
  have hNoNeg : ¬ IsSOSTubeCertificate
      (secondMomentPoly μ w p) (firstMomentPoly μ w p) Q traj (1 / 10) 0 1 := by
    intro hsos
    have hmom1 : ∀ β : Fin 1 →₀ ℕ, β.degree ≤ p.totalDegree →
        Integrable (fun ω ↦ ∏ j : Fin 1, w ω j ^ β j) μ := fun _ _ ↦ by simp [w]
    obtain ⟨_, _, _, σ₃, σ₄, σ₅, _, _, _, hσ₃, hσ₄, hσ₅, _, eq₂⟩ := hsos
    have hx0 : evalPolyTraj traj 0 ∈ ellipsoidTube Q traj 0 :=
      evalPolyTraj_mem_ellipsoidTube Q traj 0
    have hNeg := evalStateTimePoly_nonneg_on_ellipsoidTube_of_sos
      (-firstMomentPoly μ w p) Q traj 0 1 σ₃ σ₄ σ₅ hσ₃ hσ₄ hσ₅
      (by simpa [map_neg] using eq₂) 0 (by simp) (evalPolyTraj traj 0) hx0
    rw [evalStateTimePoly_neg,
      evalStateTimePoly_firstMomentPoly μ w p (evalPolyTraj traj 0) 0 hmom1] at hNeg
    have heval : ∀ ω : ℝ, negObstacleRV p w (evalPolyTraj traj 0) 0 ω = 1 := by
      intro ω
      rw [negObstacleRV_apply, evalObstaclePoly_def]
      simp [p, traj, evalPolyTraj_zero]
    simp_rw [heval, integral_const, probReal_univ, one_smul] at hNeg
    norm_num at hNeg
  obtain ⟨_, _, hsosSafe, hsubSafe⟩ := nonvacuous_sosTubeCertificate_moving_disc
  exact ⟨hUnneg, hFail, hNoNeg, hsosSafe, fun t ht ↦ (hsubSafe t ht).2⟩

/-- **Erratum 2 Witness (Disc Tube Parameter Exponent `φ = r⁻¹` vs `Q = r⁻² • I₂`)**:
1. `ellipsoidTube (r⁻¹ • 1) traj t = discTube traj r t ↔ r = 1` for all `0 < r`;
2. At `r = 2 > 1`, `(2, 0) ∈ discTube 0 2 0` and `(2, 0) ∈ ellipsoidTube ((2 ^ 2)⁻¹ • 1) 0 0`
   while `(2, 0) ∉ ellipsoidTube ((2 : ℝ)⁻¹ • 1) 0 0`;
3. At `r = 1 / 2 < 1`, `(1 / √2, 0) ∈ ellipsoidTube ((1 / 2 : ℝ)⁻¹ • 1) 0 0` while
   `(1 / √2, 0) ∉ discTube 0 (1 / 2) 0`, whereas `discTube 0 r 0` equals
   `ellipsoidTube ((r ^ 2)⁻¹ • 1) 0 0` for every `0 < r`. -/
theorem erratum2_disc_exponent_witness :
    (∀ (traj : PolyTrajectory 2) {r : ℝ} (_hr : 0 < r) (t : ℝ),
      ellipsoidTube (r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t = discTube traj r t ↔ r = 1) ∧
    (let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
     x₂ ∈ discTube 0 2 0 ∧
     x₂ ∈ ellipsoidTube (((2 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ∧
     x₂ ∉ ellipsoidTube ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0) ∧
    (let xHalf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 0]
     xHalf ∈ ellipsoidTube (((1 / 2 : ℝ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 ∧
     xHalf ∉ discTube 0 (1 / 2) 0) ∧
    (∀ (traj : PolyTrajectory 2) {r : ℝ} (_hr : 0 < r) (t : ℝ),
      discTube traj r t =
        ellipsoidTube ((r ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) traj t) := by
  refine ⟨fun traj {_} hr t ↦ erratum_discTube_inv_smul_one_iff_eq_one traj hr t,
    erratum_discTube_parameter_exponent_counterexample, ?_,
    fun traj {_} hr t ↦ discTube_eq_ellipsoidTube traj hr t⟩
  intro xHalf
  have hsqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm : ‖xHalf - evalPolyTraj (0 : PolyTrajectory 2) 0‖ ^ 2 = 1 / 2 := by
    rw [evalPolyTraj_zero, sub_zero, PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    simp only [xHalf, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine ⟨?_, ?_⟩
  · rw [mem_ellipsoidTube_smul_one_iff, hnorm]
    norm_num
  · rw [mem_discTube_iff, hnorm]
    norm_num

/-- **Erratum 3 Witness (Missing Cycle Factor `N` in Multi-Cycle Risk Bound)**:
1. For `N = 2` cycles, `Δ_tube = 0`, and `Δ_o = 1 / 2`, every cycle satisfies
   `P.real (C k ∩ E k) ≤ Δ_o` and `(1 - Δ_tube) ^ 2 ≤ P.real (⋂ j < 2, E j)`, yet
   `P.real (⋃ k < 2, C k) = 1 > 1 / 2 = Δ_o + (1 - (1 - Δ_tube) ^ 2)`
   (`erratum_multiCycle_missing_factor_N`);
2. The repaired bound `multiCycle_collision_prob_le` gives
   `P.real (⋃ k < 2, C k) ≤ 2 * (1 / 2) + 0 = 1`;
3. Scaling per-cycle obstacle risk to `Δ_o' = 1 / 4` on the diluted measure
   `Q = (1 / 2) • P + (1 / 2) • dirac 0` satisfies `2 * (1 / 4) + 2 * 0 ≤ 1 / 2` and restores
   `Q.real (⋃ k < 2, C' k) ≤ 1 / 2` via `multiCycle_collision_prob_le_of_riskAllocation`. -/
theorem erratum3_multicycle_factor_N_witness :
    let P := TauCeti.Probability.rademacherMeasure
    let C : ℕ → Set ℝ := fun k ↦ if k = 0 then {(1 : ℝ)} else {(-1 : ℝ)}
    let Δ_tube : ℝ := 0
    let Δ_o : ℝ := 1 / 2
    P.real (⋃ k ∈ Finset.range 2, C k) = 1 ∧
    Δ_o + (1 - (1 - Δ_tube) ^ 2) < P.real (⋃ k ∈ Finset.range 2, C k) ∧
    Δ_o + (2 : ℝ) * Δ_tube < P.real (⋃ k ∈ Finset.range 2, C k) ∧
    P.real (⋃ k ∈ Finset.range 2, C k) ≤ (2 : ℝ) * Δ_o + (1 - (1 - Δ_tube) ^ 2) ∧
    (let Q : Measure ℝ := (1 / 2 : ENNReal) • P + (1 / 2 : ENNReal) • Measure.dirac 0
     let C' : ℕ → Set ℝ := fun k ↦ if k = 0 then {(1 : ℝ)} else ∅
     Q.real (⋃ k ∈ Finset.range 2, C' k) ≤ 1 / 2) := by
  intro P C Δ_tube Δ_o
  let E : ℕ → Set ℝ := fun _ ↦ Set.univ
  obtain ⟨hE, hC, hCont, hColl, hUnion, hLt⟩ := erratum_multiCycle_missing_factor_N
  obtain ⟨hRep, _⟩ := multiCycle_collision_prob_le P 2 E C hE hC
    (by norm_num) (by norm_num) hCont hColl
  refine ⟨hUnion, hLt, ?_, hRep, ?_⟩
  · rw [hUnion]
    norm_num [Δ_o, Δ_tube]
  · intro Q C'
    have hQProb : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      simp only [Q, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.add_halves 1
    have hC' : ∀ k < 2, MeasurableSet (C' k) := by
      intro k _
      dsimp only [C']
      split_ifs
      · exact MeasurableSet.singleton _
      · exact MeasurableSet.empty
    have hContQ : (1 - Δ_tube) ^ 2 ≤ Q.real (⋂ j ∈ Finset.range 2, E j) := by
      have hUniv : (⋂ j ∈ Finset.range 2, E j) = Set.univ := by
        ext ω
        simp [E]
      rw [hUniv, probReal_univ]
      norm_num [Δ_tube]
    have hColl' : ∀ k < 2, Q.real (C' k ∩ E k) ≤ 1 / 4 := by
      intro k hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · have hInter : C' 0 ∩ E 0 = {(1 : ℝ)} := by
          ext ω
          simp [C', E]
        rw [hInter, Measure.real]
        simp only [Q, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ {(1 : ℝ)}), mul_zero, add_zero,
          ENNReal.toReal_mul]
        dsimp only [P]
        rw [TauCeti.Probability.rademacherMeasure_singleton]
        norm_num
      · have hInter : C' 1 ∩ E 1 = ∅ := by
          ext ω
          simp [C', E]
        rw [hInter, measureReal_empty]
        norm_num
    exact multiCycle_collision_prob_le_of_riskAllocation Q (N := 2) (M := 2) le_rfl E C' hE hC'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hContQ hColl'

private lemma rademacher_linear_moments (a b : ℝ) :
    (∫ ω : ℝ, (a * ω + b) ∂TauCeti.Probability.rademacherMeasure) = b ∧
    (∫ ω : ℝ, (a * ω + b) ^ 2 ∂TauCeti.Probability.rademacherMeasure) = a ^ 2 + b ^ 2 := by
  rw [TauCeti.Probability.integral_rademacherMeasure,
    TauCeti.Probability.integral_rademacherMeasure]
  exact ⟨by ring, by ring⟩

/-- **Erratum 4 Witness (Missing Obstacle Count Factor `M` in Multi-Obstacle Risk Contours)**:
for two genuine 2D polynomial obstacles
`p₀(x, y, w, t) = x ^ 2 + y ^ 2 + 1 - w` and `p₁(x, y, w, t) = x ^ 2 + y ^ 2 + 1 + w` over
`μ = TauCeti.Probability.rademacherMeasure` with `w _ ω _ = ω`:
1. At `x = (0, 0)`, each obstacle satisfies `E[g_i] = -1 < 0` and `E[g_i ^ 2] = 2 > 0`, placing
   `0 ∈ jointInnerRiskContour μ w p (1 / 2) t`;
2. Yet the joint collision probability is `μ.real {ω | ∃ i : Fin 2, 0 ∈ obstacleSet (p i) (w i ω) t}
   = 1 > 1 / 2` (matching the repaired union bound `jointCollision_measureReal_le` of
   `2 * (1 / 2) = 1`);
3. Enforcing per-obstacle threshold `Δ / 2 = 1 / 4` (verified at `xSafe = (1, 0)`) restores
   joint collision probability `≤ 1 / 2` via `jointCollision_measureReal_le_of_div`. -/
theorem erratum4_multiobstacle_missing_factor_M (t : ℝ) :
    let μ := TauCeti.Probability.rademacherMeasure
    let w : Fin 2 → ℝ → Fin 1 → ℝ := fun _ ω _ ↦ ω
    let p : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 1 ⊕ Unit) ℝ := fun i ↦
      if i = 0 then
        MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 +
          (1 - MvPolynomial.X (Sum.inr (Sum.inl 0)))
      else
        MvPolynomial.X (Sum.inl 0) ^ 2 + MvPolynomial.X (Sum.inl 1) ^ 2 +
          (1 + MvPolynomial.X (Sum.inr (Sum.inl 0)))
    let x : EuclideanSpace ℝ (Fin 2) := 0
    (∀ i : Fin 2, (∫ ω, negObstacleRV (p i) (w i) x t ω ∂μ) = -1) ∧
    (∀ i : Fin 2, (∫ ω, negObstacleRV (p i) (w i) x t ω ^ 2 ∂μ) = 2) ∧
    x ∈ jointInnerRiskContour μ w p (1 / 2) t ∧
    μ.real {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} = 1 ∧
    (1 / 2 : ℝ) < μ.real {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} ∧
    μ.real {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} ≤ ((2 : ℕ) : ℝ) * (1 / 2) ∧
    (let xSafe : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     xSafe ∈ jointInnerRiskContour μ w p ((1 / 2) / 2) t ∧
     μ.real {ω | ∃ i : Fin 2, xSafe ∈ obstacleSet (p i) (w i ω) t} ≤ 1 / 2) := by
  intro μ w p x
  have hVal0 : ∀ ω : ℝ, negObstacleRV (p 0) (w 0) x t ω = 1 * ω + (-1) := by
    intro ω
    rw [negObstacleRV_apply, evalObstaclePoly_def]
    simp [p, w, x]
    ring
  have hVal1 : ∀ ω : ℝ, negObstacleRV (p 1) (w 1) x t ω = (-1) * ω + (-1) := by
    intro ω
    rw [negObstacleRV_apply, evalObstaclePoly_def]
    simp [p, w, x]
  have hMean : ∀ i : Fin 2, (∫ ω, negObstacleRV (p i) (w i) x t ω ∂μ) = -1 := by
    intro i
    fin_cases i
    · change (∫ ω, negObstacleRV (p 0) (w 0) x t ω ∂μ) = -1
      simp_rw [hVal0]
      exact (rademacher_linear_moments 1 (-1)).1
    · change (∫ ω, negObstacleRV (p 1) (w 1) x t ω ∂μ) = -1
      simp_rw [hVal1]
      exact (rademacher_linear_moments (-1) (-1)).1
  have hSq : ∀ i : Fin 2, (∫ ω, negObstacleRV (p i) (w i) x t ω ^ 2 ∂μ) = 2 := by
    intro i
    fin_cases i
    · change (∫ ω, negObstacleRV (p 0) (w 0) x t ω ^ 2 ∂μ) = 2
      simp_rw [hVal0]
      rw [(rademacher_linear_moments 1 (-1)).2]
      norm_num
    · change (∫ ω, negObstacleRV (p 1) (w 1) x t ω ^ 2 ∂μ) = 2
      simp_rw [hVal1]
      rw [(rademacher_linear_moments (-1) (-1)).2]
      norm_num
  have hJointInner : x ∈ jointInnerRiskContour μ w p (1 / 2) t := by
    rw [mem_jointInnerRiskContour_iff]
    intro i
    rw [mem_innerRiskContour_iff, hMean i, hSq i]
    norm_num
  have hmom : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      MemLp (fun ω ↦ evalObstaclePoly (p i) y (w i ω) t) 2 μ := by
    intro i y
    refine memLp_evalObstaclePoly_of_moments μ (w i) (p i) y t fun β _ ↦ ?_
    have hprod : (fun ω ↦ ∏ j : Fin 1, w i ω j ^ β j) = fun ω ↦ ω ^ β 0 := by
      ext ω
      simp [w]
    rw [hprod]
    exact TauCeti.Probability.integrable_rademacherMeasure _
  have hJointProb : μ.real {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} = 1 := by
    have hSub : {(-1 : ℝ), (1 : ℝ)} ⊆
        {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} := by
      intro ω hω
      rcases hω with rfl | rfl
      · refine ⟨1, ?_⟩
        rw [mem_obstacleSet_iff, evalObstaclePoly_def]
        simp [p, w, x]
      · refine ⟨0, ?_⟩
        rw [mem_obstacleSet_iff, evalObstaclePoly_def]
        simp [p, w, x]
    have hMono := measureReal_mono hSub (measure_ne_top μ _)
    have hPair : μ.real {(-1 : ℝ), (1 : ℝ)} = 1 := rademacher_real_pair_neg_one_one
    have hLeOne : μ.real {ω | ∃ i : Fin 2, x ∈ obstacleSet (p i) (w i ω) t} ≤ 1 := by
      rw [← probReal_univ (μ := μ)]
      exact measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
    linarith
  have hRepBound := jointCollision_measureReal_le_of_mem_jointInnerRiskContour hmom hJointInner
  refine ⟨hMean, hSq, hJointInner, hJointProb, by linarith, hRepBound, ?_⟩
  intro xSafe
  have hValSafe0 : ∀ ω : ℝ, negObstacleRV (p 0) (w 0) xSafe t ω = 1 * ω + (-2) := by
    intro ω
    rw [negObstacleRV_apply, evalObstaclePoly_def]
    simp [p, w, xSafe]
    ring
  have hValSafe1 : ∀ ω : ℝ, negObstacleRV (p 1) (w 1) xSafe t ω = (-1) * ω + (-2) := by
    intro ω
    rw [negObstacleRV_apply, evalObstaclePoly_def]
    simp [p, w, xSafe]
    ring
  have hSafeInner : xSafe ∈ jointInnerRiskContour μ w p ((1 / 2) / 2) t := by
    rw [mem_jointInnerRiskContour_iff]
    intro i
    fin_cases i
    · change xSafe ∈ innerRiskContour μ (w 0) (p 0) ((1 / 2) / 2) t
      rw [mem_innerRiskContour_iff]
      simp_rw [hValSafe0]
      rw [(rademacher_linear_moments 1 (-2)).1, (rademacher_linear_moments 1 (-2)).2]
      norm_num
    · change xSafe ∈ innerRiskContour μ (w 1) (p 1) ((1 / 2) / 2) t
      rw [mem_innerRiskContour_iff]
      simp_rw [hValSafe1]
      rw [(rademacher_linear_moments (-1) (-2)).1, (rademacher_linear_moments (-1) (-2)).2]
      norm_num
  have hSafeRC := jointInnerRiskContour_subset_jointRiskContour hmom hSafeInner
  exact ⟨hSafeInner, jointCollision_measureReal_le_of_div (by norm_num)
    ((mem_jointRiskContour_iff μ w p ((1 / 2) / 2) t xSafe).mp hSafeRC)⟩

/-- **Erratum 5 Witness (Unconditional Multi-Cycle Tube Product Formula)**: on a genuine
2-cycle rollout `X` of `underwaterStep` over `P = TauCeti.Probability.rademacherMeasure` with
stationary nominal trajectory `traj = 0`, radius `r = 1 / 20`, and `Δ_tube = 1 / 2`:
1. Every individual cycle satisfies `1 - Δ_tube ≤ P.real {ω | X k ω ∈ discTube traj r (t k)}`
   (specifically `P.real (E 0) = 1 / 2` and `P.real (E 1) = 1 / 2`);
2. Yet `P.real (⋂ k ∈ Finset.range 2, E k) = 0`, so both
   `P.real (⋂ k ∈ Finset.range 2, E k) ≠ P.real (E 0) ^ 2` and
   `¬ ((1 - Δ_tube) ^ 2 ≤ P.real (⋂ k ∈ Finset.range 2, E k))`;
3. For the conditionally valid 2-cycle rollout `XCond`, `multiCycle_tube_containment_ge_of_cond`
   restores `(1 - Δ_tube) ^ 2 ≤ P.real (⋂ k ∈ Finset.range 2, ECond k)`. -/
theorem erratum5_multicycle_unconditional_tube_counterexample :
    let P := TauCeti.Probability.rademacherMeasure
    let traj : PolyTrajectory 2 := 0
    let r : ℝ := 1 / 20
    let Δ_tube : ℝ := 1 / 2
    let t : ℕ → ℝ := fun k ↦ (k : ℝ)
    let X : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
      if k = 0 then
        stochasticRollout (T := 1) (underwaterStep (1 / 10)) 0
          (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![1, 0])
          (fun _ ↦ WithLp.toLp 2 ![ω, 0]) 1
      else
        stochasticRollout (T := 1) (underwaterStep (1 / 10))
          (stochasticRollout (T := 1) (underwaterStep (1 / 10)) 0
            (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![1, 0])
            (fun _ ↦ WithLp.toLp 2 ![ω, 0]) 1)
          (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![-2, 0])
          (fun _ ↦ 0) 1
    let E : ℕ → Set ℝ := fun k ↦ {ω | X k ω ∈ discTube traj r (t k)}
    (∀ k < 2, 1 - Δ_tube ≤ P.real (E k)) ∧
    P.real (⋂ k ∈ Finset.range 2, E k) = 0 ∧
    P.real (⋂ k ∈ Finset.range 2, E k) ≠ P.real (E 0) ^ 2 ∧
    ¬ ((1 - Δ_tube) ^ 2 ≤ P.real (⋂ k ∈ Finset.range 2, E k)) ∧
    (let XCond : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
       if k = 0 then X 0 ω
       else stochasticRollout (T := 1) (underwaterStep (1 / 10)) (X 0 ω)
         (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![-1, 0])
         (fun _ ↦ WithLp.toLp 2 ![-ω, 0]) 1
     let ECond : ℕ → Set ℝ := fun k ↦ {ω | XCond k ω ∈ discTube traj r (t k)}
     (1 - Δ_tube) ^ 2 ≤ P.real (⋂ k ∈ Finset.range 2, ECond k)) := by
  intro P traj r Δ_tube t X E
  have hcast : (0 : Fin 1).castSucc = 0 := rfl
  have hX0 : ∀ ω : ℝ, X 0 ω = WithLp.toLp 2 ![(1 + ω) / 10, 0] := by
    intro ω
    change stochasticRollout (underwaterStep (1 / 10)) 0
      (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![1, 0])
      (fun _ ↦ WithLp.toLp 2 ![ω, 0]) (0 : Fin 1).succ = _
    rw [stochasticRollout_succ, hcast, stochasticRollout_zero, openLoopPrimitive_apply]
    ext j
    fin_cases j
    · dsimp
      simp [Real.cos_zero]
      ring
    · dsimp
      simp [Real.sin_zero]
  have hX1 : ∀ ω : ℝ, X 1 ω = WithLp.toLp 2 ![(ω - 1) / 10, 0] := by
    intro ω
    change stochasticRollout (underwaterStep (1 / 10)) (X 0 ω)
      (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![-2, 0])
      (fun _ ↦ 0) (0 : Fin 1).succ = _
    rw [stochasticRollout_succ, hcast, stochasticRollout_zero, openLoopPrimitive_apply, hX0 ω]
    ext j
    fin_cases j
    · dsimp
      simp [Real.cos_zero]
      ring
    · dsimp
      simp [Real.sin_zero]
  have hMem0 : ∀ ω : ℝ, ω ∈ E 0 ↔ |1 + ω| ≤ 1 / 2 := by
    intro ω
    change X 0 ω ∈ discTube traj r (t 0) ↔ _
    rw [mem_discTube_iff, evalPolyTraj_zero, sub_zero, hX0 ω,
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, r]
    constructor <;> intro h
    · exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    · have hsq : (1 + ω) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs (1 + ω)]
        exact sq_le_sq' (by linarith [abs_nonneg (1 + ω)]) h
      linarith
  have hMem1 : ∀ ω : ℝ, ω ∈ E 1 ↔ |ω - 1| ≤ 1 / 2 := by
    intro ω
    change X 1 ω ∈ discTube traj r (t 1) ↔ _
    rw [mem_discTube_iff, evalPolyTraj_zero, sub_zero, hX1 ω,
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ), Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, r]
    constructor <;> intro h
    · exact abs_le_of_sq_le_sq (by linarith) (by norm_num)
    · have hsq : (ω - 1) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs (ω - 1)]
        exact sq_le_sq' (by linarith [abs_nonneg (ω - 1)]) h
      linarith
  have hE0_prob : P.real (E 0) = 1 / 2 :=
    rademacher_real_eq_half_of_singleton_bounds (a := -1) (b := 1) (by norm_num)
      (Or.inl rfl) (Or.inr rfl) ((hMem0 (-1)).mpr (by norm_num))
      (fun h ↦ by have := (hMem0 1).mp h; norm_num at this)
  have hE1_prob : P.real (E 1) = 1 / 2 :=
    rademacher_real_eq_half_of_singleton_bounds (a := 1) (b := -1) (by norm_num)
      (Or.inr rfl) (Or.inl rfl) ((hMem1 1).mpr (by norm_num))
      (fun h ↦ by have := (hMem1 (-1)).mp h; norm_num at this)
  have hMarg : ∀ k < 2, 1 - Δ_tube ≤ P.real (E k) := by
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · rw [hE0_prob]
      norm_num [Δ_tube]
    · rw [hE1_prob]
      norm_num [Δ_tube]
  have hEmpty : (⋂ k ∈ Finset.range 2, E k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hω : ω ≤ 0
    · refine ⟨1, by omega, ?_⟩
      rw [hMem1]
      linarith [neg_le_abs (ω - 1)]
    · refine ⟨0, by omega, ?_⟩
      rw [hMem0]
      linarith [le_abs_self (1 + ω)]
  have hInterZero : P.real (⋂ k ∈ Finset.range 2, E k) = 0 := by
    rw [hEmpty, measureReal_empty]
  refine ⟨hMarg, hInterZero, ?_, ?_, ?_⟩
  · rw [hInterZero, hE0_prob]
    norm_num
  · rw [hInterZero]
    norm_num [Δ_tube]
  · intro XCond ECond
    have hXCond1 : ∀ ω : ℝ, XCond 1 ω = 0 := by
      intro ω
      change stochasticRollout (underwaterStep (1 / 10)) (X 0 ω)
        (openLoopPrimitive (T := 1) fun _ ↦ WithLp.toLp 2 ![-1, 0])
        (fun _ ↦ WithLp.toLp 2 ![-ω, 0]) (0 : Fin 1).succ = 0
      rw [stochasticRollout_succ, hcast, stochasticRollout_zero, openLoopPrimitive_apply, hX0 ω]
      ext j
      fin_cases j
      · dsimp
        simp [Real.cos_zero]
        ring
      · dsimp
        simp [Real.sin_zero]
    have hECond1 : ECond 1 = Set.univ := by
      ext ω
      rw [Set.mem_ofPred_eq]
      rw [hXCond1 ω, mem_discTube_iff, evalPolyTraj_zero, sub_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Set.mem_univ, iff_true]
      norm_num [r]
    refine multiCycle_tube_containment_ge_of_cond P 2 ECond (by norm_num) fun k hk ↦ ?_
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hInter0 : (⋂ j ∈ Finset.range 0, ECond j) = Set.univ := by simp
      have hEq0 : ECond 0 = E 0 := by
        ext ω
        rfl
      rw [hInter0, Set.inter_univ, probReal_univ, mul_one, hEq0, hE0_prob]
      norm_num [Δ_tube]
    · rw [hECond1, Set.univ_inter]
      exact mul_le_of_le_one_left measureReal_nonneg (by norm_num [Δ_tube])

end SourceErrataSuite

end Papers.arxiv_2303_01631
