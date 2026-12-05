module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Rouleux, "Tunneling for a
   semi-classical magnetic Schr\"odinger operator with symmetries", arXiv:2310.08190 (v1),
   https://arxiv.org/abs/2310.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2310_08190.Defs
public import Papers.arxiv_2310_08190.Example9
public import Papers.arxiv_2310_08190.Theorem4Counterexample

import PaperLib.Geometry.SmoothBoundary.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Irreparable Disproof of Theorem 4

This module proves standing-hypothesis non-vacuity and irreparably refutes Theorem 4
(`\label{10}`, `JPCS_QTS12_Rouleux.tex`, lines 361–368) of Michel Rouleux, *Tunneling for a
semi-classical magnetic Schrödinger operator with symmetries* (`arXiv:2310.08190v1`), verified
under standard Lean axioms.

* **Non-vacuity**: `theorem4_standing_hypotheses_nonvacuous` proves that all standing geometric,
  spectral, current-phase orthogonality (Eq. (8)), global eikonal subsolution, exact
  $C^1$-path Agmon distance (`IsExactAgmonDistanceAt Set.univ`) on `closure (Ω ∪ B_A)`, and WKB
  monotonicity hypotheses hold jointly on `Ω = ball 0 3 \ closedBall 0 1` and
  `B_A = closedBall 0 1`.
* **Disproofs**: `theorem4_disproof` refutes both Eq. (10) and its large-`μ` exponential
  improvement under all standing hypotheses; `theorem4_full_lhs_disproof` extends the refutation
  to the full LHS including the kinetic gradient integral; and `theorem4_exterior_disproof`
  establishes the same refutation directly on the unbounded well-complement
  `Set.univ \ closedBall 0 1` (Section 2(3), line 257).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_08190

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section NonVacuityAndDisproof

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def thm4Omega : Set R2 := ball 0 3 \ closedBall 0 1
private def thm4OmegaExt : Set R2 := Set.univ \ closedBall 0 1
private def thm4WellBall : Set R2 := closedBall 0 1
private def thm4RePsiA (x : R2) (μ : ℝ) : ℝ := (example9ExpCoeff μ / 2) * ‖x‖ ^ 2

private lemma thm4Phi0_lt_rePsiA_on_sphere {h : ℝ} (hh : 0 < h) (μ : ℝ) {x : R2}
    (hx : x ∈ frontier thm4WellBall) : thm4Phi0 h x < thm4RePsiA x μ := by
  rw [thm4WellBall, frontier_closedBall (0 : R2) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  rw [thm4RePsiA, hx, one_pow, mul_one, thm4Phi0_apply, hx, min_eq_left (by norm_num)]
  let g0 : ℝ → ℝ := fun t ↦ Real.sqrt (max (t ^ 2 - 2 * h) 0)
  have hg0 : ∀ a b, IntervalIntegrable g0 volume a b :=
    fun a b ↦ (by fun_prop : Continuous g0).intervalIntegrable a b
  let δ := min (1 / 2 : ℝ) (Real.sqrt (2 * h) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_le : δ ≤ Real.sqrt (2 * h) :=
    (min_le_right _ _).trans (by linarith [Real.sqrt_nonneg (2 * h)])
  have hval0 : ∫ t in (0 : ℝ)..δ, g0 t = 0 := by
    rw [intervalIntegral.integral_of_le hδ_pos.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have h1 := (sq_le_sq₀ ht.1.le (Real.sqrt_nonneg (2 * h))).mpr (ht.2.trans hδ_le)
    rw [Real.sq_sqrt (by positivity)] at h1; simp [g0, max_eq_right (sub_nonpos.mpr h1)]
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg0 0 δ) (hg0 δ 1)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_id.intervalIntegrable 0 δ) (continuous_id.intervalIntegrable δ 1)
  simp only [id_eq] at hsp2
  have hpos_id : 0 < ∫ t in (0 : ℝ)..δ, t := by
    rw [integral_id]; nlinarith [sq_pos_iff.mpr hδ_pos.ne']
  have hle_tail : ∫ t in δ..1, g0 t ≤ ∫ t in δ..1, t :=
    intervalIntegral.integral_mono_on (μ := volume) hδ_lt1.le (hg0 _ _)
      (continuous_id.intervalIntegrable _ _) fun t ht ↦ by
        conv_rhs => rw [← Real.sqrt_sq (hδ_pos.le.trans ht.1)]
        exact Real.sqrt_le_sqrt (max_le (by linarith) (sq_nonneg t))
  have hid_half : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by rw [integral_id]; norm_num
  have hge_half : (1 / 2 : ℝ) ≤ example9ExpCoeff μ / 2 := by linarith [example9ExpCoeff_ge_one μ]
  change ∫ t in (0 : ℝ)..1, g0 t < example9ExpCoeff μ / 2; linarith

private lemma thm4_closure_union_subset :
    closure (thm4Omega ∪ thm4WellBall) ⊆ closedBall (0 : R2) 3 :=
  isClosed_closedBall.closure_subset_iff.mpr (union_subset
    (sdiff_subset.trans ball_subset_closedBall)
    (closedBall_subset_closedBall (by norm_num)))

private lemma thm4_standing_witness_props :
    TauCeti.PDE.IsSmoothBoundedDomain thm4Omega ∧ IsOpen thm4Omega ∧
      Bornology.IsBounded thm4Omega ∧ thm4Omega.Nonempty ∧ IsClosed thm4WellBall ∧
      Disjoint thm4Omega thm4WellBall ∧ (0 : R2) ∈ interior thm4WellBall ∧
      ContDiff ℝ ∞ example9V ∧ ContDiff ℝ ∞ thm4GaugePotential ∧
      IsNonDegenerateWell Set.univ example9V 0 ∧
      (∀ μ : ℝ, IsNonDegenerateMagneticWell Set.univ example9V thm4GaugePotential μ 0) ∧
      (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ 0 example9V (2 * h)
        (thm4FreeGroundState h)) ∧
      (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ thm4GaugePotential example9V
        (2 * example9ExpCoeff μ * h) (thm4GroundState h μ)) ∧
      (∀ h > 0, ∀ μ : ℝ, ∀ x : R2, thm4FreeGroundState h x ≠ 0 ∧ thm4GroundState h μ x ≠ 0) ∧
      (∀ h > 0, ∀ μ : ℝ, ContDiff ℝ ∞ thm4PhaseI ∧ SolvesCurrentPhaseOrthogonality Set.univ
        thm4GaugePotential (fun x ↦ thm4GroundState h μ x / thm4FreeGroundState h x) thm4PhaseI) ∧
      (∀ h > 0, IsEikonalSubsolution Set.univ (fun x ↦ example9V x - 2 * h) (thm4Phi0 h) ∧
        ∀ x ∈ closure (thm4Omega ∪ thm4WellBall),
          ‖gradient (thm4Phi0 h) x‖ ^ 2 = max (example9V x - 2 * h) 0 ∧
          IsExactAgmonDistanceAt Set.univ (fun y ↦ example9V y - 2 * h) (thm4Phi0 h) x) ∧
      (∀ h > 0, ∀ μ : ℝ, IsEikonalSubsolution Set.univ (fun x ↦ μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2
        - 2 * example9ExpCoeff μ * h + 2 * h) (thm4Phi1 h μ) ∧
        ∀ x ∈ closure (thm4Omega ∪ thm4WellBall),
          ‖gradient (thm4Phi1 h μ) x‖ ^ 2 = max (μ ^ 2 * ‖thm4GaugePotential x‖ ^ 2 -
            2 * example9ExpCoeff μ * h + 2 * h) 0 ∧
          IsExactAgmonDistanceAt Set.univ
            (fun y ↦ μ ^ 2 * ‖thm4GaugePotential y‖ ^ 2 - 2 * example9ExpCoeff μ * h + 2 * h)
            (thm4Phi1 h μ) x) ∧
      (∀ h μ x, thm4PhiA h μ x = max (thm4Phi0 h x) (thm4Phi1 h μ x)) ∧
      (∀ x ∈ frontier thm4WellBall, StrictMonoOn (fun μ ↦ thm4RePsiA x μ) (Ici 0)) ∧
      (∀ h > 0, ∀ μ : ℝ, ∀ x ∈ frontier thm4WellBall, thm4Phi0 h x < thm4RePsiA x μ) ∧
      (∀ h > 0, ∀ μ : ℝ, ∃ c > 0, ∀ x : R2,
        ‖thm4GroundState h μ x‖ ^ 2 = (c / h) * Real.exp (-2 * thm4RePsiA x μ / h)) := by
  have hVcd : ContDiff ℝ ∞ example9V := by
    simpa only [example9V_def] using (contDiff_norm_sq ℝ : ContDiff ℝ ∞ fun x : R2 ↦ ‖x‖ ^ 2)
  have hPhaseI_cd : ContDiff ℝ ∞ thm4PhaseI := by
    rw [thm4PhaseI_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)
  refine ⟨TauCeti.PDE.isSmoothBoundedDomain_ball_diff_closedBall 0 one_pos (by norm_num),
    isOpen_ball.sdiff isClosed_closedBall, isBounded_ball.subset sdiff_subset,
    ⟨EuclideanSpace.single 0 2, by rw [thm4Omega, Set.mem_sdiff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]; norm_num⟩,
    isClosed_closedBall, disjoint_sdiff_self_left,
    ball_subset_interior_closedBall (mem_ball_self one_pos),
    hVcd, thm4GaugePotential_contDiff, example9V_well,
    thm4_gauge_well, fun h hh μ ↦ thm4_freeGroundState hh μ, fun h hh μ ↦ thm4_groundState hh μ,
    fun h hh μ x ↦ ⟨?_, ?_⟩, fun h hh μ ↦ ⟨hPhaseI_cd, thm4_solves_eq8 hh μ⟩,
    fun h hh ↦ ⟨thm4_phi0_isEikonalSubsolution hh, fun x hx ↦
      ⟨thm4_phi0_eikonal_eq hh
        (closedBall_subset_ball (by norm_num) (thm4_closure_union_subset hx)),
       thm4_phi0_isExactAgmonDistanceAt hh (thm4_closure_union_subset hx)⟩⟩,
    fun h hh μ ↦ ⟨thm4_phi1_isEikonalSubsolution hh μ, fun x hx ↦
      ⟨thm4_phi1_eikonal_eq hh μ
        (closedBall_subset_ball (by norm_num) (thm4_closure_union_subset hx)),
       thm4_phi1_isExactAgmonDistanceAt hh μ (thm4_closure_union_subset hx)⟩⟩,
    thm4PhiA_apply, fun x hx μ₁ hμ₁ μ₂ hμ₂ hlt ↦ ?_,
    fun h hh μ x hx ↦ thm4Phi0_lt_rePsiA_on_sphere hh μ hx,
    fun h hh μ ↦ ⟨example9ExpCoeff μ / Real.pi, div_pos (example9ExpCoeff_pos μ) Real.pi_pos,
      fun x ↦ ?_⟩⟩
  · rw [thm4FreeGroundState_apply, example9GroundState_apply, Complex.ofReal_ne_zero,
      example9ExpCoeff_zero]
    exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)).ne'
  · rw [thm4GroundState_apply]; refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [example9GroundState_apply, Complex.ofReal_ne_zero]
    exact (mul_pos (Real.sqrt_pos.mpr (div_pos (example9ExpCoeff_pos μ)
      (mul_pos Real.pi_pos hh))) (Real.exp_pos _)).ne'
  · rw [thm4WellBall, frontier_closedBall (0 : R2) one_ne_zero, mem_sphere_zero_iff_norm] at hx
    dsimp only [thm4RePsiA]
    rw [hx, one_pow, mul_one, mul_one, example9ExpCoeff_apply, example9ExpCoeff_apply]
    exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [mem_Ici.mp hμ₁, mem_Ici.mp hμ₂])) two_pos
  · rw [thm4GroundState_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      one_mul, example9GroundState_norm_sq hh.le μ x,
      show -example9ExpCoeff μ * ‖x‖ ^ 2 / h = -2 * thm4RePsiA x μ / h by
        dsimp only [thm4RePsiA]; ring]
    ring

/-- Non-vacuity of all standing hypotheses of Theorem 4 (`\label{10}`, `JPCS_QTS12_Rouleux.tex`,
lines 361–368): the annular domain `ball 0 3 \ closedBall 0 1`, well `closedBall 0 1`,
potential `example9V`, gauge potential `thm4GaugePotential`, exact Eq. (8) solution `thm4PhaseI`,
and global Agmon weights `thm4Phi0` / `thm4Phi1` (agreeing with the exact $C^1$-path Agmon
distances everywhere on `closure (Ω ∪ B_A)`) satisfy every standing hypothesis jointly. -/
theorem theorem4_standing_hypotheses_nonvacuous :
    ∃ (Ω B_A : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
      (lam0 : ℝ → ℝ) (u0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
      (lamA : ℝ → ℝ → ℝ) (uA : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
      (Φ_I : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (Φ_0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (Φ_1 Φ_A : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (rePsiA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧
      IsClosed B_A ∧ Disjoint Ω B_A ∧ x₀ ∈ interior B_A ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ A ∧
      IsNonDegenerateWell Set.univ V x₀ ∧
      (∀ μ : ℝ, IsNonDegenerateMagneticWell Set.univ V A μ x₀) ∧
      (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ 0 V (lam0 h) (u0 h)) ∧
      (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ A V (lamA h μ) (uA h μ)) ∧
      (∀ h > 0, ∀ μ : ℝ, ∀ x, u0 h x ≠ 0 ∧ uA h μ x ≠ 0) ∧
      (∀ h > 0, ∀ μ : ℝ, ContDiff ℝ ∞ (Φ_I h μ) ∧
        SolvesCurrentPhaseOrthogonality Set.univ A (fun x ↦ uA h μ x / u0 h x) (Φ_I h μ)) ∧
      (∀ h > 0, IsEikonalSubsolution Set.univ (fun x ↦ V x - lam0 h) (Φ_0 h) ∧
        ∀ x ∈ closure (Ω ∪ B_A),
          ‖gradient (Φ_0 h) x‖ ^ 2 = max (V x - lam0 h) 0 ∧
          IsExactAgmonDistanceAt Set.univ (fun y ↦ V y - lam0 h) (Φ_0 h) x) ∧
      (∀ h > 0, ∀ μ : ℝ, IsEikonalSubsolution Set.univ
        (fun x ↦ μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) ∧
        ∀ x ∈ closure (Ω ∪ B_A),
          ‖gradient (Φ_1 h μ) x‖ ^ 2 = max (μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) 0 ∧
          IsExactAgmonDistanceAt Set.univ
            (fun y ↦ μ ^ 2 * ‖A y‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) x) ∧
      (∀ h μ x, Φ_A h μ x = max (Φ_0 h x) (Φ_1 h μ x)) ∧
      (∀ x ∈ frontier B_A, StrictMonoOn (fun μ ↦ rePsiA x μ) (Ici 0)) ∧
      (∀ h > 0, ∀ μ : ℝ, ∀ x ∈ frontier B_A, Φ_0 h x < rePsiA x μ) ∧
      (∀ h > 0, ∀ μ : ℝ, ∃ c > 0, ∀ x,
        ‖uA h μ x‖ ^ 2 = (c / h) * Real.exp (-2 * rePsiA x μ / h)) :=
  ⟨thm4Omega, thm4WellBall, example9V, thm4GaugePotential, 0, (fun h ↦ 2 * h),
    thm4FreeGroundState, (fun h μ ↦ 2 * example9ExpCoeff μ * h), thm4GroundState,
    (fun _ _ ↦ thm4PhaseI), thm4Phi0, thm4Phi1, thm4PhiA, thm4RePsiA,
    thm4_standing_witness_props⟩

private lemma thm4_integrable_on_univ {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    Integrable (fun x : R2 ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2) := by
  have hphi0_cont : Continuous (thm4Phi0 h) := continuousOn_univ.mp (by
    simpa only [closure_univ] using (isEikonalSubsolution_iff.mp
      (thm4_phi0_isEikonalSubsolution hh)).2.1)
  have hphi1_cont : Continuous (thm4Phi1 h μ) := continuousOn_univ.mp (by
    simpa only [closure_univ] using (isEikonalSubsolution_iff.mp
      (thm4_phi1_isEikonalSubsolution hh μ)).2.1)
  have hphiA_cont : Continuous (thm4PhiA h μ) := by
    rw [thm4PhiA_def]; exact hphi0_cont.max hphi1_cont
  have hcont : Continuous fun x : R2 ↦
      Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2 :=
    (Real.continuous_exp.comp ((continuous_const.mul hphiA_cont).div_const h)).mul
      ((thm4GroundState_contDiff h μ).continuous.norm.pow 2)
  let B0 : ℝ := 16
  let B1 : ℝ := 4 * (41 * |μ|)
  let B : ℝ := Real.exp (2 * max B0 B1 / h)
  have hphi0_le (x : R2) : thm4Phi0 h x ≤ B0 := by
    rw [thm4Phi0_apply]
    have hle : min ‖x‖ 4 ≤ 4 := min_le_right _ _
    have hnn : 0 ≤ min ‖x‖ 4 := le_min (norm_nonneg x) (by norm_num)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hnn
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (max (t ^ 2 - 2 * h) 0)).intervalIntegrable
        0 (min ‖x‖ 4))
      ((continuous_const (y := (4 : ℝ))).intervalIntegrable 0 (min ‖x‖ 4)) fun t ht ↦ by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
        exact Real.sqrt_le_sqrt (max_le (by nlinarith [ht.1, ht.2, hle, hh]) (by norm_num))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans (by nlinarith)
  have hphi1_le (x : R2) : thm4Phi1 h μ x ≤ B1 := by
    rw [thm4Phi1_apply]
    have hle : min ‖x‖ 4 ≤ 4 := min_le_right _ _
    have hnn : 0 ≤ min ‖x‖ 4 := le_min (norm_nonneg x) (by norm_num)
    have hsh : 0 ≤ 2 * example9ExpCoeff μ * h - 2 * h := by nlinarith [example9ExpCoeff_ge_one μ]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hnn
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) -
        (2 * example9ExpCoeff μ * h - 2 * h)) 0)).intervalIntegrable 0 (min ‖x‖ 4))
      ((continuous_const (y := 41 * |μ|)).intervalIntegrable 0 (min ‖x‖ 4)) fun t ht ↦ by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 41 * |μ|)]
        refine Real.sqrt_le_sqrt (max_le ?_ (by positivity))
        have ht2 : t ^ 2 ≤ 16 := by nlinarith [ht.1, ht.2, hle]
        rw [mul_pow, sq_abs]; nlinarith [sq_nonneg μ]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hl2_int := (isNormalizedWholeSpaceGroundState_iff.mp (thm4_groundState hh μ)).2.1
  refine (hl2_int.const_mul B).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hh.le))
    (sq_nonneg _)
  rw [thm4PhiA_apply]
  exact mul_le_mul_of_nonneg_left (max_le ((hphi0_le x).trans (le_max_left _ _))
    ((hphi1_le x).trans (le_max_right _ _))) two_pos.le

private lemma thm4_blowup_lower_bound {μ : ℝ} (hμ : 1 ≤ μ) {h : ℝ} (hh0 : 0 < h)
    (hh4 : h ≤ 1 / 4) :
    0 < (volume (ball (0 : R2) 3 \ ball 0 2)).toReal ∧
      (volume (ball (0 : R2) 3 \ ball 0 2)).toReal *
          ((1 / (Real.pi * h)) * Real.exp ((27 / 2 : ℝ) * μ / h)) ≤
        ∫ x in thm4Omega, Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2 := by
  let S : Set R2 := ball 0 3 \ ball 0 2; let p : R2 := EuclideanSpace.single 0 (5 / 2 : ℝ)
  let F : R2 → ℝ := fun x ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2
  have hS_sub : S ⊆ thm4Omega := fun x hx ↦ ⟨hx.1, fun hcl ↦
    hx.2 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hcl).trans_lt one_lt_two))⟩
  have hball_sub : ball p (1 / 4) ⊆ S := by
    intro y hy; rw [mem_ball] at hy
    have hp : ‖p‖ = 5 / 2 := by
      dsimp only [p]; rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    have hy1 := norm_add_le (y - p) p; have hy2 := norm_add_le (p - y) y
    rw [sub_add_cancel, ← dist_eq_norm, hp] at hy1
    rw [sub_add_cancel, norm_sub_rev, ← dist_eq_norm, hp] at hy2
    exact ⟨mem_ball_zero_iff.mpr (by linarith), fun hb ↦
      not_lt_of_ge (by linarith : 2 ≤ ‖y‖) (mem_ball_zero_iff.mp hb)⟩
  have hS_pos : 0 < volume S :=
    (measure_ball_pos volume _ (by norm_num)).trans_le (measure_mono hball_sub)
  have hS_lt : volume S < ⊤ := (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hc_ge1 := example9ExpCoeff_ge_one μ
  have hc_le_half : example9ExpCoeff μ ≤ 1 + μ / 2 := by
    rw [example9ExpCoeff_apply, ← Real.sqrt_sq (by linarith : 0 ≤ 1 + μ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hint_Omega : IntegrableOn F thm4Omega volume :=
    (thm4_integrable_on_univ hh0 μ).integrableOn
  let M : ℝ := (1 / (Real.pi * h)) * Real.exp ((27 / 2 : ℝ) * μ / h)
  have hpt : ∀ x ∈ S, M ≤ F x := by
    intro x hx
    have hx2 : 2 ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx.2)
    have hx3 : ‖x‖ < 3 := mem_ball_zero_iff.mp hx.1
    let g1 : ℝ → ℝ := fun t ↦ Real.sqrt (max (μ ^ 2 * ((401 / 4 : ℝ) * t ^ 2) -
      (2 * example9ExpCoeff μ * h - 2 * h)) 0)
    have hg1 : ∀ a b, IntervalIntegrable g1 volume a b :=
      fun a b ↦ (by fun_prop : Continuous g1).intervalIntegrable a b
    have hg1_ge : ∀ t ∈ Icc (1 : ℝ) 2, 9 * μ * t ≤ g1 t := fun t ht ↦ by
      dsimp only [g1]; rw [← Real.sqrt_sq (by nlinarith [ht.1] : 0 ≤ 9 * μ * t)]
      refine Real.sqrt_le_sqrt (le_max_of_le_left ?_)
      have hsh : 2 * example9ExpCoeff μ * h - 2 * h ≤ μ / 4 := by nlinarith
      have hsub : μ / 4 ≤ μ ^ 2 * t ^ 2 := by
        nlinarith [show (1 : ℝ) ≤ t ^ 2 by nlinarith [ht.1], show μ ≤ μ ^ 2 by nlinarith [hμ]]
      nlinarith [sq_nonneg μ, sq_nonneg t]
    have hphi1_ge : (27 / 2 : ℝ) * μ ≤ thm4Phi1 h μ x := by
      rw [thm4Phi1_apply]
      have h02 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg1 0 2) (hg1 2 (min ‖x‖ 4))
      have htail : 0 ≤ ∫ t in (2 : ℝ)..min ‖x‖ 4, g1 t :=
        intervalIntegral.integral_nonneg (le_min hx2 (by norm_num)) fun _ _ ↦ Real.sqrt_nonneg _
      have h012 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hg1 0 1) (hg1 1 2)
      have h01 : 0 ≤ ∫ t in (0 : ℝ)..1, g1 t :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
        ((continuous_const.mul continuous_id :
          Continuous fun t : ℝ ↦ 9 * μ * t).intervalIntegrable 1 2) (hg1 1 2) hg1_ge
      have hid12 : ∫ t in (1 : ℝ)..2, 9 * μ * t = (27 / 2 : ℝ) * μ := by
        rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring
      dsimp only [Pi.mul_apply] at hmono; linarith
    have hphiA_ge : (27 / 2 : ℝ) * μ ≤ thm4PhiA h μ x := by
      rw [thm4PhiA_apply]; exact hphi1_ge.trans (le_max_right _ _)
    have hgs_eq : ‖thm4GroundState h μ x‖ ^ 2 = (example9ExpCoeff μ / (Real.pi * h)) *
        Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / h) := by
      rw [thm4GroundState_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_mul, example9GroundState_norm_sq hh0.le μ x]
    have hexp_diff : (27 / 2 : ℝ) * μ / h ≤
        2 * thm4PhiA h μ x / h + -example9ExpCoeff μ * ‖x‖ ^ 2 / h := by
      have hc_le : example9ExpCoeff μ ≤ (3 / 2 : ℝ) * μ := by linarith
      have hx2_9 : ‖x‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
      have hcx : -(example9ExpCoeff μ * ‖x‖ ^ 2) ≥ -((27 / 2 : ℝ) * μ) := by
        nlinarith [sq_nonneg ‖x‖]
      rw [← add_div, neg_mul]; exact div_le_div_of_nonneg_right (by linarith) hh0.le
    dsimp only [F]; rw [hgs_eq]
    calc M ≤ (example9ExpCoeff μ / (Real.pi * h)) * Real.exp ((27 / 2 : ℝ) * μ / h) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_ge1
            (mul_pos Real.pi_pos hh0).le) (Real.exp_pos _).le
      _ ≤ (example9ExpCoeff μ / (Real.pi * h)) *
            Real.exp (2 * thm4PhiA h μ x / h + -example9ExpCoeff μ * ‖x‖ ^ 2 / h) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_diff) (by positivity)
      _ = Real.exp (2 * thm4PhiA h μ x / h) * ((example9ExpCoeff μ / (Real.pi * h)) *
            Real.exp (-example9ExpCoeff μ * ‖x‖ ^ 2 / h)) := by rw [Real.exp_add]; ring
  have h1 := setIntegral_mono_on (integrableOn_const hS_lt.ne) (hint_Omega.mono_set hS_sub)
    (measurableSet_ball.diff measurableSet_ball) hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
  exact ⟨ENNReal.toReal_pos hS_pos.ne' hS_lt.ne, h1.trans (setIntegral_mono_set hint_Omega
    (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall hS_sub))⟩

private lemma thm4_not_exp_bound_of_lt {Ω : Set R2} (hΩ_sub : thm4Omega ⊆ Ω)
    (hΩ_int : ∀ h > 0, ∀ μ : ℝ, IntegrableOn
      (fun x ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2) Ω volume)
    {μ eps : ℝ} (hμ : 1 ≤ μ) (heps : eps < (27 / 2 : ℝ) * μ) :
    ¬ ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0 : ℝ) h₀,
      ∫ x in Ω, Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2 ≤
        C * Real.exp (eps / h) := by
  rintro ⟨C, hC, h₀, hh₀, hbound⟩
  let S : Set R2 := ball 0 3 \ ball 0 2; let gap := (27 / 2 : ℝ) * μ - eps
  have hgap : 0 < gap := sub_pos.mpr heps
  let v := (volume S).toReal
  have hv_pos : 0 < v := (thm4_blowup_lower_bound hμ (by norm_num : (0 : ℝ) < 1 / 4) le_rfl).1
  let K := (C * Real.pi) / v + 1; let h_pick := min (min h₀ (1 / 4)) (gap / (2 * K))
  have hh_pos : 0 < h_pick :=
    lt_min (lt_min hh₀ (by norm_num)) (div_pos hgap (mul_pos two_pos (by positivity)))
  have hh_q : h_pick ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hsub_int : ∫ x in thm4Omega, Real.exp (2 * thm4PhiA h_pick μ x / h_pick) *
        ‖thm4GroundState h_pick μ x‖ ^ 2 ≤
      ∫ x in Ω, Real.exp (2 * thm4PhiA h_pick μ x / h_pick) *
        ‖thm4GroundState h_pick μ x‖ ^ 2 :=
    setIntegral_mono_set (hΩ_int h_pick hh_pos μ) (ae_of_all _ fun _ ↦ by positivity)
      (Eventually.of_forall hΩ_sub)
  have hcomb := ((thm4_blowup_lower_bound hμ hh_pos hh_q).2.trans hsub_int).trans
    (hbound h_pick ⟨hh_pos, (min_le_left _ _).trans (min_le_left _ _)⟩)
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (mul_pos (mul_pos Real.pi_pos hh_pos) (Real.exp_pos (-eps / h_pick))).le
  have hlhs : v * ((1 / (Real.pi * h_pick)) * Real.exp ((27 / 2 : ℝ) * μ / h_pick)) *
      (Real.pi * h_pick * Real.exp (-eps / h_pick)) = v * Real.exp (gap / h_pick) := by
    rw [show v * ((1 / (Real.pi * h_pick)) * Real.exp ((27 / 2 : ℝ) * μ / h_pick)) *
        (Real.pi * h_pick * Real.exp (-eps / h_pick)) = v * ((Real.pi * h_pick) /
          (Real.pi * h_pick)) * (Real.exp ((27 / 2 : ℝ) * μ / h_pick) *
            Real.exp (-eps / h_pick)) by ring,
      div_self (mul_pos Real.pi_pos hh_pos).ne', mul_one, ← Real.exp_add]
    congr 2; dsimp only [gap]; ring
  have hrhs : C * Real.exp (eps / h_pick) * (Real.pi * h_pick * Real.exp (-eps / h_pick)) =
      C * Real.pi * h_pick := by
    rw [show C * Real.exp (eps / h_pick) * (Real.pi * h_pick * Real.exp (-eps / h_pick)) =
      C * Real.pi * h_pick * (Real.exp (eps / h_pick) * Real.exp (-eps / h_pick)) by ring,
      ← Real.exp_add, show eps / h_pick + -eps / h_pick = 0 by ring, Real.exp_zero, mul_one]
  rw [hlhs, hrhs] at hmul
  have hbig : 2 * K ≤ gap / h_pick := (le_div_iff₀ hh_pos).mpr
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity : 0 ≤ 2 * K)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  have hCpi_lt : C * Real.pi < v * K := by
    have := mul_lt_mul_of_pos_left (show C * Real.pi / v < K by dsimp only [K]; linarith) hv_pos
    rwa [mul_div_cancel₀ _ hv_pos.ne'] at this
  have h2 : C * Real.pi * h_pick < v * K := (mul_lt_mul hCpi_lt (hh_q.trans_lt (by norm_num)).le
    hh_pos (mul_pos hv_pos (by positivity)).le).trans_eq (mul_one _)
  have h3 := mul_lt_mul_of_pos_left
    (by linarith [show 0 < K by positivity] : K < gap / h_pick) hv_pos
  have hlt2 := mul_lt_mul_of_pos_left
    (by linarith [Real.add_one_le_exp (gap / h_pick)] : gap / h_pick < Real.exp (gap / h_pick))
    hv_pos
  linarith

/-- **Public irreparable disproof of Theorem 4 (`\label{10}`, `JPCS_QTS12_Rouleux.tex`,
lines 361–368)**: retaining all standing geometric, spectral, current-phase orthogonality
(Eq. (8)), global eikonal subsolution, exact $C^1$-path Agmon distance (`IsExactAgmonDistanceAt`)
on `closure (Ω ∪ B_A)`, and WKB monotonicity hypotheses, both Eq. (10) (`O(e^{2 a(δ)/h})` with
`a(δ) → 0`) and its large-`μ` exponential improvement (`O(e^{-ε₂/h})` with `ε₂ > 0`) fail on
the gauge-transformed planar magnetic harmonic oscillator. -/
theorem theorem4_disproof :
    ¬ (∀ (Ω B_A : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
        (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
        (lam0 : ℝ → ℝ) (u0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
        (lamA : ℝ → ℝ → ℝ) (uA : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
        (Φ_I : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (Φ_0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (Φ_1 Φ_A : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (rePsiA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain Ω → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
        IsClosed B_A → Disjoint Ω B_A → x₀ ∈ interior B_A →
        ContDiff ℝ ∞ V → ContDiff ℝ ∞ A →
        IsNonDegenerateWell Set.univ V x₀ →
        (∀ μ : ℝ, IsNonDegenerateMagneticWell Set.univ V A μ x₀) →
        (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ 0 V (lam0 h) (u0 h)) →
        (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ A V (lamA h μ) (uA h μ)) →
        (∀ h > 0, ∀ μ : ℝ, ∀ x, u0 h x ≠ 0 ∧ uA h μ x ≠ 0) →
        (∀ h > 0, ∀ μ : ℝ, ContDiff ℝ ∞ (Φ_I h μ) ∧
          SolvesCurrentPhaseOrthogonality Set.univ A (fun x ↦ uA h μ x / u0 h x) (Φ_I h μ)) →
        (∀ h > 0, IsEikonalSubsolution Set.univ (fun x ↦ V x - lam0 h) (Φ_0 h) ∧
          ∀ x ∈ closure (Ω ∪ B_A),
            ‖gradient (Φ_0 h) x‖ ^ 2 = max (V x - lam0 h) 0 ∧
            IsExactAgmonDistanceAt Set.univ (fun y ↦ V y - lam0 h) (Φ_0 h) x) →
        (∀ h > 0, ∀ μ : ℝ, IsEikonalSubsolution Set.univ
          (fun x ↦ μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) ∧
          ∀ x ∈ closure (Ω ∪ B_A),
            ‖gradient (Φ_1 h μ) x‖ ^ 2 = max (μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) 0 ∧
            IsExactAgmonDistanceAt Set.univ
              (fun y ↦ μ ^ 2 * ‖A y‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) x) →
        (∀ h μ x, Φ_A h μ x = max (Φ_0 h x) (Φ_1 h μ x)) →
        (∀ x ∈ frontier B_A, StrictMonoOn (fun μ ↦ rePsiA x μ) (Ici 0)) →
        (∀ h > 0, ∀ μ : ℝ, ∀ x ∈ frontier B_A, Φ_0 h x < rePsiA x μ) →
        (∀ h > 0, ∀ μ : ℝ, ∃ c > 0, ∀ x,
          ‖uA h μ x‖ ^ 2 = (c / h) * Real.exp (-2 * rePsiA x μ / h)) →
        (∀ μ : ℝ, ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ h_δ > 0, ∀ h ∈ Ioc (0 : ℝ) h_δ,
            ∫ x in Ω, Real.exp (2 * Φ_A h μ x / h) * ‖uA h μ x‖ ^ 2 ≤
              C * Real.exp (2 * a δ / h)) ∨
        (∃ μ₀ : ℝ, ∀ μ ≥ μ₀, ∃ eps > (0 : ℝ), ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0 : ℝ) h₀,
          ∫ x in Ω, Real.exp (2 * Φ_A h μ x / h) * ‖uA h μ x‖ ^ 2 ≤
            C * Real.exp (-eps / h))) := by
  intro hall
  rcases thm4_standing_witness_props with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  have hint : ∀ h > 0, ∀ μ : ℝ, IntegrableOn
      (fun x ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2) thm4Omega volume :=
    fun h hh μ ↦ (thm4_integrable_on_univ hh μ).integrableOn
  rcases hall thm4Omega thm4WellBall example9V thm4GaugePotential 0 (fun h ↦ 2 * h)
    thm4FreeGroundState (fun h μ ↦ 2 * example9ExpCoeff μ * h) thm4GroundState
    (fun _ _ ↦ thm4PhaseI) thm4Phi0 thm4Phi1 thm4PhiA thm4RePsiA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 with hEq10 | hImp
  · obtain ⟨a, ha_tend, ha_bnd⟩ := hEq10 1
    have h_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ < 1 / 2 := ha_tend (Iio_mem_nhds (by norm_num))
    obtain ⟨δ, hδ_mem, hδ_lt⟩ := (h_mem.and hlt).exists
    obtain ⟨C, hC, h_δ, hh_δ, hstep⟩ := ha_bnd δ hδ_mem
    exact thm4_not_exp_bound_of_lt Subset.rfl hint (μ := 1) le_rfl (by linarith)
      ⟨C, hC, h_δ, hh_δ, hstep⟩
  · obtain ⟨μ₀, hμ₀⟩ := hImp; have hμ1 : 1 ≤ max μ₀ 1 := le_max_right _ _
    obtain ⟨eps, heps, C, hC, h₀, hh₀, hstep⟩ := hμ₀ (max μ₀ 1) (le_max_left _ _)
    exact thm4_not_exp_bound_of_lt Subset.rfl hint hμ1 (by linarith) ⟨C, hC, h₀, hh₀, hstep⟩

/-- Corollary refuting the full LHS of Eq. (10) (including the nonnegative gradient kinetic term
`∫ x in Ω, ∑ j : Fin 2, ‖∂_j (e^{Φ_A/h} u_A)(x)‖^2`) under all standing hypotheses of
Theorem 4. -/
theorem theorem4_full_lhs_disproof :
    ¬ (∀ (Ω B_A : Set (EuclideanSpace ℝ (Fin 2))) (V : EuclideanSpace ℝ (Fin 2) → ℝ)
        (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
        (lam0 : ℝ → ℝ) (u0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
        (lamA : ℝ → ℝ → ℝ) (uA : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
        (Φ_I : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (Φ_0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (Φ_1 Φ_A : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
        (rePsiA : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
        TauCeti.PDE.IsSmoothBoundedDomain Ω → IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
        IsClosed B_A → Disjoint Ω B_A → x₀ ∈ interior B_A →
        ContDiff ℝ ∞ V → ContDiff ℝ ∞ A →
        IsNonDegenerateWell Set.univ V x₀ →
        (∀ μ : ℝ, IsNonDegenerateMagneticWell Set.univ V A μ x₀) →
        (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ 0 V (lam0 h) (u0 h)) →
        (∀ h > 0, ∀ μ : ℝ, IsNormalizedWholeSpaceGroundState h μ A V (lamA h μ) (uA h μ)) →
        (∀ h > 0, ∀ μ : ℝ, ∀ x, u0 h x ≠ 0 ∧ uA h μ x ≠ 0) →
        (∀ h > 0, ∀ μ : ℝ, ContDiff ℝ ∞ (Φ_I h μ) ∧
          SolvesCurrentPhaseOrthogonality Set.univ A (fun x ↦ uA h μ x / u0 h x) (Φ_I h μ)) →
        (∀ h > 0, IsEikonalSubsolution Set.univ (fun x ↦ V x - lam0 h) (Φ_0 h) ∧
          ∀ x ∈ closure (Ω ∪ B_A),
            ‖gradient (Φ_0 h) x‖ ^ 2 = max (V x - lam0 h) 0 ∧
            IsExactAgmonDistanceAt Set.univ (fun y ↦ V y - lam0 h) (Φ_0 h) x) →
        (∀ h > 0, ∀ μ : ℝ, IsEikonalSubsolution Set.univ
          (fun x ↦ μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) ∧
          ∀ x ∈ closure (Ω ∪ B_A),
            ‖gradient (Φ_1 h μ) x‖ ^ 2 = max (μ ^ 2 * ‖A x‖ ^ 2 - lamA h μ + lam0 h) 0 ∧
            IsExactAgmonDistanceAt Set.univ
              (fun y ↦ μ ^ 2 * ‖A y‖ ^ 2 - lamA h μ + lam0 h) (Φ_1 h μ) x) →
        (∀ h μ x, Φ_A h μ x = max (Φ_0 h x) (Φ_1 h μ x)) →
        (∀ x ∈ frontier B_A, StrictMonoOn (fun μ ↦ rePsiA x μ) (Ici 0)) →
        (∀ h > 0, ∀ μ : ℝ, ∀ x ∈ frontier B_A, Φ_0 h x < rePsiA x μ) →
        (∀ h > 0, ∀ μ : ℝ, ∃ c > 0, ∀ x,
          ‖uA h μ x‖ ^ 2 = (c / h) * Real.exp (-2 * rePsiA x μ / h)) →
        (∀ μ : ℝ, ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ h_δ > 0, ∀ h ∈ Ioc (0 : ℝ) h_δ,
            (∫ x in Ω, ∑ j : Fin 2,
              ‖fderiv ℝ (fun y ↦ ((Real.exp (Φ_A h μ y / h) : ℝ) : ℂ) * uA h μ y) x
                (EuclideanSpace.single j 1)‖ ^ 2) +
              (∫ x in Ω, Real.exp (2 * Φ_A h μ x / h) * ‖uA h μ x‖ ^ 2) ≤
              C * Real.exp (2 * a δ / h)) ∨
        (∃ μ₀ : ℝ, ∀ μ ≥ μ₀, ∃ eps > (0 : ℝ), ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0 : ℝ) h₀,
          (∫ x in Ω, ∑ j : Fin 2,
            ‖fderiv ℝ (fun y ↦ ((Real.exp (Φ_A h μ y / h) : ℝ) : ℂ) * uA h μ y) x
              (EuclideanSpace.single j 1)‖ ^ 2) +
            (∫ x in Ω, Real.exp (2 * Φ_A h μ x / h) * ‖uA h μ x‖ ^ 2) ≤
            C * Real.exp (-eps / h))) := by
  intro hall
  refine theorem4_disproof fun Ω B_A V A x₀ lam0 u0 lamA uA Φ_I Φ_0 Φ_1 Φ_A rePsiA h1 h2 h3
      h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 ↦ ?_
  have hkin : ∀ h μ, 0 ≤ ∫ x in Ω, ∑ j : Fin 2,
      ‖fderiv ℝ (fun y ↦ ((Real.exp (Φ_A h μ y / h) : ℝ) : ℂ) * uA h μ y) x
        (EuclideanSpace.single j 1)‖ ^ 2 :=
    fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hall Ω B_A V A x₀ lam0 u0 lamA uA Φ_I Φ_0 Φ_1 Φ_A rePsiA h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 with hEq10 | hImp
  · left; intro μ; obtain ⟨a, ha_tend, ha_bnd⟩ := hEq10 μ
    exact ⟨a, ha_tend, fun δ hδ ↦ let ⟨C, hC, h_δ, hh_δ, hstep⟩ := ha_bnd δ hδ
      ⟨C, hC, h_δ, hh_δ, fun h hh ↦ by linarith [hstep h hh, hkin h μ]⟩⟩
  · right; obtain ⟨μ₀, hμ₀⟩ := hImp
    exact ⟨μ₀, fun μ hμ ↦ let ⟨eps, heps, C, hC, h₀, hh₀, hstep⟩ := hμ₀ μ hμ
      ⟨eps, heps, C, hC, h₀, hh₀, fun h hh ↦ by linarith [hstep h hh, hkin h μ]⟩⟩

/-- **Exterior-domain disproof of Theorem 4 on `Set.univ \ closedBall 0 1`**:
on the genuine unbounded complement $\Omega_{\mathrm{ext}} = \mathbb{R}^2 \setminus
\overline{B(0, 1)}$
of the magnetic well (Section 2(3), line 257), the weighted $L^2$ integral converges globally, all
spectral, current-phase orthogonality (Eq. (8)), global eikonal, and WKB monotonicity hypotheses
hold (with `thm4Phi0` / `thm4Phi1` matching the exact $C^1$-path Agmon distances on
`closedBall 0 3`), yet both Eq. (10) and its large-`μ` exponential improvement fail. -/
theorem theorem4_exterior_disproof :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ \ closedBall 0 1
    IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ h > 0, ∀ μ : ℝ, IntegrableOn
        (fun x ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2) Ω volume) ∧
      ¬ ((∀ μ : ℝ, ∃ a : ℝ → ℝ, Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ C > 0, ∃ h_δ > 0, ∀ h ∈ Ioc (0 : ℝ) h_δ,
            ∫ x in Ω, Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2 ≤
              C * Real.exp (2 * a δ / h)) ∨
        (∃ μ₀ : ℝ, ∀ μ ≥ μ₀, ∃ eps > (0 : ℝ), ∃ C > 0, ∃ h₀ > 0, ∀ h ∈ Ioc (0 : ℝ) h₀,
          ∫ x in Ω, Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2 ≤
            C * Real.exp (-eps / h))) := by
  have hint : ∀ h > 0, ∀ μ : ℝ, IntegrableOn
      (fun x ↦ Real.exp (2 * thm4PhiA h μ x / h) * ‖thm4GroundState h μ x‖ ^ 2)
      thm4OmegaExt volume :=
    fun h hh μ ↦ (thm4_integrable_on_univ hh μ).integrableOn
  have hsub : thm4Omega ⊆ thm4OmegaExt := fun _ hx ↦ ⟨mem_univ _, hx.2⟩
  refine ⟨isOpen_univ.sdiff isClosed_closedBall, ⟨EuclideanSpace.single 0 2, ⟨mem_univ _, by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num⟩⟩, hint, ?_⟩
  rintro (hEq10 | hImp)
  · obtain ⟨a, ha_tend, ha_bnd⟩ := hEq10 1
    have h_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ < 1 / 2 := ha_tend (Iio_mem_nhds (by norm_num))
    obtain ⟨δ, hδ_mem, hδ_lt⟩ := (h_mem.and hlt).exists
    obtain ⟨C, hC, h_δ, hh_δ, hstep⟩ := ha_bnd δ hδ_mem
    exact thm4_not_exp_bound_of_lt hsub hint (μ := 1) le_rfl (by linarith)
      ⟨C, hC, h_δ, hh_δ, hstep⟩
  · obtain ⟨μ₀, hμ₀⟩ := hImp; have hμ1 : 1 ≤ max μ₀ 1 := le_max_right _ _
    obtain ⟨eps, heps, C, hC, h₀, hh₀, hstep⟩ := hμ₀ (max μ₀ 1) (le_max_left _ _)
    exact thm4_not_exp_bound_of_lt hsub hint hμ1 (by linarith) ⟨C, hC, h₀, hh₀, hstep⟩

end NonVacuityAndDisproof

end Papers.arxiv_2310_08190

end
