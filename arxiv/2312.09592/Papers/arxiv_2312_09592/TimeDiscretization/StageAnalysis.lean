module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09592.TimeDiscretization.Schemes

import PaperLib.Analysis.ODE.ParametricLinear
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Local Stage Stability and Sweep Contraction for Explicit SDG/SDC

This module establishes the Banach-space contraction, initialization, stability, and single-step
local error bounds for parameterized explicit spectral discontinuous Galerkin (`genSweep`) sweeps
covering both `ExSDG` and repaired `ExSDC`. All results are proved under standard Lean axioms.

## Main declarations

All declarations below are in `namespace Papers.«arxiv-2312.09592»`:

* Generalized sweep & quadrature bounds: `radauNode_sub_le_dt`,
  `radauNode_sub_nonneg`, `abs_sdgMatrixLWave_mul_radauRefWeight_le`, `sdgQuadBound`,
  `sdgQuadBound_nonneg`, `genSweep`, `genSweep_zero`, `genSweep_succ`, `exSDGSweep_eq_genSweep`,
  `exSDCSweep_eq_genSweep`, `genSweep_eq_self_of_radauCollocation`.
* Local stability and single-step error bounds: `norm_genSweep_sub_le`, `norm_exSDGInit_sub_le`,
  `norm_genSweep_iterate_sub_le`, `norm_exSDGInit_sub_exact_le`,
  `norm_genSweep_iterate_last_sub_exact_le`.

## Source correspondence

* `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 4.1–4.2):
  local sweep contraction and truncation-order estimates supporting Theorems 4.1 (`thm:SDG`) and
  4.2 (`thm:SDC`).

## Formalization notes

None (all bounds apply to `exSDGSweep` and the repaired right Gauss–Radau `exSDCSweep`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff

namespace Papers.arxiv_2312_09592

/-! ### 1. Parameterized Explicit Sweep Contraction and Local Error Analysis -/

section StageAnalysis

private lemma coe_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top

lemma radauNode_sub_le_dt {t_n dt : ℝ} (hdt : 0 < dt) {p : ℕ} (m : Fin p) :
    radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc ≤ dt := by
  have h1 := radauNode_mem_Ioc (t_n := t_n) hdt p m.castSucc
  have h2 := radauNode_mem_Ioc (t_n := t_n) hdt p m.succ
  linarith [h1.1, h2.2]

lemma radauNode_sub_nonneg {t_n dt : ℝ} (hdt : 0 < dt) {p : ℕ} (m : Fin p) :
    0 ≤ radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc :=
  sub_nonneg.mpr ((strictMono_radauNode (t_n := t_n) hdt p).monotone Fin.castSucc_lt_succ.le)

private lemma radauNode_zero_sub_nonneg {t_n dt : ℝ} (hdt : 0 < dt) (p : ℕ) :
    0 ≤ radauNode t_n dt p 0 - t_n :=
  sub_nonneg.mpr (lt_radauNode_zero (t_n := t_n) hdt p).le

private lemma radauNode_zero_sub_le_dt {t_n dt : ℝ} (hdt : 0 < dt) (p : ℕ) :
    radauNode t_n dt p 0 - t_n ≤ dt := by
  have h := radauNode_mem_Ioc (t_n := t_n) hdt p 0
  linarith [h.2]

lemma abs_sdgMatrixLWave_mul_radauRefWeight_le {p : ℕ} (i j : Fin (p + 1)) :
    |sdgMatrixLWave p i j * radauRefWeight p j| ≤ 2 * sSup
      ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1) := by
  let M_j := sSup ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1)
  have hcont : ContinuousOn (fun s : ℝ ↦ |(radauLagrange p j).eval s|) (Set.Icc (-1) 1) :=
    ((radauLagrange p j).continuous.abs).continuousOn
  have hM_nn : 0 ≤ M_j := (abs_nonneg _).trans
    (hcont.le_sSup_image_Icc (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))
  have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |(radauLagrange p j).eval s| ≤ M_j := fun s hs ↦
    hcont.le_sSup_image_Icc hs
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · rw [sdgMatrixLWave_zero_mul_radauRefWeight]
    have h0_mem : radauRefNode p 0 ∈ Set.Icc (-1 : ℝ) 1 := radauRefNode_mem_Icc p 0
    have hsub : Set.uIcc (-1 : ℝ) (radauRefNode p 0) ⊆ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le h0_mem.1]; exact Set.Icc_subset_Icc_right h0_mem.2
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ))
      (b := radauRefNode p 0) (f := fun s ↦ (radauLagrange p j).eval s) fun s hs ↦ by
      simpa [Real.norm_eq_abs] using hpt s (hsub (Set.uIoc_subset_uIcc hs))
    rw [Real.norm_eq_abs] at hbd
    have hlen : |radauRefNode p 0 - (-1 : ℝ)| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [h0_mem.1])]; linarith [h0_mem.2]
    exact hbd.trans (by nlinarith)
  · rw [sdgMatrixLWave_succ_mul_radauRefWeight]
    have ha_mem := radauRefNode_mem_Icc p m.castSucc
    have hb_mem := radauRefNode_mem_Icc p m.succ
    have hle : radauRefNode p m.castSucc ≤ radauRefNode p m.succ :=
      (strictMono_radauRefNode p).monotone Fin.castSucc_lt_succ.le
    have hsub : Set.uIcc (radauRefNode p m.castSucc) (radauRefNode p m.succ) ⊆ Set.Icc (-1 : ℝ) 1 :=
      by rw [Set.uIcc_of_le hle]; exact Set.Icc_subset_Icc ha_mem.1 hb_mem.2
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := radauRefNode p m.castSucc) (b := radauRefNode p m.succ)
      (f := fun s ↦ (radauLagrange p j).eval s) fun s hs ↦ by
      simpa [Real.norm_eq_abs] using hpt s (hsub (Set.uIoc_subset_uIcc hs))
    rw [Real.norm_eq_abs] at hbd
    have hlen : |radauRefNode p m.succ - radauRefNode p m.castSucc| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith [ha_mem.1, hb_mem.2]
    exact hbd.trans (by nlinarith)

/-- Sum of suprema over `[-1, 1]` of the Lagrange basis polynomials at the right Gauss–Radau
nodes, bounding the off-diagonal quadrature coupling in each sweep. -/
def sdgQuadBound (p : ℕ) : ℝ :=
  ∑ j : Fin (p + 1), sSup ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1)

theorem sdgQuadBound_def (p : ℕ) :
    sdgQuadBound p =
      ∑ j : Fin (p + 1), sSup ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1) := rfl

lemma sdgQuadBound_nonneg (p : ℕ) : 0 ≤ sdgQuadBound p :=
  Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans
    (((radauLagrange p j).continuous.abs).continuousOn.le_sSup_image_Icc
      (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))

/-- Parameterized explicit DG/SDC sweep with subinterval predictor weights `σ : Fin p → ℝ`. -/
def genSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    Fin (p + 1) → E :=
  Fin.induction
    (u_n + (dt / 2) • ∑ j : Fin (p + 1),
      (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j))
    (fun m curr ↦
      curr + σ m • (f (radauNode t_n dt p m.castSucc) curr -
          f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j))

lemma genSweep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    genSweep p σ f t_n dt u_n U 0 =
      u_n + (dt / 2) • ∑ j : Fin (p + 1),
        (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_zero _ _

lemma genSweep_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E)
    (m : Fin p) :
    genSweep p σ f t_n dt u_n U m.succ =
      genSweep p σ f t_n dt u_n U m.castSucc +
        σ m • (f (radauNode t_n dt p m.castSucc) (genSweep p σ f t_n dt u_n U m.castSucc) -
          f (radauNode t_n dt p m.castSucc) (U m.castSucc)) +
        (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j) :=
  Fin.induction_succ _ _ m

lemma exSDGSweep_eq_genSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDGSweep p f t_n dt u_n U =
      genSweep p (fun m ↦ (dt / 2) * radauRefWeight p m.castSucc) f t_n dt u_n U := rfl

lemma exSDCSweep_eq_genSweep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    exSDCSweep p f t_n dt u_n U =
      genSweep p (fun m ↦ radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc)
        f t_n dt u_n U := by
  ext i
  refine Fin.induction ?_ (fun m ih ↦ ?_) i
  · rw [exSDCSweep_zero, genSweep_zero]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sdcInitWeight_eq_sdgMatrixLWave_zero_mul_radauRefWeight]
  · rw [exSDCSweep_succ, genSweep_succ, ih]
    congr 1
    exact congrArg ((dt / 2) • ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [sdcWeight_eq_sdgMatrixLWave_mul_radauRefWeight])

lemma genSweep_eq_self_of_radauCollocation {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) {Y : Fin (p + 1) → E}
    (hY : (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n Y) :
    genSweep p σ f t_n dt u_n Y = Y := by
  obtain ⟨h0, hm⟩ := (radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave).mp hY
  ext i
  refine Fin.induction ?_ (fun m ih ↦ ?_) i
  · rw [genSweep_zero, ← h0]
  · rw [genSweep_succ, ih, sub_self, smul_zero, add_zero, ← hm m]

/-- `O(dt)` sweep contraction / stability bound for `genSweep` in any normed space `E`. -/
lemma norm_genSweep_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) {f : ℝ → E → E} {t_n dt L : ℝ} (hdt : 0 < dt) (hL : 0 ≤ L)
    (hσ : ∀ m : Fin p, |σ m| ≤ dt)
    (hf_lip : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (u_n v_n : E) (U V : Fin (p + 1) → E) :
    ‖genSweep p σ f t_n dt u_n U - genSweep p σ f t_n dt v_n V‖ ≤
      (1 + dt * L) ^ p * ‖u_n - v_n‖ +
        dt * (L * ((p + 1 : ℝ) * (1 + dt * L) ^ p * (1 + sdgQuadBound p))) * ‖U - V‖ := by
  let Q := sdgQuadBound p
  have hQ : 0 ≤ Q := sdgQuadBound_nonneg p
  let A : ℝ := 1 + dt * L
  have hA1 : 1 ≤ A := by linarith [mul_nonneg hdt.le hL]
  have hrow_diff : ∀ i : Fin (p + 1),
      ‖(dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p i j * radauRefWeight p j) •
            (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j))‖ ≤
        dt * L * Q * ‖U - V‖ := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (dt / 2) * ‖∑ j : Fin (p + 1),
            (sdgMatrixLWave p i j * radauRefWeight p j) •
              (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j))‖
        ≤ (dt / 2) * ∑ j : Fin (p + 1),
            |sdgMatrixLWave p i j * radauRefWeight p j| *
              ‖f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j)‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (by positivity)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (dt / 2) * ∑ j : Fin (p + 1),
            (2 * sSup ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1)) *
              (L * ‖U - V‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact mul_le_mul (abs_sdgMatrixLWave_mul_radauRefWeight_le i j)
            ((hf_lip _ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U - V) j) hL))
            (norm_nonneg _)
            (mul_nonneg (by norm_num) ((abs_nonneg _).trans
              (((radauLagrange p j).continuous.abs).continuousOn.le_sSup_image_Icc
                (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))))
      _ = dt * L * Q * ‖U - V‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          simp only [Q, sdgQuadBound]; ring
  have hcomp : ∀ m : Fin (p + 1),
      ‖genSweep p σ f t_n dt u_n U m - genSweep p σ f t_n dt v_n V m‖ ≤
        A ^ (m : ℕ) * ‖u_n - v_n‖ +
          dt * L * (∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q) + Q * A ^ (m : ℕ)) *
            ‖U - V‖ := by
    intro m
    refine Fin.induction ?_ (fun k ih ↦ ?_) m
    · rw [genSweep_zero, genSweep_zero]
      have hsplit : (u_n + (dt / 2) • ∑ j : Fin (p + 1),
            (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j)) -
          (v_n + (dt / 2) • ∑ j : Fin (p + 1),
            (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (V j)) =
          (u_n - v_n) + (dt / 2) • ∑ j : Fin (p + 1),
            (sdgMatrixLWave p 0 j * radauRefWeight p j) •
              (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j)) := by
        simp only [Finset.sum_sub_distrib, smul_sub]
        abel
      rw [hsplit]
      have h0 : ‖u_n - v_n‖ +
          ‖(dt / 2) • ∑ j : Fin (p + 1), (sdgMatrixLWave p 0 j * radauRefWeight p j) •
            (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j))‖ ≤
          A ^ (0 : ℕ) * ‖u_n - v_n‖ +
            dt * L * (∑ r ∈ Finset.range 0, A ^ r * (1 + Q) + Q * A ^ (0 : ℕ)) * ‖U - V‖ := by
        calc ‖u_n - v_n‖ +
              ‖(dt / 2) • ∑ j : Fin (p + 1), (sdgMatrixLWave p 0 j * radauRefWeight p j) •
                (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j))‖
            ≤ ‖u_n - v_n‖ + dt * L * Q * ‖U - V‖ := by linarith [hrow_diff 0]
          _ = A ^ (0 : ℕ) * ‖u_n - v_n‖ +
              dt * L * (∑ r ∈ Finset.range 0, A ^ r * (1 + Q) + Q * A ^ (0 : ℕ)) * ‖U - V‖ := by
              simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_add]; ring
      exact (norm_add_le _ _).trans h0
    · rw [genSweep_succ, genSweep_succ]
      set U' := genSweep p σ f t_n dt u_n U k.castSucc
      set V' := genSweep p σ f t_n dt v_n V k.castSucc
      set δσ := σ k • ((f (radauNode t_n dt p k.castSucc) U' -
          f (radauNode t_n dt p k.castSucc) V') -
        (f (radauNode t_n dt p k.castSucc) (U k.castSucc) -
          f (radauNode t_n dt p k.castSucc) (V k.castSucc)))
      set δq := (dt / 2) • ∑ j : Fin (p + 1),
        (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
          (f (radauNode t_n dt p j) (U j) - f (radauNode t_n dt p j) (V j))
      have hsplit : (U' + σ k • (f (radauNode t_n dt p k.castSucc) U' -
              f (radauNode t_n dt p k.castSucc) (U k.castSucc)) +
            (dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
                f (radauNode t_n dt p j) (U j)) -
          (V' + σ k • (f (radauNode t_n dt p k.castSucc) V' -
              f (radauNode t_n dt p k.castSucc) (V k.castSucc)) +
            (dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
                f (radauNode t_n dt p j) (V j)) =
          (U' - V') + δσ + δq := by
        dsimp only [δσ, δq]
        simp only [Finset.sum_sub_distrib, smul_sub]
        abel
      have hσ_bd : ‖δσ‖ ≤ dt * L * (‖U' - V'‖ + ‖U - V‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        have h1a : ‖f (radauNode t_n dt p k.castSucc) U' -
            f (radauNode t_n dt p k.castSucc) V'‖ ≤ L * ‖U' - V'‖ := hf_lip _ U' V'
        have h1b : ‖f (radauNode t_n dt p k.castSucc) (U k.castSucc) -
            f (radauNode t_n dt p k.castSucc) (V k.castSucc)‖ ≤ L * ‖U - V‖ :=
          (hf_lip _ (U k.castSucc) (V k.castSucc)).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U - V) k.castSucc) hL)
        have h1 : ‖(f (radauNode t_n dt p k.castSucc) U' -
              f (radauNode t_n dt p k.castSucc) V') -
            (f (radauNode t_n dt p k.castSucc) (U k.castSucc) -
              f (radauNode t_n dt p k.castSucc) (V k.castSucc))‖ ≤
            L * (‖U' - V'‖ + ‖U - V‖) :=
          (norm_sub_le _ _).trans ((add_le_add h1a h1b).trans_eq (by ring))
        exact (mul_le_mul (hσ k) h1 (norm_nonneg _) hdt.le).trans_eq (by ring)
      have hsum_bd : ‖(U' - V') + δσ + δq‖ ≤
          A * ‖U' - V'‖ + dt * L * (1 + Q) * ‖U - V‖ := by
        have htri1 : ‖(U' - V') + δσ + δq‖ ≤ ‖(U' - V') + δσ‖ + ‖δq‖ := norm_add_le _ _
        have htri2 : ‖(U' - V') + δσ‖ ≤ ‖U' - V'‖ + ‖δσ‖ := norm_add_le _ _
        have hq := hrow_diff k.succ
        have hA_eq : ‖U' - V'‖ + dt * L * (‖U' - V'‖ + ‖U - V‖) + dt * L * Q * ‖U - V‖ =
            A * ‖U' - V'‖ + dt * L * (1 + Q) * ‖U - V‖ := by dsimp only [A]; ring
        linarith
      rw [hsplit]
      refine hsum_bd.trans ?_
      have hA_ih := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ A)
      have hsum' : A * (A ^ (k.castSucc : ℕ) * ‖u_n - v_n‖ +
            dt * L * (∑ r ∈ Finset.range (k.castSucc : ℕ), A ^ r * (1 + Q) +
              Q * A ^ (k.castSucc : ℕ)) * ‖U - V‖) +
          dt * L * (1 + Q) * ‖U - V‖ =
          A ^ (k.succ : ℕ) * ‖u_n - v_n‖ +
            dt * L * (∑ r ∈ Finset.range (k.succ : ℕ), A ^ r * (1 + Q) +
              Q * A ^ (k.succ : ℕ)) * ‖U - V‖ := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, pow_succ']
        have hmul_sum : A * ∑ x ∈ Finset.range (k : ℕ), A ^ x * (1 + Q) =
            ∑ x ∈ Finset.range (k : ℕ), A * A ^ x * (1 + Q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
        have hmul_sum' : ∑ x ∈ Finset.range (k : ℕ), A * A ^ x * (1 + Q) =
            ∑ x ∈ Finset.range (k : ℕ), (A * A ^ x + A * A ^ x * Q) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        calc A * (A ^ (k : ℕ) * ‖u_n - v_n‖ +
              dt * L * (∑ r ∈ Finset.range (k : ℕ), A ^ r * (1 + Q) + Q * A ^ (k : ℕ)) *
                ‖U - V‖) + dt * L * (1 + Q) * ‖U - V‖
            = A * A ^ (k : ℕ) * ‖u_n - v_n‖ + dt * L * (1 + Q) * ‖U - V‖ +
                dt * L * (A * ∑ r ∈ Finset.range (k : ℕ), A ^ r * (1 + Q)) * ‖U - V‖ +
                dt * L * (Q * (A * A ^ (k : ℕ))) * ‖U - V‖ := by ring
          _ = A * A ^ (k : ℕ) * ‖u_n - v_n‖ + dt * L * (1 + Q) * ‖U - V‖ +
                dt * L * (∑ x ∈ Finset.range (k : ℕ), A * A ^ x * (1 + Q)) * ‖U - V‖ +
                dt * L * (Q * (A * A ^ (k : ℕ))) * ‖U - V‖ := by rw [hmul_sum]
          _ = A * A ^ (k : ℕ) * ‖u_n - v_n‖ +
                dt * L * (∑ x ∈ Finset.range (k : ℕ), A * A ^ x * (1 + Q) + (1 + Q) +
                  Q * (A * A ^ (k : ℕ))) * ‖U - V‖ := by ring
      linarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ (hcomp m).trans ?_
  have hm_le : (m : ℕ) ≤ p := Nat.lt_succ_iff.mp m.isLt
  have h1 : A ^ (m : ℕ) ≤ A ^ p := pow_le_pow_right₀ hA1 hm_le
  have hpow_le : ∀ r ∈ Finset.range (m : ℕ), A ^ r ≤ A ^ p := fun r hr ↦
    pow_le_pow_right₀ hA1 ((Finset.mem_range.mp hr).le.trans hm_le)
  have hsum : ∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q) + Q * A ^ (m : ℕ) ≤
      (p + 1 : ℝ) * A ^ p * (1 + Q) := by
    have hgeom_sum : ∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q) ≤
        (p : ℝ) * A ^ p * (1 + Q) := by
      calc ∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q)
          ≤ ∑ _r ∈ Finset.range (m : ℕ), A ^ p * (1 + Q) :=
            Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hpow_le r hr) (by positivity)
        _ = ((m : ℕ) : ℝ) * A ^ p * (1 + Q) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (p : ℝ) * A ^ p * (1 + Q) := by gcongr
    have hQ_term : Q * A ^ (m : ℕ) ≤ 1 * A ^ p * (1 + Q) := by
      calc Q * A ^ (m : ℕ) ≤ (1 + Q) * A ^ p := by gcongr; linarith
        _ = 1 * A ^ p * (1 + Q) := by ring
    linarith
  have h1_mul := mul_le_mul_of_nonneg_right h1 (norm_nonneg (u_n - v_n))
  have h2_mul : dt * L * (∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q) + Q * A ^ (m : ℕ)) *
      ‖U - V‖ ≤ dt * (L * ((p + 1 : ℝ) * A ^ p * (1 + Q))) * ‖U - V‖ := by
    calc dt * L * (∑ r ∈ Finset.range (m : ℕ), A ^ r * (1 + Q) + Q * A ^ (m : ℕ)) * ‖U - V‖
        ≤ dt * L * ((p + 1 : ℝ) * A ^ p * (1 + Q)) * ‖U - V‖ := by gcongr
      _ = dt * (L * ((p + 1 : ℝ) * A ^ p * (1 + Q))) * ‖U - V‖ := by ring
  exact add_le_add h1_mul h2_mul

/-- Stability bound for `exSDGInit`. -/
lemma norm_exSDGInit_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {f : ℝ → E → E} {t_n dt L : ℝ} (hdt : 0 < dt) (hL : 0 ≤ L)
    (hf_lip : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (u_n v_n : E) :
    ‖exSDGInit p f t_n dt u_n - exSDGInit p f t_n dt v_n‖ ≤
      (1 + dt * L) ^ (p + 1) * ‖u_n - v_n‖ := by
  let A : ℝ := 1 + dt * L
  have hA1 : 1 ≤ A := by linarith [mul_nonneg hdt.le hL]
  have hcomp : ∀ m : Fin (p + 1),
      ‖exSDGInit p f t_n dt u_n m - exSDGInit p f t_n dt v_n m‖ ≤
        A ^ ((m : ℕ) + 1) * ‖u_n - v_n‖ := fun m ↦ by
    refine Fin.induction ?_ (fun k ih ↦ ?_) m
    · rw [exSDGInit_zero, exSDGInit_zero]
      have hsplit : (u_n + (radauNode t_n dt p 0 - t_n) • f t_n u_n) -
          (v_n + (radauNode t_n dt p 0 - t_n) • f t_n v_n) =
          (u_n - v_n) + (radauNode t_n dt p 0 - t_n) • (f t_n u_n - f t_n v_n) := by
        rw [smul_sub]; abel
      rw [hsplit]
      have h0_le : |radauNode t_n dt p 0 - t_n| ≤ dt := by
        rw [abs_of_nonneg (radauNode_zero_sub_nonneg hdt p)]
        exact radauNode_zero_sub_le_dt hdt p
      calc ‖(u_n - v_n) + (radauNode t_n dt p 0 - t_n) • (f t_n u_n - f t_n v_n)‖
          ≤ ‖u_n - v_n‖ + ‖(radauNode t_n dt p 0 - t_n) • (f t_n u_n - f t_n v_n)‖ :=
            norm_add_le _ _
        _ = ‖u_n - v_n‖ + |radauNode t_n dt p 0 - t_n| * ‖f t_n u_n - f t_n v_n‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u_n - v_n‖ + dt * (L * ‖u_n - v_n‖) := by gcongr; exact hf_lip t_n u_n v_n
        _ = A ^ (0 + 1) * ‖u_n - v_n‖ := by simp [A]; ring
    · rw [exSDGInit_succ, exSDGInit_succ]
      set U' := exSDGInit p f t_n dt u_n k.castSucc
      set V' := exSDGInit p f t_n dt v_n k.castSucc
      have hsplit : (U' + (radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc) •
            f (radauNode t_n dt p k.castSucc) U') -
          (V' + (radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc) •
            f (radauNode t_n dt p k.castSucc) V') =
          (U' - V') + (radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc) •
            (f (radauNode t_n dt p k.castSucc) U' - f (radauNode t_n dt p k.castSucc) V') := by
        rw [smul_sub]; abel
      rw [hsplit]
      have hk_le : |radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc| ≤ dt := by
        rw [abs_of_nonneg (radauNode_sub_nonneg hdt k)]
        exact radauNode_sub_le_dt hdt k
      calc ‖(U' - V') + (radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc) •
              (f (radauNode t_n dt p k.castSucc) U' - f (radauNode t_n dt p k.castSucc) V')‖
          ≤ ‖U' - V'‖ + ‖(radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc) •
              (f (radauNode t_n dt p k.castSucc) U' - f (radauNode t_n dt p k.castSucc) V')‖ :=
            norm_add_le _ _
        _ = ‖U' - V'‖ + |radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc| *
              ‖f (radauNode t_n dt p k.castSucc) U' - f (radauNode t_n dt p k.castSucc) V'‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖U' - V'‖ + dt * (L * ‖U' - V'‖) := by gcongr; exact hf_lip _ U' V'
        _ = A * ‖U' - V'‖ := by dsimp only [A]; ring
        _ ≤ A * (A ^ ((k.castSucc : ℕ) + 1) * ‖u_n - v_n‖) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = A ^ ((k.succ : ℕ) + 1) * ‖u_n - v_n‖ := by
            simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']; ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ (hcomp m).trans ?_
  gcongr; exact Nat.lt_succ_iff.mp m.isLt

/-- Global Lipschitz-increment step bound for `genSweep` iterates in any normed space `E`. -/
lemma norm_genSweep_iterate_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) {f : ℝ → E → E} {t_n dt L : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1)
    (hL : 0 ≤ L) (hσ : ∀ m : Fin p, |σ m| ≤ dt)
    (hf_lip : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (K : ℕ) (u_n v_n : E) :
    ‖(genSweep p σ f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n) -
        (genSweep p σ f t_n dt v_n)^[K] (exSDGInit p f t_n dt v_n)‖ ≤
      (1 + dt * ((((p + 1 : ℝ) * (1 + L) ^ (p + 1) * L +
        L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p)) + 1) ^ K) *
        ((p + 1 : ℝ) * (1 + L) ^ (p + 1) * L +
          L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))))) * ‖u_n - v_n‖ := by
  let Q := sdgQuadBound p
  have hQ : 0 ≤ Q := sdgQuadBound_nonneg p
  let A_dt : ℝ := 1 + dt * L
  let A_1 : ℝ := 1 + L
  have hAdt_le_A1 : A_dt ≤ A_1 := by
    have : dt * L ≤ 1 * L := mul_le_mul_of_nonneg_right hdt1 hL
    linarith
  have hAdt_nn : 0 ≤ A_dt := by positivity
  have hA1_1 : 1 ≤ A_1 := by linarith
  let C_u : ℝ := (p + 1 : ℝ) * A_1 ^ (p + 1) * L
  let C_V : ℝ := L * ((p + 1 : ℝ) * A_1 ^ p * (1 + Q))
  have hC_u_nn : 0 ≤ C_u := by positivity
  have hC_V_nn : 0 ≤ C_V := by positivity
  have hinit_pow : (1 + dt * L) ^ (p + 1) ≤ 1 + dt * C_u := by
    have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) dt,
        HasDerivAt (fun s : ℝ ↦ (1 + s * L) ^ (p + 1))
          (((p + 1 : ℕ) : ℝ) * (1 + t * L) ^ p * L) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * L) L t := by
        simpa using ((hasDerivAt_id t).mul_const L).const_add (1 : ℝ)
      have h2 := h1.pow (p + 1)
      have h2' : HasDerivAt (fun s : ℝ ↦ (1 + s * L) ^ (p + 1))
          (((p + 1 : ℕ) : ℝ) * (1 + t * L) ^ p * L) t := by
        convert h2 using 1
        simp only [Nat.add_sub_cancel]
      exact h2'
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) dt)
      (f := fun s : ℝ ↦ (1 + s * L) ^ (p + 1))
      (f' := fun s : ℝ ↦ ((p + 1 : ℕ) : ℝ) * (1 + s * L) ^ p * L)
      (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) (fun t ht ↦ by
        have ht_nn : 0 ≤ 1 + t * L := by linarith [mul_nonneg ht.1 hL]
        have hderiv_nn : 0 ≤ ((p + 1 : ℕ) : ℝ) * (1 + t * L) ^ p * L :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht_nn p)) hL
        rw [Real.norm_eq_abs, abs_of_nonneg hderiv_nn]
        have ht1 : t ≤ 1 := ht.2.trans hdt1
        have hlt : 1 + t * L ≤ A_1 := by linarith [mul_le_mul_of_nonneg_right ht1 hL]
        have hpow : (1 + t * L) ^ p ≤ A_1 ^ (p + 1) :=
          (pow_le_pow_left₀ ht_nn hlt p).trans (pow_le_pow_right₀ hA1_1 (Nat.le_succ p))
        have hcast : ((p + 1 : ℕ) : ℝ) = (p + 1 : ℝ) := by push_cast; rfl
        rw [hcast]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) hL)
      (convex_Icc 0 dt) (Set.left_mem_Icc.mpr hdt.le) (Set.right_mem_Icc.mpr hdt.le)
    have hpow_ge1 : 1 ≤ (1 + dt * L) ^ (p + 1) :=
      one_le_pow₀ (by linarith [mul_nonneg hdt.le hL])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hdt, zero_mul, add_zero, one_pow,
      abs_of_nonneg (sub_nonneg.mpr hpow_ge1)] at hmv
    linarith
  have hinit_bd : ‖exSDGInit p f t_n dt u_n - exSDGInit p f t_n dt v_n‖ ≤
      (1 + dt * C_u) * ‖u_n - v_n‖ :=
    (norm_exSDGInit_sub_le p hdt hL hf_lip u_n v_n).trans
      (mul_le_mul_of_nonneg_right hinit_pow (norm_nonneg _))
  have hsweep_bd : ∀ U V : Fin (p + 1) → E,
      ‖genSweep p σ f t_n dt u_n U - genSweep p σ f t_n dt v_n V‖ ≤
        (1 + dt * C_u) * ‖u_n - v_n‖ + dt * C_V * ‖U - V‖ := fun U V ↦ by
    have hraw := norm_genSweep_sub_le (t_n := t_n) p σ hdt hL hσ hf_lip u_n v_n U V
    have hpow_u : (1 + dt * L) ^ p ≤ 1 + dt * C_u :=
      (pow_le_pow_right₀ (by linarith [mul_nonneg hdt.le hL]) (Nat.le_succ p)).trans hinit_pow
    have hpow_V : (1 + dt * L) ^ p ≤ A_1 ^ p := pow_le_pow_left₀ hAdt_nn hAdt_le_A1 p
    have h1 := mul_le_mul_of_nonneg_right hpow_u (norm_nonneg (u_n - v_n))
    have h2 : dt * (L * ((p + 1 : ℝ) * (1 + dt * L) ^ p * (1 + Q))) * ‖U - V‖ ≤
        dt * C_V * ‖U - V‖ := by
      dsimp only [C_V]; gcongr
    exact hraw.trans (add_le_add h1 h2)
  let B : ℝ := C_u + C_V + 1
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith
  have hrec : ∀ k : ℕ, ‖(genSweep p σ f t_n dt u_n)^[k] (exSDGInit p f t_n dt u_n) -
      (genSweep p σ f t_n dt v_n)^[k] (exSDGInit p f t_n dt v_n)‖ ≤
      (1 + dt * (B ^ k * (C_u + C_V))) * ‖u_n - v_n‖ := by
    intro k
    induction k with
    | zero =>
      refine hinit_bd.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : C_u ≤ B ^ 0 * (C_u + C_V) := by
        simp only [pow_zero, one_mul, le_add_iff_nonneg_right]; exact hC_V_nn
      linarith [mul_le_mul_of_nonneg_left this hdt.le]
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 : (1 + dt * C_u) * ‖u_n - v_n‖ +
          dt * C_V * ‖(genSweep p σ f t_n dt u_n)^[m] (exSDGInit p f t_n dt u_n) -
            (genSweep p σ f t_n dt v_n)^[m] (exSDGInit p f t_n dt v_n)‖ ≤
          (1 + dt * C_u) * ‖u_n - v_n‖ +
            dt * C_V * ((1 + dt * (B ^ m * (C_u + C_V))) * ‖u_n - v_n‖) := by
        linarith [mul_le_mul_of_nonneg_left ih (mul_nonneg hdt.le hC_V_nn)]
      have hstep_le : (1 + dt * C_u) * ‖u_n - v_n‖ +
          dt * C_V * ((1 + dt * (B ^ m * (C_u + C_V))) * ‖u_n - v_n‖) ≤
          (1 + dt * (C_u + C_V + C_V * (B ^ m * (C_u + C_V)))) * ‖u_n - v_n‖ := by
        have hdt2 : dt * dt ≤ dt := by nlinarith [hdt.le, hdt1]
        have hc : dt * C_V * (dt * (B ^ m * (C_u + C_V))) ≤
            dt * (C_V * (B ^ m * (C_u + C_V))) := by
          have : 0 ≤ C_V * (B ^ m * (C_u + C_V)) := by positivity
          calc dt * C_V * (dt * (B ^ m * (C_u + C_V)))
              = (dt * dt) * (C_V * (B ^ m * (C_u + C_V))) := by ring
            _ ≤ dt * (C_V * (B ^ m * (C_u + C_V))) := mul_le_mul_of_nonneg_right hdt2 this
        have hsum1 : 1 + dt * (C_u + C_V) + dt * C_V * (dt * (B ^ m * (C_u + C_V))) ≤
            1 + dt * (C_u + C_V) + dt * (C_V * (B ^ m * (C_u + C_V))) := by linarith
        calc (1 + dt * C_u) * ‖u_n - v_n‖ +
              dt * C_V * ((1 + dt * (B ^ m * (C_u + C_V))) * ‖u_n - v_n‖)
            = (1 + dt * (C_u + C_V) + dt * C_V * (dt * (B ^ m * (C_u + C_V)))) *
                ‖u_n - v_n‖ := by ring
          _ ≤ (1 + dt * (C_u + C_V) + dt * (C_V * (B ^ m * (C_u + C_V)))) * ‖u_n - v_n‖ :=
              mul_le_mul_of_nonneg_right hsum1 (norm_nonneg _)
          _ = (1 + dt * (C_u + C_V + C_V * (B ^ m * (C_u + C_V)))) * ‖u_n - v_n‖ := by ring
      have hBm : 1 ≤ B ^ m := one_le_pow₀ hB1
      have hcoef : C_u + C_V + C_V * (B ^ m * (C_u + C_V)) ≤ B ^ (m + 1) * (C_u + C_V) := by
        have h0 : C_u + C_V ≤ 1 * (B ^ m * (C_u + C_V)) := by
          simpa using le_mul_of_one_le_left (add_nonneg hC_u_nn hC_V_nn) hBm
        have h0' : C_u + C_V + C_V * (B ^ m * (C_u + C_V)) ≤
            1 * (B ^ m * (C_u + C_V)) + C_V * (B ^ m * (C_u + C_V)) := by linarith
        calc C_u + C_V + C_V * (B ^ m * (C_u + C_V))
            ≤ 1 * (B ^ m * (C_u + C_V)) + C_V * (B ^ m * (C_u + C_V)) := h0'
          _ ≤ (C_u + C_V + 1) * (B ^ m * (C_u + C_V)) := by
              have : 0 ≤ B ^ m * (C_u + C_V) :=
                mul_nonneg (pow_nonneg (by positivity : 0 ≤ B) m) (add_nonneg hC_u_nn hC_V_nn)
              nlinarith
          _ = B ^ (m + 1) * (C_u + C_V) := by dsimp only [B]; rw [pow_succ']; ring
      have h2 : (1 + dt * (C_u + C_V + C_V * (B ^ m * (C_u + C_V)))) * ‖u_n - v_n‖ ≤
          (1 + dt * (B ^ (m + 1) * (C_u + C_V))) * ‖u_n - v_n‖ :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hcoef hdt.le])
          (norm_nonneg _)
      exact ((hsweep_bd _ _).trans h1).trans (hstep_le.trans h2)
  exact hrec K

/-- `O(dt^2)` error bound for the explicit Euler initialization `exSDGInit` on `[t_n, t_n + dt]`. -/
lemma norm_exSDGInit_sub_exact_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (p : ℕ) {f : ℝ → E → E} {y : ℝ → E} {t_n dt L B2 : ℝ} (hdt : 0 < dt)
    (hL : 0 ≤ L) (hB2 : 0 ≤ B2)
    (hf_lip : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hode : ∀ t ∈ Set.Icc t_n (t_n + dt), HasDerivAt y (f t (y t)) t)
    (hy_cd2 : ContDiffOn ℝ 2 y (Set.Icc t_n (t_n + dt)))
    (hy_b2 : ∀ t ∈ Set.Icc t_n (t_n + dt),
      ‖iteratedDerivWithin 2 y (Set.Icc t_n (t_n + dt)) t‖ ≤ B2) :
    ∀ m : Fin (p + 1),
      ‖exSDGInit p f t_n dt (y t_n) m - y (radauNode t_n dt p m)‖ ≤
        (1 + dt * L) ^ (m : ℕ) * ((m : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
  let I : Set ℝ := Set.Icc t_n (t_n + dt)
  have hab : t_n < t_n + dt := by linarith
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have ht_mem : ∀ j : Fin (p + 1), radauNode t_n dt p j ∈ I := fun j ↦
    Set.Ioc_subset_Icc_self (radauNode_mem_Ioc (t_n := t_n) hdt p j)
  have htn_mem : t_n ∈ I := Set.left_mem_Icc.mpr hab.le
  have hy'_cd1 : ContDiffOn ℝ 1 (derivWithin y I) I :=
    hy_cd2.derivWithin huI (by norm_cast)
  have htaylor_step : ∀ a b : ℝ, a ∈ I → b ∈ I → a ≤ b → b - a ≤ dt →
      ‖y a + (b - a) • f a (y a) - y b‖ ≤ (B2 / 2) * dt ^ 2 := fun a b ha hb hab_le hlen ↦ by
    have hsub : Set.Icc a b ⊆ I := Set.Icc_subset_Icc ha.1 hb.2
    have hy'_cont : ContinuousOn (derivWithin y I) (Set.Icc a b) :=
      hy'_cd1.continuousOn.mono hsub
    have hftc : (∫ s in a..b, f s (y s)) = y b - y a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ ?_) ?_
      · rw [Set.uIcc_of_le hab_le] at hs
        exact hode s (hsub hs)
      · have heq : Set.EqOn (fun s ↦ f s (y s)) (derivWithin y I) (Set.Icc a b) := fun s hs ↦
          ((hode s (hsub hs)).hasDerivWithinAt.derivWithin (huI s (hsub hs))).symm
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab_le]
        exact ((hy'_cont.congr heq).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hsub_int : y b - (y a + (b - a) • f a (y a)) =
        ∫ s in a..b, (derivWithin y I s - derivWithin y I a) := by
      have hconst : (∫ _s in a..b, derivWithin y I a) = (b - a) • derivWithin y I a := by
        simp [intervalIntegral.integral_const]
      have hderiv_a : derivWithin y I a = f a (y a) :=
        (hode a ha).hasDerivWithinAt.derivWithin (huI a ha)
      have hleft : (∫ s in a..b, derivWithin y I s) = y b - y a := by
        rw [← hftc]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hab_le] at hs
        exact (hode s (hsub hs)).hasDerivWithinAt.derivWithin (huI s (hsub hs))
      rw [intervalIntegral.integral_sub (hy'_cont.intervalIntegrable_of_Icc hab_le)
        intervalIntegrable_const, hleft, hconst, hderiv_a]
      abel
    have hy'_diff : DifferentiableOn ℝ (derivWithin y I) I :=
      hy'_cd1.differentiableOn one_ne_zero
    have hmv_bd : ∀ s ∈ Set.uIoc a b, ‖derivWithin y I s - derivWithin y I a‖ ≤ B2 * (s - a) :=
      fun s hs ↦ by
        rw [Set.uIoc_of_le hab_le] at hs
        have hs_mem : s ∈ I := ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
        have hsub_as : Set.Icc a s ⊆ I := Set.Icc_subset_Icc ha.1 hs_mem.2
        have hm := Convex.norm_image_sub_le_of_norm_fderivWithin_le
          (fun t ht ↦ (hy'_diff t (hsub_as ht)).mono hsub_as)
          (fun t ht ↦ by
            have htI : t ∈ I := hsub_as ht
            have heq : fderivWithin ℝ (derivWithin y I) (Set.Icc a s) t =
                fderivWithin ℝ (derivWithin y I) I t :=
              fderivWithin_subset hsub_as (uniqueDiffOn_Icc hs.1 t ht) (hy'_diff t htI)
            rw [heq, ← norm_derivWithin_eq_norm_fderivWithin]
            have heq2 : derivWithin (derivWithin y I) I t = iteratedDerivWithin 2 y I t := by
              rw [iteratedDerivWithin_succ', iteratedDerivWithin_one]
            rw [heq2]
            exact hy_b2 t htI)
          (convex_Icc a s) (Set.left_mem_Icc.mpr hs.1.le) (Set.right_mem_Icc.mpr hs.1.le)
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)] using hm
    rw [norm_sub_rev, hsub_int]
    have hg_int : IntervalIntegrable (fun s ↦ B2 * (s - a)) volume a b :=
      (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le hab_le
      (Filter.Eventually.of_forall fun s hs ↦ hmv_bd s (by rwa [Set.uIoc_of_le hab_le])) hg_int
    have hint_eval : ∫ s in a..b, B2 * (s - a) = B2 * ((b - a) ^ 2 / 2) := by
      have hlin : (∫ s in a..b, (s - a)) = (b - a) ^ 2 / 2 := by
        have hderiv_sq : ∀ t ∈ Set.uIcc a b,
            HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / 2) (t - a) t := fun t _ ↦ by
          have h1 := ((hasDerivAt_id t).sub_const a).pow 2
          simpa using h1.div_const 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq
          ((continuous_id.sub continuous_const).intervalIntegrable a b)]
        ring
      rw [intervalIntegral.integral_const_mul, hlin]
    rw [hint_eval] at hint_bd
    calc ‖∫ s in a..b, (derivWithin y I s - derivWithin y I a)‖
        ≤ B2 * ((b - a) ^ 2 / 2) := hint_bd
      _ ≤ B2 * (dt ^ 2 / 2) := by
          gcongr
      _ = (B2 / 2) * dt ^ 2 := by ring
  intro m
  refine Fin.induction ?_ (fun k ih ↦ ?_) m
  · rw [exSDGInit_zero]
    simpa using htaylor_step t_n (radauNode t_n dt p 0) htn_mem (ht_mem 0)
      (lt_radauNode_zero (t_n := t_n) hdt p).le (radauNode_zero_sub_le_dt hdt p)
  · rw [exSDGInit_succ]
    set U_k := exSDGInit p f t_n dt (y t_n) k.castSucc
    set h_k := radauNode t_n dt p k.succ - radauNode t_n dt p k.castSucc
    have hhk_nn : 0 ≤ h_k := radauNode_sub_nonneg hdt k
    have hhk_le : h_k ≤ dt := radauNode_sub_le_dt hdt k
    have hsplit : (U_k + h_k • f (radauNode t_n dt p k.castSucc) U_k) -
        y (radauNode t_n dt p k.succ) =
        ((U_k - y (radauNode t_n dt p k.castSucc)) +
          h_k • (f (radauNode t_n dt p k.castSucc) U_k -
            f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)))) +
        (y (radauNode t_n dt p k.castSucc) +
          h_k • f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)) -
          y (radauNode t_n dt p k.succ)) := by
      rw [smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(U_k - y (radauNode t_n dt p k.castSucc)) +
          h_k • (f (radauNode t_n dt p k.castSucc) U_k -
            f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)))‖ ≤
        (1 + dt * L) * ‖U_k - y (radauNode t_n dt p k.castSucc)‖ := by
      calc ‖(U_k - y (radauNode t_n dt p k.castSucc)) +
            h_k • (f (radauNode t_n dt p k.castSucc) U_k -
              f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)))‖
          ≤ ‖U_k - y (radauNode t_n dt p k.castSucc)‖ +
              h_k * ‖f (radauNode t_n dt p k.castSucc) U_k -
                f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc))‖ := by
            simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hhk_nn] using norm_add_le
              (U_k - y (radauNode t_n dt p k.castSucc))
              (h_k • (f (radauNode t_n dt p k.castSucc) U_k -
                f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc))))
        _ ≤ ‖U_k - y (radauNode t_n dt p k.castSucc)‖ +
              dt * (L * ‖U_k - y (radauNode t_n dt p k.castSucc)‖) := by
            gcongr; exact hf_lip _ _ _
        _ = (1 + dt * L) * ‖U_k - y (radauNode t_n dt p k.castSucc)‖ := by ring
    have h2 : ‖y (radauNode t_n dt p k.castSucc) +
          h_k • f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)) -
          y (radauNode t_n dt p k.succ)‖ ≤ (B2 / 2) * dt ^ 2 :=
      htaylor_step (radauNode t_n dt p k.castSucc) (radauNode t_n dt p k.succ)
        (ht_mem k.castSucc) (ht_mem k.succ)
        ((strictMono_radauNode (t_n := t_n) hdt p).monotone Fin.castSucc_lt_succ.le) hhk_le
    have hA_pow : 1 ≤ (1 + dt * L) ^ ((k.castSucc : ℕ) + 1) :=
      one_le_pow₀ (by linarith [mul_nonneg hdt.le hL])
    have h2' : (B2 / 2) * dt ^ 2 ≤ (1 + dt * L) ^ ((k.castSucc : ℕ) + 1) * (B2 / 2) * dt ^ 2 := by
      have hc : 0 ≤ (B2 / 2) * dt ^ 2 := by positivity
      calc (B2 / 2) * dt ^ 2 = 1 * ((B2 / 2) * dt ^ 2) := (one_mul _).symm
        _ ≤ (1 + dt * L) ^ ((k.castSucc : ℕ) + 1) * ((B2 / 2) * dt ^ 2) :=
            mul_le_mul_of_nonneg_right hA_pow hc
        _ = (1 + dt * L) ^ ((k.castSucc : ℕ) + 1) * (B2 / 2) * dt ^ 2 := by ring
    calc ‖((U_k - y (radauNode t_n dt p k.castSucc)) +
            h_k • (f (radauNode t_n dt p k.castSucc) U_k -
              f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)))) +
          (y (radauNode t_n dt p k.castSucc) +
            h_k • f (radauNode t_n dt p k.castSucc) (y (radauNode t_n dt p k.castSucc)) -
            y (radauNode t_n dt p k.succ))‖
        ≤ (1 + dt * L) * ‖U_k - y (radauNode t_n dt p k.castSucc)‖ + (B2 / 2) * dt ^ 2 :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ (1 + dt * L) * ((1 + dt * L) ^ (k.castSucc : ℕ) * ((k.castSucc : ℝ) + 1) *
              (B2 / 2) * dt ^ 2) +
            (1 + dt * L) ^ ((k.castSucc : ℕ) + 1) * (B2 / 2) * dt ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) h2'
      _ = (1 + dt * L) ^ (k.succ : ℕ) * ((k.succ : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
          simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, pow_succ']
          ring

/-- Local truncation error of `K` sweeps of `genSweep` against `y(t_n + dt)` on `[t_n, t_n + dt]`
under global Lipschitz constant `L` and solution derivative bounds. -/
lemma norm_genSweep_iterate_last_sub_exact_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p K : ℕ) (σ : Fin p → ℝ) {f : ℝ → E → E} {y : ℝ → E}
    {t_n dt L B2 B_coll C_coll : ℝ} (hdt : 0 < dt) (hdt1 : dt ≤ 1)
    (hL : 0 ≤ L) (hB2 : 0 ≤ B2) (hBc : 0 ≤ B_coll) (hCc : 0 ≤ C_coll)
    (hσ : ∀ m : Fin p, |σ m| ≤ dt)
    (hf_lip : ∀ t u v, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hstep_coll : dt * (radauCollocationTableau p).rowSumNorm * L ≤ 1 / 2)
    (hode : ∀ t ∈ Set.Icc t_n (t_n + dt), HasDerivAt y (f t (y t)) t)
    (hy_cd_coll : ContDiffOn ℝ (2 * p + 2) y (Set.Icc t_n (t_n + dt)))
    (hy_b2 : ∀ t ∈ Set.Icc t_n (t_n + dt),
      ‖iteratedDerivWithin 2 y (Set.Icc t_n (t_n + dt)) t‖ ≤ B2)
    (hy_bc : ∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc t_n (t_n + dt),
      ‖iteratedDerivWithin k y (Set.Icc t_n (t_n + dt)) t‖ ≤ B_coll)
    (hY_super : ∀ Y : Fin (p + 1) → E,
      (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt (y t_n) Y →
        ‖Y (Fin.last p) - y (t_n + dt)‖ ≤ C_coll * dt ^ (2 * p + 2)) :
    let C_init := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
      2 * (B_coll / ((p + 1).factorial : ℝ))
    let C_sweep := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
    ‖(genSweep p σ f t_n dt (y t_n))^[K] (exSDGInit p f t_n dt (y t_n)) (Fin.last p) -
        y (t_n + dt)‖ ≤
      (C_coll + C_sweep ^ K * C_init) * dt ^ (min (2 * p + 1) (K + 1) + 1) := by
  dsimp only
  set T := radauCollocationTableau p
  have hY_ex : ∃! Y : Fin (p + 1) → E, T.IsStageSolutionNonauto f t_n dt (y t_n) Y :=
    T.existsUnique_isStageSolutionNonauto (θ := 1 / 2) (fun _ u v ↦ hf_lip _ u v) hL
      ⟨by norm_num, by norm_num⟩ ((abs_of_pos hdt).symm ▸ hstep_coll) (y t_n)
  obtain ⟨Y, hY, _⟩ := hY_ex
  have hY_stage_bd : ‖Y - (fun j ↦ y (radauNode t_n dt p j))‖ ≤
      2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2) := by
    have hst := ButcherTableau.norm_collocation_stage_sub_exact_le
      (injective_radauUnitNode p) (fun j ↦ Set.Ioc_subset_Icc_self (radauUnitNode_mem_Ioc p j))
      (θ := 1 / 2) hdt (hy_cd_coll.of_le (by exact_mod_cast (by omega : p + 2 ≤ 2 * p + 2)))
      hode (fun s hs ↦ hy_bc (p + 2) (by omega) s hs) (fun _ u v ↦ hf_lip _ u v)
      hL (by norm_num) hstep_coll hY
    have hnorm_half : ((1 - (1 / 2 : ℝ))⁻¹) = 2 := by norm_num
    rw [hnorm_half] at hst
    simpa [T, radauCollocationTableau_def, radauNode_apply, mul_assoc] using hst
  have hY_out_bd : ‖Y (Fin.last p) - y (t_n + dt)‖ ≤ C_coll * dt ^ (2 * p + 2) :=
    hY_super Y hY
  let C_init : ℝ := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
    2 * (B_coll / ((p + 1).factorial : ℝ))
  let C_sweep : ℝ := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
  have hCi : 0 ≤ C_init := by positivity
  have hCs : 0 ≤ C_sweep := by dsimp only [C_sweep]; have := sdgQuadBound_nonneg p; positivity
  have h0_diff : ‖exSDGInit p f t_n dt (y t_n) - Y‖ ≤ C_init * dt ^ 2 := by
    have htri : ‖exSDGInit p f t_n dt (y t_n) - Y‖ ≤
        ‖exSDGInit p f t_n dt (y t_n) - (fun j ↦ y (radauNode t_n dt p j))‖ +
        ‖Y - (fun j ↦ y (radauNode t_n dt p j))‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
        (exSDGInit p f t_n dt (y t_n)) (fun j ↦ y (radauNode t_n dt p j)) Y
    have hinit_pi : ‖exSDGInit p f t_n dt (y t_n) - (fun j ↦ y (radauNode t_n dt p j))‖ ≤
        (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
      have hb := norm_exSDGInit_sub_exact_le p hdt hL hB2 hf_lip hode
        (hy_cd_coll.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2))) hy_b2 m
      have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_right hdt1 hL]) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
      have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
      exact hb.trans (by gcongr)
    have hY_dt2 : ‖Y - (fun j ↦ y (radauNode t_n dt p j))‖ ≤
        2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 := by
      have hpow : dt ^ (p + 2) ≤ dt ^ 2 := pow_le_pow_of_le_one hdt.le hdt1 (by omega)
      exact hY_stage_bd.trans (by gcongr)
    calc ‖exSDGInit p f t_n dt (y t_n) - Y‖
        ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 +
            2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 :=
          htri.trans (add_le_add hinit_pi hY_dt2)
      _ = C_init * dt ^ 2 := by dsimp only [C_init]; ring
  have hk_diff : ∀ k : ℕ,
      ‖(genSweep p σ f t_n dt (y t_n))^[k] (exSDGInit p f t_n dt (y t_n)) - Y‖ ≤
        C_sweep ^ k * C_init * dt ^ (k + 2) := by
    intro k
    induction k with
    | zero => simpa using h0_diff
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hfix : genSweep p σ f t_n dt (y t_n) Y = Y :=
        genSweep_eq_self_of_radauCollocation p σ f t_n dt (y t_n) hY
      conv_lhs => rw [← hfix]
      have hsw := norm_genSweep_sub_le p σ (t_n := t_n) hdt hL hσ hf_lip (y t_n) (y t_n)
        ((genSweep p σ f t_n dt (y t_n))^[m] (exSDGInit p f t_n dt (y t_n))) Y
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hsw
      have hpow_le : (1 + dt * L) ^ p ≤ (1 + L) ^ p :=
        pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_right hdt1 hL]) p
      have hQ0 : 0 ≤ 1 + sdgQuadBound p := by linarith [sdgQuadBound_nonneg p]
      have hsw' : ‖genSweep p σ f t_n dt (y t_n)
            ((genSweep p σ f t_n dt (y t_n))^[m] (exSDGInit p f t_n dt (y t_n))) -
            genSweep p σ f t_n dt (y t_n) Y‖ ≤
          dt * C_sweep *
            ‖(genSweep p σ f t_n dt (y t_n))^[m] (exSDGInit p f t_n dt (y t_n)) - Y‖ :=
        hsw.trans (by dsimp only [C_sweep]; gcongr)
      calc ‖genSweep p σ f t_n dt (y t_n)
              ((genSweep p σ f t_n dt (y t_n))^[m] (exSDGInit p f t_n dt (y t_n))) -
              genSweep p σ f t_n dt (y t_n) Y‖
          ≤ dt * C_sweep * (C_sweep ^ m * C_init * dt ^ (m + 2)) :=
            hsw'.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = C_sweep ^ (m + 1) * C_init * dt ^ (m + 1 + 2) := by
            rw [pow_succ', pow_succ']; ring
  have hlast : ‖(genSweep p σ f t_n dt (y t_n))^[K] (exSDGInit p f t_n dt (y t_n)) (Fin.last p) -
      Y (Fin.last p)‖ ≤ C_sweep ^ K * C_init * dt ^ (K + 2) :=
    (norm_le_pi_norm _ (Fin.last p)).trans (hk_diff K)
  have htri_out :
      ‖(genSweep p σ f t_n dt (y t_n))^[K] (exSDGInit p f t_n dt (y t_n)) (Fin.last p) -
        y (t_n + dt)‖ ≤
      C_sweep ^ K * C_init * dt ^ (K + 2) + C_coll * dt ^ (2 * p + 2) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Y (Fin.last p)) _).trans
      (add_le_add hlast hY_out_bd)
  have hpow1 : dt ^ (K + 2) ≤ dt ^ (min (2 * p + 1) (K + 1) + 1) :=
    pow_le_pow_of_le_one hdt.le hdt1 (by omega)
  have hpow2 : dt ^ (2 * p + 2) ≤ dt ^ (min (2 * p + 1) (K + 1) + 1) :=
    pow_le_pow_of_le_one hdt.le hdt1 (by omega)
  have h1_le : C_sweep ^ K * C_init * dt ^ (K + 2) ≤
      C_sweep ^ K * C_init * dt ^ (min (2 * p + 1) (K + 1) + 1) :=
    mul_le_mul_of_nonneg_left hpow1 (by positivity)
  have h2_le : C_coll * dt ^ (2 * p + 2) ≤
      C_coll * dt ^ (min (2 * p + 1) (K + 1) + 1) :=
    mul_le_mul_of_nonneg_left hpow2 hCc
  calc ‖(genSweep p σ f t_n dt (y t_n))^[K] (exSDGInit p f t_n dt (y t_n)) (Fin.last p) -
        y (t_n + dt)‖
      ≤ C_sweep ^ K * C_init * dt ^ (K + 2) + C_coll * dt ^ (2 * p + 2) := htri_out
    _ ≤ C_sweep ^ K * C_init * dt ^ (min (2 * p + 1) (K + 1) + 1) +
          C_coll * dt ^ (min (2 * p + 1) (K + 1) + 1) := add_le_add h1_le h2_le
    _ = (C_coll + C_sweep ^ K * C_init) * dt ^ (min (2 * p + 1) (K + 1) + 1) := by ring

end StageAnalysis


end Papers.arxiv_2312_09592
