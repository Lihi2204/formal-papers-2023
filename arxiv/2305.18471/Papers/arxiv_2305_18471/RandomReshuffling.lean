module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v2), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_18471.RandomReshufflingBase

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi

/-!
# Convergence of Randomly-Reshuffled AdaGrad (`arXiv:2305.18471v2`, Theorem 3)

Stage II conditioner growth bound (`Appendix.tex:400–445`), uniform pathwise, almost-sure,
probability-1, high-probability, and expectation convergence rates for Randomly-Reshuffled AdaGrad
(`thm: rr_adagrad`, `Main_Results.tex:377–397`), and a joint non-convex intended-domain witness
(`d = 2, n = 2`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter
open scoped InnerProductSpace RealInnerProductSpace BigOperators Topology

/-! ## Section 1: Stage II Conditioner Bound and Pathwise Convergence (`Appendix.tex:400–445`) -/

private noncomputable def rrSumCondK0 {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (rrObjective f_comp w₁₁ - fStar + η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀) +
    4 * rrStage1ConstC1 L η ν₁₀ n * ∑ l : Fin d, max (-Real.log (ν₁₀.ofLp l)) 0

private noncomputable def rrSumCondA0 {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L D₁ η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (∑ l : Fin d, ν₁₀.ofLp l) +
    4 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * ∑ l : Fin d, max (-Real.log (ν₁₀.ofLp l)) 0 +
    ((2 * D₁ / η) * rrSumCondK0 f_comp fStar L η w₁₁ ν₁₀) ^ 2

private noncomputable def rrSumCondBV (L D₁ η : ℝ) {d : ℕ}
    (ν₁₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  32 * D₁ * rrStage1ConstC1 L η ν₁₀ n * (d : ℝ) / η

private noncomputable def rrSumCondCV (L η : ℝ) (n d : ℕ) : ℝ :=
  8 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * (d : ℝ)

private noncomputable def rrSumCondSqrtU0 {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L D₁ η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let A₀ := rrSumCondA0 f_comp fStar L D₁ η w₁₁ ν₁₀
  let B_V := rrSumCondBV L D₁ η ν₁₀ n
  let C_V := rrSumCondCV L η n d
  max 1 (2 * Real.sqrt A₀ + 12 * (B_V + C_V) * Real.log (B_V + C_V + Real.exp 1))

private theorem one_le_rrSumCondSqrtU0 {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (fStar L D₁ η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) :
    1 ≤ rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀ :=
  le_max_left _ _

private theorem sqrt_add_le_sqrt_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem rrSqrtCond_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L D₀ D₁ η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp) (τ : ℕ → Equiv.Perm (Fin n))
    (hvar : IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ τ) {T : ℕ} (hT : 1 ≤ T) :
    Real.sqrt (∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l) ≤
      rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) := by
  let V := ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l
  change Real.sqrt V ≤ _
  by_cases hd : d = 0
  · subst hd
    simp only [V, Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    linarith [one_le_rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀,
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ((n : ℝ) * D₀ * (T : ℝ)))]
  by_cases hV1 : V ≤ 1
  · have h1 := one_le_rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀
    have hsq := Real.sqrt_le_sqrt hV1
    rw [Real.sqrt_one] at hsq
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg ((n : ℝ) * D₀ * (T : ℝ)))]
  push Not at hV1
  have hV_pos : 0 < V := by linarith
  rcases isRRAffineVariance_iff.mp hvar with ⟨hD₀, hD₁, hvar_step⟩
  rcases isStochasticLSmooth_iff.mp hsmooth with ⟨hL, hcomp⟩
  let f := rrObjective f_comp
  let w := rrIter f_comp η w₁₁ ν₁₀ τ
  let ν := rrCond f_comp η w₁₁ ν₁₀ τ
  let C₁ := rrStage1ConstC1 L η ν₁₀ n
  let L_neg := ∑ l : Fin d, max (-Real.log (ν₁₀.ofLp l)) 0
  let K₀ := rrSumCondK0 f_comp fStar L η w₁₁ ν₁₀
  let V₀ := ∑ l : Fin d, ν₁₀.ofLp l
  let A₀ := rrSumCondA0 f_comp fStar L D₁ η w₁₁ ν₁₀
  let B_V := rrSumCondBV L D₁ η ν₁₀ n
  let C_V := rrSumCondCV L η n d
  have hC₁ : 0 ≤ C₁ := rrStage1ConstC1_nonneg hL hη.le ν₁₀ hν n
  have hLneg : 0 ≤ L_neg := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hK₀ : 0 ≤ K₀ := by
    have hlow : 0 ≤ f w₁₁ - fStar := sub_nonneg.mpr (isLowerBoundedBy_iff.mp hfStar w₁₁)
    have hbd := rrInitBoundaryBound_nonneg f_comp hL hη.le w₁₁ ν₁₀ hν
    dsimp only [K₀, rrSumCondK0, f]
    positivity
  have hV₀ : 0 ≤ V₀ := Finset.sum_nonneg fun l _ ↦ (hν l).le
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀, rrSumCondA0]; positivity
  have hBV : 0 ≤ B_V := by dsimp only [B_V, rrSumCondBV]; positivity
  have hCV : 0 ≤ C_V := by dsimp only [C_V, rrSumCondCV]; positivity
  let S_log := ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l))
  have hSlog_le : S_log ≤ 2 * (d : ℝ) * Real.log (Real.sqrt V) + L_neg := by
    have hlogV : Real.log V = 2 * Real.log (Real.sqrt V) := by
      rw [← Real.sq_sqrt hV_pos.le, Real.log_pow]
      norm_num
    have hterm : ∀ l : Fin d,
        Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l) ≤
          Real.log V + max (-Real.log (ν₁₀.ofLp l)) 0 := fun l ↦ by
      have hpos_l := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l
      have hle_V : (ν T n).ofLp l ≤ V :=
        Finset.single_le_sum (fun l' _ ↦ (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l').le)
          (Finset.mem_univ l)
      linarith [Real.log_le_log hpos_l hle_V,
        le_max_left (-Real.log (ν₁₀.ofLp l)) (0 : ℝ)]
    calc S_log ≤ ∑ l : Fin d, (Real.log V + max (-Real.log (ν₁₀.ofLp l)) 0) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (d : ℝ) * Real.log V + L_neg := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, L_neg]
      _ = 2 * (d : ℝ) * Real.log (Real.sqrt V) + L_neg := by rw [hlogV]; ring
  have hstage1 :
      ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) ≤
        K₀ + 8 * C₁ * (d : ℝ) * Real.log (Real.sqrt V) := by
    have h1 := rrAdaGrad_stage1_sum_diff_le hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth τ hT
    have h2 := mul_le_mul_of_nonneg_left hSlog_le (by positivity : 0 ≤ 4 * C₁)
    dsimp only [f, w, ν, C₁, K₀, rrSumCondK0, S_log] at h1 h2 ⊢
    linarith
  have hpull_den :
      ((n : ℝ) * η / Real.sqrt V) * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (w k 1)‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
    have hstep : ∀ k ∈ Finset.Icc 1 T,
        ((n : ℝ) * η / Real.sqrt V) * ‖gradient f (w k 1)‖ ^ 2 ≤
          (n : ℝ) * η * ∑ l : Fin d,
            (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hsum_l : ‖gradient f (w k 1)‖ ^ 2 / Real.sqrt V ≤
          ∑ l : Fin d, (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
        rw [← sum_partialDeriv_sq f (w k 1), Finset.sum_div]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hpos_k := Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l)
        have hle_V : (ν k 1).ofLp l ≤ V :=
          (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ hk1 hkT hn (fun _ ↦ hn) l).trans
            (Finset.single_le_sum
              (fun l' _ ↦ (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l').le)
              (Finset.mem_univ l))
        exact div_le_div_of_nonneg_left (sq_nonneg _) hpos_k (Real.sqrt_le_sqrt hle_V)
      calc ((n : ℝ) * η / Real.sqrt V) * ‖gradient f (w k 1)‖ ^ 2
          = (n : ℝ) * η * (‖gradient f (w k 1)‖ ^ 2 / Real.sqrt V) := by ring
        _ ≤ (n : ℝ) * η * ∑ l : Fin d,
              (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) :=
            mul_le_mul_of_nonneg_left hsum_l (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have hnum_lb_k : ∀ k ∈ Finset.Icc 1 T,
      (1 / (2 * (n : ℝ) * D₁)) * ∑ j : Fin n, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 -
          ((n : ℝ) * L ^ 2 / D₁) *
            ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 - D₀ / D₁ ≤
        ‖gradient f (w k 1)‖ ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have haff := hvar_step k hk1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    have hcomp_sq :
        ∑ j : Fin n, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 ≤
          2 * ∑ i : Fin n, ‖gradient (f_comp i) (w k 1)‖ ^ 2 +
            2 * (n : ℝ) ^ 2 * L ^ 2 *
              ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by
      have hpt : ∀ i : Fin n,
          ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1))‖ ^ 2 ≤
            2 * ‖gradient (f_comp i) (w k 1)‖ ^ 2 +
              2 * (n : ℝ) * L ^ 2 *
                ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := fun i ↦ by
        have htri := norm_le_norm_add_norm_sub'
          (gradient (f_comp i) (w k (((τ k).symm i).1 + 1))) (gradient (f_comp i) (w k 1))
        have hsq1 : ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1))‖ ^ 2 ≤
            2 * ‖gradient (f_comp i) (w k 1)‖ ^ 2 +
              2 * ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1)) -
                gradient (f_comp i) (w k 1)‖ ^ 2 := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖gradient (f_comp i) (w k 1)‖ -
            ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1)) -
              gradient (f_comp i) (w k 1)‖)]
        have hlip := (isLSmooth_iff.mp (hcomp i)).2.2
          (w k (((τ k).symm i).1 + 1)) (w k 1)
        have hlip_sq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rw [mul_pow] at hlip_sq
        have hiter := rrIter_inner_sub_norm_sq_le f_comp η w₁₁ ν₁₀ τ k ((τ k).symm i).2.le
        have hbd : 2 * ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1)) -
              gradient (f_comp i) (w k 1)‖ ^ 2 ≤
            2 * (n : ℝ) * L ^ 2 * ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by
          calc 2 * ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1)) -
                gradient (f_comp i) (w k 1)‖ ^ 2
              ≤ 2 * (L ^ 2 * ((n : ℝ) *
                  ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (hlip_sq.trans (mul_le_mul_of_nonneg_left hiter (sq_nonneg L)))
                  (by norm_num)
            _ = 2 * (n : ℝ) * L ^ 2 *
                  ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by ring
        linarith
      have hre : ∑ j : Fin n, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 =
          ∑ i : Fin n, ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1))‖ ^ 2 := by
        rw [← Equiv.sum_comp (τ k).symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [rrGrad_def, w]
      rw [hre]
      calc ∑ i : Fin n, ‖gradient (f_comp i) (w k (((τ k).symm i).1 + 1))‖ ^ 2
          ≤ ∑ i : Fin n, (2 * ‖gradient (f_comp i) (w k 1)‖ ^ 2 +
              2 * (n : ℝ) * L ^ 2 *
                ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpt i
        _ = 2 * ∑ i : Fin n, ‖gradient (f_comp i) (w k 1)‖ ^ 2 +
              2 * (n : ℝ) ^ 2 * L ^ 2 *
                ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hcomp_scaled := mul_le_mul_of_nonneg_left hcomp_sq
      (by positivity : 0 ≤ 1 / (2 * (n : ℝ) * D₁))
    have haff_scaled := mul_le_mul_of_nonneg_left haff (by positivity : 0 ≤ 1 / D₁)
    dsimp only [f, w] at hcomp_scaled haff_scaled ⊢
    rw [show (1 / (2 * (n : ℝ) * D₁)) *
          (2 * ∑ i : Fin n, ‖gradient (f_comp i) (rrIter f_comp η w₁₁ ν₁₀ τ k 1)‖ ^ 2 +
            2 * (n : ℝ) ^ 2 * L ^ 2 *
              ∑ j : Fin n, ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) -
                rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2) =
        (1 / D₁) * ((1 / (n : ℝ)) *
          ∑ i : Fin n, ‖gradient (f_comp i) (rrIter f_comp η w₁₁ ν₁₀ τ k 1)‖ ^ 2) +
        ((n : ℝ) * L ^ 2 / D₁) *
          ∑ j : Fin n, ‖rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) -
            rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)‖ ^ 2 by
      field_simp [hn_pos.ne', hD₁.ne']] at hcomp_scaled
    rw [show (1 / D₁) * (D₀ + D₁ * ‖gradient (rrObjective f_comp)
          (rrIter f_comp η w₁₁ ν₁₀ τ k 1)‖ ^ 2) =
        D₀ / D₁ + ‖gradient (rrObjective f_comp) (rrIter f_comp η w₁₁ ν₁₀ τ k 1)‖ ^ 2 by
      field_simp [hD₁.ne']] at haff_scaled
    linarith
  have hnum_sum :
      (1 / (2 * (n : ℝ) * D₁)) * (V - V₀) - ((n : ℝ) * L ^ 2 * η ^ 2 / D₁) * S_log -
          (T : ℝ) * (D₀ / D₁) ≤
        ∑ k ∈ Finset.Icc 1 T, ‖gradient f (w k 1)‖ ^ 2 := by
    have hsum1 := Finset.sum_le_sum hnum_lb_k
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum1
    have hgrad_sum :
        ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n, ‖rrGrad f_comp η w₁₁ ν₁₀ τ k j‖ ^ 2 = V - V₀ := by
      simpa [V, V₀, ν] using (sum_rrCond_sub_init_eq hn f_comp η w₁₁ ν₁₀ τ hT).symm
    have hstep_sum :
        ∑ k ∈ Finset.Icc 1 T, ∑ j : Fin n, ‖w k (j.1 + 2) - w k (j.1 + 1)‖ ^ 2 ≤
          η ^ 2 * S_log :=
      rrIter_sum_step_norm_sq_le_log hn f_comp η w₁₁ ν₁₀ hν τ hT
    have hstep_scaled := mul_le_mul_of_nonneg_left hstep_sum
      (by positivity : 0 ≤ (n : ℝ) * L ^ 2 / D₁)
    rw [hgrad_sum] at hsum1
    linarith [hstep_scaled,
      show ((n : ℝ) * L ^ 2 / D₁) * (η ^ 2 * S_log) =
        ((n : ℝ) * L ^ 2 * η ^ 2 / D₁) * S_log by ring]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
  have hcomb1 :
      ((n : ℝ) * η / Real.sqrt V) *
          ((1 / (2 * (n : ℝ) * D₁)) * (V - V₀) - ((n : ℝ) * L ^ 2 * η ^ 2 / D₁) * S_log -
            (T : ℝ) * (D₀ / D₁)) ≤
        K₀ + 8 * C₁ * (d : ℝ) * Real.log (Real.sqrt V) := by
    have h1 := mul_le_mul_of_nonneg_left hnum_sum (by positivity : 0 ≤ (n : ℝ) * η / Real.sqrt V)
    exact h1.trans (hpull_den.trans hstage1)
  have hcomb2 := mul_le_mul_of_nonneg_left hcomb1
    (by positivity : 0 ≤ 2 * D₁ * Real.sqrt V / η)
  have hlhs_eq :
      (2 * D₁ * Real.sqrt V / η) * (((n : ℝ) * η / Real.sqrt V) *
          ((1 / (2 * (n : ℝ) * D₁)) * (V - V₀) - ((n : ℝ) * L ^ 2 * η ^ 2 / D₁) * S_log -
            (T : ℝ) * (D₀ / D₁))) =
        V - V₀ - 2 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * S_log - 2 * (n : ℝ) * D₀ * (T : ℝ) := by
    field_simp [hη.ne', hn_pos.ne', hD₁.ne', hsqrtV_pos.ne']
  have hrhs_eq :
      (2 * D₁ * Real.sqrt V / η) * (K₀ + 8 * C₁ * (d : ℝ) * Real.log (Real.sqrt V)) =
        ((2 * D₁ / η) * K₀) * Real.sqrt V +
          (16 * D₁ * C₁ * (d : ℝ) / η) * Real.sqrt V * Real.log (Real.sqrt V) := by
    field_simp [hη.ne']
    ring
  rw [hlhs_eq, hrhs_eq] at hcomb2
  have hyoung : ((2 * D₁ / η) * K₀) * Real.sqrt V ≤
      (1 / 2) * V + (1 / 2) * ((2 * D₁ / η) * K₀) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt V - (2 * D₁ / η) * K₀), Real.sq_sqrt hV_pos.le]
  have hSlog_scaled := mul_le_mul_of_nonneg_left hSlog_le
    (by positivity : 0 ≤ 2 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2)
  have hBV_eq : B_V * Real.sqrt V * Real.log (Real.sqrt V) =
      2 * ((16 * D₁ * C₁ * (d : ℝ) / η) * Real.sqrt V * Real.log (Real.sqrt V)) := by
    dsimp only [B_V, rrSumCondBV, C₁]; ring
  have hCV_eq : C_V * Real.log (Real.sqrt V) + 4 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * L_neg =
      2 * (2 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * (2 * (d : ℝ) * Real.log (Real.sqrt V) + L_neg)) := by
    dsimp only [C_V, rrSumCondCV]; ring
  have hA0_eq : A₀ =
      2 * V₀ + 4 * (n : ℝ) ^ 2 * L ^ 2 * η ^ 2 * L_neg + ((2 * D₁ / η) * K₀) ^ 2 := rfl
  have hsq_ineq :
      (Real.sqrt V) ^ 2 ≤
        (A₀ + 4 * (n : ℝ) * D₀ * (T : ℝ)) + (B_V * Real.sqrt V + C_V) * Real.log (Real.sqrt V) := by
    rw [Real.sq_sqrt hV_pos.le, add_mul, hA0_eq]
    linarith [hcomb2, hyoung, hSlog_scaled, hBV_eq, hCV_eq]
  have hsolve := sq_le_of_sq_le_add_mul_log (by positivity : 0 ≤ A₀ + 4 * (n : ℝ) * D₀ * (T : ℝ))
    hBV hCV hsqrtV_pos hsq_ineq
  have h4_eq : Real.sqrt (4 * ((n : ℝ) * D₀ * (T : ℝ))) =
      2 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_add :
      2 * Real.sqrt (A₀ + 4 * (n : ℝ) * D₀ * (T : ℝ)) ≤
        2 * Real.sqrt A₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) := by
    rw [show A₀ + 4 * (n : ℝ) * D₀ * (T : ℝ) = A₀ + 4 * ((n : ℝ) * D₀ * (T : ℝ)) by ring]
    linarith [sqrt_add_le_sqrt_add hA₀ (by positivity : 0 ≤ 4 * ((n : ℝ) * D₀ * (T : ℝ))), h4_eq]
  have hmax :
      max 1 (2 * Real.sqrt (A₀ + 4 * (n : ℝ) * D₀ * (T : ℝ)) +
          12 * (B_V + C_V) * Real.log (B_V + C_V + Real.exp 1)) ≤
        rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀ +
          4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) := by
    change _ ≤ max 1 (2 * Real.sqrt A₀ +
        12 * (B_V + C_V) * Real.log (B_V + C_V + Real.exp 1)) +
      4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))
    refine max_le ?_ ?_
    · linarith [le_max_left (1 : ℝ)
        (2 * Real.sqrt A₀ + 12 * (B_V + C_V) * Real.log (B_V + C_V + Real.exp 1)),
        Real.sqrt_nonneg ((n : ℝ) * D₀ * (T : ℝ))]
    · linarith [le_max_right (1 : ℝ)
        (2 * Real.sqrt A₀ + 12 * (B_V + C_V) * Real.log (B_V + C_V + Real.exp 1)),
        hsqrt_add]
  exact hsolve.trans hmax

/-- **Stage II Conditioner Sum Bound (`Appendix.tex:440–442`):** uniform-in-`τ` and uniform-in-`T`
growth bound `∑_{l=1}^d ν_{T,n,l} ≤ C₀ + C₁ * D₀ * T`. -/
theorem rrAdaGrad_sum_cond_le {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L D₀ D₁ η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (τ : ℕ → Equiv.Perm (Fin n)),
        IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ τ →
        ∀ {T : ℕ}, 1 ≤ T →
          ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l ≤ C₀ + C₁ * D₀ * (T : ℝ) := by
  let U₀ := rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀
  refine ⟨2 * U₀ ^ 2, 32 * (n : ℝ), by positivity, by positivity, fun τ hvar T hT ↦ ?_⟩
  have hsqrt := rrSqrtCond_le hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth τ hvar hT
  have hD₀ : 0 ≤ D₀ := (isRRAffineVariance_iff.mp hvar).1
  have hV_nn : 0 ≤ ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l :=
    Finset.sum_nonneg fun l _ ↦ (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l).le
  have hsq : ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l ≤
      (U₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))) ^ 2 := by
    calc ∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l
        = Real.sqrt (∑ l : Fin d, (rrCond f_comp η w₁₁ ν₁₀ τ T n).ofLp l) ^ 2 :=
          (Real.sq_sqrt hV_nn).symm
      _ ≤ (U₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hmul_sq : (U₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))) ^ 2 ≤
      2 * U₀ ^ 2 + 32 * (n : ℝ) * D₀ * (T : ℝ) := by
    have h4sq : (4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))) ^ 2 =
        16 * ((n : ℝ) * D₀ * (T : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    nlinarith [sq_nonneg (U₀ - 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ))), h4sq]
  exact hsq.trans hmul_sq

/-- **Pathwise Theorem 3 (`thm: rr_adagrad`, `Main_Results.tex:393–396`):** uniform-in-`τ` and
uniform-in-`T` convergence rate for Randomly-Reshuffled AdaGrad under `IsRRAffineVariance` and
`IsStochasticLSmooth`, valid for every `L ≥ 0` and `d : ℕ`. -/
theorem rrAdaGrad_convergence_pathwise {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L D₀ D₁ η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (τ : ℕ → Equiv.Perm (Fin n)),
        IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ τ →
        ∀ {T : ℕ}, 1 ≤ T →
          minGradNormSq (rrObjective f_comp) (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ τ t 1) T ≤
            A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (T : ℝ) +
              B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) /
                Real.sqrt (T : ℝ) := by
  let C₁ := rrStage1ConstC1 L η ν₁₀ n
  let L_neg := ∑ l : Fin d, max (-Real.log (ν₁₀.ofLp l)) 0
  let K₀ := 4 * (rrObjective f_comp w₁₁ - fStar +
      η * rrInitBoundaryBound f_comp L η w₁₁ ν₁₀) + 4 * C₁ * L_neg
  let U₀ := rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀
  let M_scale := U₀ + 4 * Real.sqrt (n : ℝ)
  let Q := K₀ + 4 * C₁ * (d : ℝ) * (2 * Real.log M_scale + 2)
  have hL : 0 ≤ L := (isStochasticLSmooth_iff.mp hsmooth).1
  have hC₁ : 0 ≤ C₁ := rrStage1ConstC1_nonneg hL hη.le ν₁₀ hν n
  have hLneg : 0 ≤ L_neg := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hK₀ : 0 ≤ K₀ := by
    have hlow : 0 ≤ rrObjective f_comp w₁₁ - fStar :=
      sub_nonneg.mpr (isLowerBoundedBy_iff.mp hfStar w₁₁)
    have hbd := rrInitBoundaryBound_nonneg f_comp hL hη.le w₁₁ ν₁₀ hν
    positivity
  have hU₀ : 1 ≤ U₀ := one_le_rrSumCondSqrtU0 f_comp fStar L D₁ η w₁₁ ν₁₀
  have hM_ge : 1 ≤ M_scale := by linarith [Real.sqrt_nonneg (n : ℝ)]
  have hlogM : 0 ≤ Real.log M_scale := Real.log_nonneg hM_ge
  have hQ : 0 ≤ Q := by positivity
  refine ⟨U₀ * Q / ((n : ℝ) * η), 4 * Real.sqrt (n : ℝ) * Q / ((n : ℝ) * η),
    by positivity, by positivity, fun τ hvar T hT ↦ ?_⟩
  have hD₀ : 0 ≤ D₀ := (isRRAffineVariance_iff.mp hvar).1
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hlog_ge : 1 ≤ 1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) := by
    linarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg (D₀ * (T : ℝ))] :
      1 ≤ 1 + Real.sqrt (D₀ * (T : ℝ)))]
  by_cases hd : d = 0
  · subst hd
    have hmin0 : minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ τ t 1) T = 0 := by
      refine le_antisymm ?_ (minGradNormSq_nonneg _ _ _)
      have h1 := minGradNormSq_le (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ τ t 1) le_rfl hT
      have hgrad0 : ‖gradient (rrObjective f_comp) (rrIter f_comp η w₁₁ ν₁₀ τ 1 1)‖ ^ 2 = 0 := by
        simpa using (sum_partialDeriv_sq (rrObjective f_comp)
          (rrIter f_comp η w₁₁ ν₁₀ τ 1 1)).symm
      linarith
    rw [hmin0]
    positivity
  let f := rrObjective f_comp
  let w := rrIter f_comp η w₁₁ ν₁₀ τ
  let ν := rrCond f_comp η w₁₁ ν₁₀ τ
  let V := ∑ l : Fin d, (ν T n).ofLp l
  have hV_pos : 0 < V := Finset.sum_pos
    (fun l _ ↦ rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l)
    ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
  have hmaxV_pos : 0 < max 1 V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSlog_le :
      ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l)) ≤
        (d : ℝ) * Real.log (max 1 V) + L_neg := by
    have hterm : ∀ l : Fin d,
        Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l) ≤
          Real.log (max 1 V) + max (-Real.log (ν₁₀.ofLp l)) 0 := fun l ↦ by
      have hpos_l := rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l
      have hle_V : (ν T n).ofLp l ≤ max 1 V :=
        (Finset.single_le_sum
          (fun l' _ ↦ (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l').le)
          (Finset.mem_univ l)).trans (le_max_right _ _)
      linarith [Real.log_le_log hpos_l hle_V,
        le_max_left (-Real.log (ν₁₀.ofLp l)) (0 : ℝ)]
    calc ∑ l : Fin d, (Real.log ((ν T n).ofLp l) - Real.log (ν₁₀.ofLp l))
        ≤ ∑ l : Fin d, (Real.log (max 1 V) + max (-Real.log (ν₁₀.ofLp l)) 0) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = (d : ℝ) * Real.log (max 1 V) + L_neg := by
          simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, L_neg]
  have hstage1 :
      ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) ≤
        K₀ + 4 * C₁ * (d : ℝ) * Real.log (max 1 V) := by
    have h1 := rrAdaGrad_stage1_sum_diff_le hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth τ hT
    have h2 := mul_le_mul_of_nonneg_left hSlog_le (by positivity : 0 ≤ 4 * C₁)
    dsimp only [f, w, ν, C₁, K₀] at h1 h2 ⊢
    linarith
  have hpull_den :
      ((n : ℝ) * η / Real.sqrt V) * ∑ k ∈ Finset.Icc 1 T, ‖gradient f (w k 1)‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 T, (n : ℝ) * η * ∑ l : Fin d,
          (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
    have hstep : ∀ k ∈ Finset.Icc 1 T,
        ((n : ℝ) * η / Real.sqrt V) * ‖gradient f (w k 1)‖ ^ 2 ≤
          (n : ℝ) * η * ∑ l : Fin d,
            (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
      have hsum_l : ‖gradient f (w k 1)‖ ^ 2 / Real.sqrt V ≤
          ∑ l : Fin d, (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) := by
        rw [← sum_partialDeriv_sq f (w k 1), Finset.sum_div]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hpos_k := Real.sqrt_pos.mpr (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ k 1 l)
        have hle_V : (ν k 1).ofLp l ≤ V :=
          (rrCond_ofLp_mono hn f_comp η w₁₁ ν₁₀ τ hk1 hkT hn (fun _ ↦ hn) l).trans
            (Finset.single_le_sum
              (fun l' _ ↦ (rrCond_ofLp_pos hn f_comp η w₁₁ ν₁₀ hν τ T n l').le)
              (Finset.mem_univ l))
        exact div_le_div_of_nonneg_left (sq_nonneg _) hpos_k (Real.sqrt_le_sqrt hle_V)
      calc ((n : ℝ) * η / Real.sqrt V) * ‖gradient f (w k 1)‖ ^ 2
          = (n : ℝ) * η * (‖gradient f (w k 1)‖ ^ 2 / Real.sqrt V) := by ring
        _ ≤ (n : ℝ) * η * ∑ l : Fin d,
              (partialDeriv f l (w k 1)) ^ 2 / Real.sqrt ((ν k 1).ofLp l) :=
            mul_le_mul_of_nonneg_left hsum_l (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have hsqrtV_le := rrSqrtCond_le hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth τ hvar hT
  change Real.sqrt V ≤ U₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) at hsqrtV_le
  have hmaxV_le : max 1 V ≤ (M_scale * (1 + Real.sqrt (D₀ * (T : ℝ)))) ^ 2 := by
    have h1 : max 1 (Real.sqrt V) ≤ M_scale * (1 + Real.sqrt (D₀ * (T : ℝ))) := by
      have hrt : Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) =
          Real.sqrt (n : ℝ) * Real.sqrt (D₀ * (T : ℝ)) := by
        rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
      have hsub : U₀ + 4 * Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) ≤
          M_scale * (1 + Real.sqrt (D₀ * (T : ℝ))) := by
        rw [hrt]
        dsimp only [M_scale]
        nlinarith [Real.sqrt_nonneg (D₀ * (T : ℝ)), Real.sqrt_nonneg (n : ℝ)]
      exact max_le (by nlinarith [Real.sqrt_nonneg (D₀ * (T : ℝ))]) (hsqrtV_le.trans hsub)
    have hsq := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) h1 2
    have hmax_sq : max 1 V = (max 1 (Real.sqrt V)) ^ 2 := by
      rcases le_or_gt V 1 with hle | hgt
      · rw [max_eq_left hle, max_eq_left (by simpa using Real.sqrt_le_sqrt hle), one_pow]
      · have hsq_le : 1 ≤ Real.sqrt V := by simpa using Real.sqrt_le_sqrt hgt.le
        rw [max_eq_right hgt.le, max_eq_right hsq_le, Real.sq_sqrt hV_pos.le]
    rwa [hmax_sq]
  have hlogV_le :
      Real.log (max 1 V) ≤
        (2 * Real.log M_scale + 2) * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := by
    have h1 := Real.log_le_log hmaxV_pos hmaxV_le
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at h1
    push_cast at h1
    have hlog_rt : 0 ≤ Real.log (1 + Real.sqrt (D₀ * (T : ℝ))) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg (D₀ * (T : ℝ))])
    nlinarith
  have hrhs_Q : K₀ + 4 * C₁ * (d : ℝ) * Real.log (max 1 V) ≤
      Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_left hlogV_le (by positivity : 0 ≤ 4 * C₁ * (d : ℝ))
    dsimp only [Q]
    nlinarith
  have hsum_grad_le :
      ∑ k ∈ Finset.Icc 1 T, ‖gradient f (w k 1)‖ ^ 2 ≤
        (Real.sqrt V / ((n : ℝ) * η)) * (Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))) := by
    have hnη : 0 < (n : ℝ) * η := by positivity
    have hsqrtV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
    have hle := (hpull_den.trans hstage1).trans hrhs_Q
    have hscaled := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.sqrt V / ((n : ℝ) * η))
    rwa [← mul_assoc, show (Real.sqrt V / ((n : ℝ) * η)) * ((n : ℝ) * η / Real.sqrt V) = 1 by
      field_simp [hnη.ne', hsqrtV_pos.ne'], one_mul] at hscaled
  have hsqrtV_split :
      Real.sqrt V / ((n : ℝ) * η) ≤
        U₀ / ((n : ℝ) * η) +
          (4 * Real.sqrt (n : ℝ) / ((n : ℝ) * η)) * Real.sqrt D₀ * Real.sqrt (T : ℝ) := by
    have hrt : Real.sqrt ((n : ℝ) * D₀ * (T : ℝ)) =
        Real.sqrt (n : ℝ) * Real.sqrt D₀ * Real.sqrt (T : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [hrt] at hsqrtV_le
    calc Real.sqrt V / ((n : ℝ) * η)
        ≤ (U₀ + 4 * (Real.sqrt (n : ℝ) * Real.sqrt D₀ * Real.sqrt (T : ℝ))) / ((n : ℝ) * η) :=
          div_le_div_of_nonneg_right hsqrtV_le (by positivity)
      _ = U₀ / ((n : ℝ) * η) +
            (4 * Real.sqrt (n : ℝ) / ((n : ℝ) * η)) * Real.sqrt D₀ * Real.sqrt (T : ℝ) := by
          ring
  have hmin_mul := (minGradNormSq_mul_le_sum f (fun t ↦ w t 1) hT).trans hsum_grad_le
  have hmin_div :
      minGradNormSq f (fun t ↦ w t 1) T ≤
        (Real.sqrt V / ((n : ℝ) * η)) *
          (Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))) / (T : ℝ) := by
    exact (le_div_iff₀' hTpos).mpr hmin_mul
  have hprod :
      (Real.sqrt V / ((n : ℝ) * η)) *
          (Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))) / (T : ℝ) ≤
        (U₀ * Q / ((n : ℝ) * η)) * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (T : ℝ) +
          (4 * Real.sqrt (n : ℝ) * Q / ((n : ℝ) * η)) * Real.sqrt D₀ *
            (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / Real.sqrt (T : ℝ) := by
    have hQlog : 0 ≤ Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) := by positivity
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrtV_split hQlog) hTpos.le
    have hTs_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
    have hrt_div : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
      rw [div_eq_div_iff hTpos.ne' hTs_ne, one_mul, Real.mul_self_sqrt hTpos.le]
    refine h1.trans_eq ?_
    calc (U₀ / ((n : ℝ) * η) +
            4 * Real.sqrt (n : ℝ) / ((n : ℝ) * η) * Real.sqrt D₀ * Real.sqrt (T : ℝ)) *
          (Q * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ))))) / (T : ℝ)
        = (U₀ * Q / ((n : ℝ) * η)) * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (T : ℝ) +
          (4 * Real.sqrt (n : ℝ) * Q / ((n : ℝ) * η)) * Real.sqrt D₀ *
            (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) * (Real.sqrt (T : ℝ) / (T : ℝ)) := by
          ring
      _ = _ := by rw [hrt_div]; ring
  exact hmin_div.trans hprod

/-! ## Section 2: Measurability and Probabilistic Theorem 3 (`Main_Results.tex:393–396`) -/

private theorem measurable_ofLp_coord {d : ℕ} (l : Fin d) :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp l) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l).measurable

private theorem measurable_rrGlobalState {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (hn : 1 ≤ n) (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hgrad_cont : ∀ i : Fin n, Continuous (gradient (f_comp i)))
    (η : ℝ) (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {τ : ℕ → Ω → Equiv.Perm (Fin n)} (hτ : ∀ k, Measurable (τ k)) (s : ℕ) :
    Measurable (fun ω ↦ rrGlobalState f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) s) := by
  induction s with
  | zero =>
    simp only [rrGlobalState_zero]
    exact measurable_const
  | succ s ih =>
    have hn0 : 0 < n := hn
    simp only [rrGlobalState_succ_of_pos _ _ _ _ _ hn0]
    let k := s / n + 1
    let j : Fin n := ⟨s % n, Nat.mod_lt s hn0⟩
    have hprev1 : Measurable (fun ω ↦ (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1) :=
      measurable_fst.comp ih
    have hprev2 : Measurable (fun ω ↦ (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).2) :=
      measurable_snd.comp ih
    have hg_eq : (fun ω ↦ gradient (f_comp (τ k ω j))
        (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1) =
        fun ω ↦ ∑ i : Fin n, if τ k ω j = i then
          gradient (f_comp i) (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1
        else 0 := funext fun ω ↦ by
      rw [Finset.sum_eq_single (τ k ω j)]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hg_meas : Measurable (fun ω ↦ gradient (f_comp (τ k ω j))
        (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1) := by
      rw [hg_eq]
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hset : MeasurableSet {ω | τ k ω j = i} :=
        (hτ k) (MeasurableSet.of_discrete (s := {σ : Equiv.Perm (Fin n) | σ j = i}))
      exact Measurable.ite hset ((hgrad_cont i).measurable.comp hprev1) measurable_const
    have hsq_meas : Measurable (fun ω ↦ hadamardSq (gradient (f_comp (τ k ω j))
        (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)) := by
      rw [show (fun ω ↦ hadamardSq (gradient (f_comp (τ k ω j))
          (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)) =
          fun ω ↦ WithLp.toLp 2 fun l ↦ ((gradient (f_comp (τ k ω j))
            (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1).ofLp l) ^ 2 from
        funext fun _ ↦ hadamardSq_def _]
      exact (WithLp.measurable_toLp 2 _).comp
        (measurable_pi_iff.mpr fun l ↦ ((measurable_ofLp_coord l).comp hg_meas).pow_const 2)
    have hνNext : Measurable (fun ω ↦
        (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).2 +
          hadamardSq (gradient (f_comp (τ k ω j))
            (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)) :=
      hprev2.add hsq_meas
    have hmul_eq : (fun ω ↦
        hadamardMul (hadamardInvSqrt
          ((rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).2 +
            hadamardSq (gradient (f_comp (τ k ω j))
              (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)))
          (gradient (f_comp (τ k ω j))
            (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)) =
        fun ω ↦ WithLp.toLp 2 fun l ↦
          (1 / Real.sqrt (((rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).2 +
            hadamardSq (gradient (f_comp (τ k ω j))
              (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)).ofLp l)) *
            (gradient (f_comp (τ k ω j))
              (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1).ofLp l :=
      funext fun ω ↦ by
        rw [hadamardMul_def]
        congr 1
        ext l
        rw [hadamardInvSqrt_ofLp]
    have hmul_meas : Measurable (fun ω ↦
        hadamardMul (hadamardInvSqrt
          ((rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).2 +
            hadamardSq (gradient (f_comp (τ k ω j))
              (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)))
          (gradient (f_comp (τ k ω j))
            (rrGlobalState f_comp η w₁₁ ν₁₀ (fun m ↦ τ m ω) s).1)) := by
      rw [hmul_eq]
      exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun l ↦
        (measurable_const.div (Real.continuous_sqrt.measurable.comp
          ((measurable_ofLp_coord l).comp hνNext))).mul
          ((measurable_ofLp_coord l).comp hg_meas))
    exact (hprev1.sub (hmul_meas.const_smul η)).prodMk hνNext

/-- **Theorem 3 (`thm: rr_adagrad`, `Main_Results.tex:393–396`):** almost-sure, probability-1,
high-probability, and expectation convergence rates for Randomly-Reshuffled AdaGrad under
`IsRRAffineVariance` (holding a.s.) and `IsStochasticLSmooth`. -/
theorem rrAdaGrad_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d : ℕ} (hn : 1 ≤ n)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {fStar L D₀ D₁ η : ℝ} (hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (hν : ∀ l, 0 < ν₁₀.ofLp l)
    (hfStar : IsLowerBoundedBy fStar (rrObjective f_comp))
    (hsmooth : IsStochasticLSmooth L f_comp)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {τ : ℕ → Ω → Equiv.Perm (Fin n)} (hτ_meas : ∀ k, Measurable (τ k))
    (hvar : ∀ᵐ ω ∂μ, IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ {T : ℕ}, 1 ≤ T →
      let rate := A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (T : ℝ) +
        B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / Real.sqrt (T : ℝ)
      (∀ᵐ ω ∂μ,
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate) ∧
      μ.real {ω |
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate} = 1 ∧
      (∀ δ : ℝ, 0 < δ → 1 - δ ≤ μ.real {ω |
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate}) ∧
      Integrable (fun ω ↦
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T) μ ∧
      ∫ ω, minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ∂μ ≤ rate := by
  obtain ⟨A, B, hA, hB, hpath⟩ :=
    rrAdaGrad_convergence_pathwise hn f_comp hη w₁₁ ν₁₀ hν hfStar hsmooth
  have hcomp := (isStochasticLSmooth_iff.mp hsmooth).2
  have hcomp_cont : ∀ i : Fin n, Continuous (gradient (f_comp i)) :=
    fun i ↦ (hcomp i).continuous_gradient
  have hf_cont : Continuous (gradient (rrObjective f_comp)) :=
    (rrObjective_isLSmooth hn hsmooth).continuous_gradient
  have hw_meas : ∀ t : ℕ,
      Measurable (fun ω ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) := fun t ↦ by
    simp_rw [rrIter_def]
    exact measurable_fst.comp (measurable_rrGlobalState hn f_comp hcomp_cont η w₁₁ ν₁₀ hτ_meas _)
  refine ⟨A, B, hA, hB, fun {T} hT ↦ ?_⟩
  let rate := A * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / (T : ℝ) +
    B * Real.sqrt D₀ * (1 + Real.log (1 + Real.sqrt (D₀ * (T : ℝ)))) / Real.sqrt (T : ℝ)
  have hae : ∀ᵐ ω ∂μ,
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate :=
    hvar.mono fun ω hω ↦ hpath (fun k ↦ τ k ω) hω hT
  have hmin_meas : Measurable (fun ω ↦
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T) :=
    measurable_of_Ici fun c ↦ by
      have hpre : (fun ω ↦ minGradNormSq (rrObjective f_comp)
            (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T) ⁻¹' Set.Ici c =
          ⋂ t ∈ Finset.Icc 1 T,
            {ω | c ≤ ‖gradient (rrObjective f_comp)
              (rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1)‖ ^ 2} := by
        ext ω
        simp [le_minGradNormSq_iff hT]
      rw [hpre]
      exact Finset.measurableSet_biInter _ fun t _ ↦ measurableSet_le measurable_const
        (((continuous_norm.comp hf_cont).pow 2).measurable.comp (hw_meas t))
  have hset_meas : MeasurableSet {ω |
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate} :=
    measurableSet_le hmin_meas measurable_const
  have hcompl_zero :
      μ.real {ω |
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate}ᶜ = 0 := by
    have hnull : μ {ω |
        minGradNormSq (rrObjective f_comp)
          (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate}ᶜ = 0 :=
      ae_iff.mp hae
    simp [measureReal_def, hnull]
  have hprob1 : μ.real {ω |
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate} = 1 := by
    linarith [probReal_add_probReal_compl (μ := μ) hset_meas]
  have hprob_δ : ∀ δ : ℝ, 0 < δ → 1 - δ ≤ μ.real {ω |
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ≤ rate} := fun δ hδ ↦ by
    linarith
  have hmin_int : Integrable (fun ω ↦
      minGradNormSq (rrObjective f_comp)
        (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T) μ :=
    (integrable_const (‖gradient (rrObjective f_comp) w₁₁‖ ^ 2)).mono'
      hmin_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (minGradNormSq_nonneg _ _ _)]
        simpa [rrIter_one_one] using
          minGradNormSq_le (rrObjective f_comp)
            (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) le_rfl hT)
  have hint_le : ∫ ω, minGradNormSq (rrObjective f_comp)
      (fun t ↦ rrIter f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω) t 1) T ∂μ ≤ rate :=
    (integral_mono_ae hmin_int (integrable_const rate) hae).trans_eq
      (by simp [integral_const, probReal_univ])
  exact ⟨hae, hprob1, hprob_δ, hmin_int, hint_le⟩

/-! ## Section 3: Joint Intended-Domain Non-Vacuity Witness (`d = 2, n = 2`) -/

section NonVacuity

private noncomputable def rrNonvacComp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0, w => (1 - Real.cos (w.ofLp 0)) + (w.ofLp 1 - 1) ^ 2 / 2
  | 1, w => (1 - Real.cos (w.ofLp 0)) + (w.ofLp 1 + 1) ^ 2 / 2

private theorem rrNonvacComp_hasGradientAt_shift (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (x.ofLp 0)) + (x.ofLp 1 + c) ^ 2 / 2)
      (WithLp.toLp 2 ![Real.sin (w.ofLp 0), w.ofLp 1 + c]) w := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcos := ((Real.hasDerivAt_cos (w.ofLp 0)).const_sub (1 : ℝ)).comp_hasFDerivAt w
    (p0.hasFDerivAt (x := w))
  rw [neg_neg] at hcos
  have hadd : HasDerivAt (fun t : ℝ ↦ t + c) 1 (w.ofLp 1) := by
    simpa using (hasDerivAt_id (w.ofLp 1)).add_const c
  have hsq : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2) (1 * (w.ofLp 1 + c) + (w.ofLp 1 + c) * 1)
      (w.ofLp 1) := by
    simpa only [sq] using hadd.fun_mul hadd
  have hpow := (hsq.div_const (2 : ℝ)).comp_hasFDerivAt w (p1.hasFDerivAt (x := w))
  rw [show (1 * (w.ofLp 1 + c) + (w.ofLp 1 + c) * 1) / 2 = w.ofLp 1 + c by ring] at hpow
  have hsum := hcos.add hpow
  change HasFDerivAt
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - Real.cos (x.ofLp 0)) + (x.ofLp 1 + c) ^ 2 / 2)
    (Real.sin (w.ofLp 0) • p0 + (w.ofLp 1 + c) • p1) w at hsum
  rw [hasFDerivAt_iff_hasGradientAt] at hsum
  convert hsum using 1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext h
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, p0, p1, Fin.sum_univ_two]
  ring

private theorem rrNonvacComp_zero_eq :
    rrNonvacComp 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 - Real.cos (x.ofLp 0)) + (x.ofLp 1 + (-1)) ^ 2 / 2 := funext fun x ↦ by
  simp [rrNonvacComp, sub_eq_add_neg]

private theorem rrNonvacComp_one_eq :
    rrNonvacComp 1 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 - Real.cos (x.ofLp 0)) + (x.ofLp 1 + 1) ^ 2 / 2 := funext fun x ↦ by
  simp [rrNonvacComp]

private theorem rrNonvacComp_gradient (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2)) :
    gradient (rrNonvacComp i) w =
      WithLp.toLp 2 ![Real.sin (w.ofLp 0), if i = 0 then w.ofLp 1 - 1 else w.ofLp 1 + 1] := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [rrNonvacComp_zero_eq]
    simpa [sub_eq_add_neg] using (rrNonvacComp_hasGradientAt_shift (-1) w).gradient
  · rw [rrNonvacComp_one_eq]
    simpa using (rrNonvacComp_hasGradientAt_shift 1 w).gradient

private theorem rrNonvacComp_isStochasticLSmooth : IsStochasticLSmooth 1 rrNonvacComp := by
  rw [isStochasticLSmooth_iff]
  refine ⟨zero_le_one, fun i ↦ ?_⟩
  rw [isLSmooth_iff]
  have hdiff : Differentiable ℝ (rrNonvacComp i) := fun w ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [rrNonvacComp_zero_eq]
      exact (rrNonvacComp_hasGradientAt_shift (-1) w).differentiableAt
    · rw [rrNonvacComp_one_eq]
      exact (rrNonvacComp_hasGradientAt_shift 1 w).differentiableAt
  refine ⟨zero_le_one, hdiff, fun u v ↦ ?_⟩
  rw [rrNonvacComp_gradient i u, rrNonvacComp_gradient i v, one_mul]
  have hsin : |Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)| ≤ |u.ofLp 0 - v.ofLp 0| := by
    rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |Real.sin ((u.ofLp 0 - v.ofLp 0) / 2)| * |Real.cos ((u.ofLp 0 + v.ofLp 0) / 2)|
        ≤ 2 * |(u.ofLp 0 - v.ofLp 0) / 2| * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          Real.abs_sin_le_abs (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = |u.ofLp 0 - v.ofLp 0| := by
          rw [mul_one, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hsin_sq : (Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)) ^ 2 ≤ (u.ofLp 0 - v.ofLp 0) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hsin
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith

/-- Discrete measurable space on `Equiv.Perm (Fin 2)` scoped to the non-vacuity section. -/
local instance instRRPermMeasurableSpace : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤

/-- **Joint Intended-Domain Non-Vacuity Witness:** for every valid hyperparameter choice
`(η, w₁₁, ν₁₀)` on `ℝ²`, the non-convex finite-sum objective
`f(w) = (1 - cos w₀) + (w₁² + 1) / 2 = (1/2)(f₀(w) + f₁(w))` with
`f₀(w) = (1 - cos w₀) + (w₁ - 1)² / 2` and `f₁(w) = (1 - cos w₀) + (w₁ + 1)² / 2` over the
infinite product of uniform permutations on `Equiv.Perm (Fin 2)` jointly satisfies
non-convexity, lower-boundedness (`f^* = 1/2`), `IsStochasticLSmooth 1`, `IsRRAffineVariance 1 1`
everywhere, and non-trivial component variance `‖∇f₀(w) - ∇f(w)‖ = 1`. -/
theorem rrAdaGrad_intended_domain_nonvacuity (η : ℝ) (_hη : 0 < η)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin 2)) (_hν : ∀ l, 0 < ν₁₀.ofLp l) :
    ∃ (f_comp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Type)
      (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (mPerm : MeasurableSpace (Equiv.Perm (Fin 2))) (_ : @DiscreteMeasurableSpace _ mPerm)
      (τ : ℕ → Ω → Equiv.Perm (Fin 2)) (D₀ D₁ : ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ k, @Measurable Ω (Equiv.Perm (Fin 2)) mΩ mPerm (τ k)) ∧
      ¬ ConvexOn ℝ Set.univ (rrObjective f_comp) ∧
      IsLowerBoundedBy (1 / 2) (rrObjective f_comp) ∧
      IsStochasticLSmooth 1 f_comp ∧
      0 < D₀ ∧ 0 < D₁ ∧
      (∀ ω : Ω, IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ (fun k ↦ τ k ω)) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ‖gradient (f_comp 0) w - gradient (rrObjective f_comp) w‖ =
        1 := by
  have hobj_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      rrObjective rrNonvacComp w = (1 - Real.cos (w.ofLp 0)) + ((w.ofLp 1) ^ 2 + 1) / 2 :=
    fun w ↦ by
      simp only [rrObjective_apply, Fin.sum_univ_two, rrNonvacComp]
      ring
  have hnonconv : ¬ ConvexOn ℝ Set.univ (rrObjective rrNonvacComp) := by
    intro hconv
    have hmid := hconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
      (Set.mem_univ (WithLp.toLp 2 ![2 * Real.pi, 0]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [hobj_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_zero,
      zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hmid
    rw [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring, Real.cos_pi,
      show Real.cos (2 * Real.pi) = 1 by simp] at hmid
    linarith
  have hlow : IsLowerBoundedBy (1 / 2) (rrObjective rrNonvacComp) :=
    isLowerBoundedBy_iff.mpr fun w ↦ by
      rw [hobj_eq w]
      linarith [Real.cos_le_one (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  have hgrad_obj : ∀ w : EuclideanSpace ℝ (Fin 2),
      gradient (rrObjective rrNonvacComp) w =
        WithLp.toLp 2 ![Real.sin (w.ofLp 0), w.ofLp 1] := fun w ↦ by
    have hdiff : ∀ i : Fin 2, Differentiable ℝ (rrNonvacComp i) :=
      fun i ↦ (isLSmooth_iff.mp ((isStochasticLSmooth_iff.mp
        rrNonvacComp_isStochasticLSmooth).2 i)).2.1
    rw [rrObjective_gradient hdiff w, Fin.sum_univ_two,
      rrNonvacComp_gradient 0 w, rrNonvacComp_gradient 1 w]
    ext l
    fin_cases l <;> simp <;> ring
  have hvar_all : ∀ τ : ℕ → Equiv.Perm (Fin 2),
      IsRRAffineVariance 1 1 rrNonvacComp η w₁₁ ν₁₀ τ := fun τ ↦ by
    rw [isRRAffineVariance_iff]
    refine ⟨zero_le_one, zero_lt_one, fun k _ i _ ↦ ?_⟩
    set u := rrIter rrNonvacComp η w₁₁ ν₁₀ τ k i
    rw [Fin.sum_univ_two, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      rrNonvacComp_gradient 0 u, rrNonvacComp_gradient 1 u, hgrad_obj u]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    linarith
  have hdiff_grad : ∀ w : EuclideanSpace ℝ (Fin 2),
      ‖gradient (rrNonvacComp 0) w - gradient (rrObjective rrNonvacComp) w‖ = 1 := fun w ↦ by
    rw [rrNonvacComp_gradient 0 w, hgrad_obj w, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, ↓reduceIte]
    norm_num
  let μPerm : Measure (Equiv.Perm (Fin 2)) := Measure.uniformOfFinset Finset.univ
  have hμPerm : IsProbabilityMeasure μPerm := ⟨by
    rw [show μPerm = Measure.uniformOfFinset Finset.univ from rfl, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by positivity) (by simp)⟩
  let P : Measure (ℕ → Equiv.Perm (Fin 2)) := Measure.infinitePi fun _ ↦ μPerm
  exact ⟨rrNonvacComp, ℕ → Equiv.Perm (Fin 2), inferInstance, P, instRRPermMeasurableSpace,
    inferInstance, fun k ω ↦ ω k, 1, 1, inferInstance, fun k ↦ measurable_pi_apply k, hnonconv,
    hlow, rrNonvacComp_isStochasticLSmooth, zero_lt_one, zero_lt_one,
    fun ω ↦ hvar_all (fun k ↦ ω k), hdiff_grad⟩

end NonVacuity

end Papers.arxiv_2305_18471
