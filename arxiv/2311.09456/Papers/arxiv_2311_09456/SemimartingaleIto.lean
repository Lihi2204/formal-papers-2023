module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TaylorIntegral
import Papers.arxiv_2311_09456.StieltjesLocalTime

/-!
# $d$-Dimensional Continuous Semimartingale Itô Formula

This module formalizes the general $d$-dimensional $C^2$ Itô formula for continuous Brownian
semimartingales driven by a `Fin d`-indexed independent pre-Brownian family `B` with continuous
bounded-variation finite-variation components `A i` and locally Brownian-integrable diffusion
coefficients `σ i k`:

1. **Multilinear basis expansion and second-order Taylor remainder**:
   pathwise Föllmer quadratic/cross-variation via polarization (`σ_i ± σ_j`) and second-order
   integral-remainder Taylor expansion (`pathwise_multidim_ito_identity`).
2. **Simultaneous $d$-dimensional semimartingale Itô formulas**:
   fixed-horizon (`ito_formula_semimartingale`), strongly predictable specialization
   (`ito_formula_semimartingale_predictable`), and global all-time version
   (`ito_formula_semimartingale_all_time`).

## Main declarations

* `Papers.arxiv_2311_09456.ito_formula_semimartingale`,
  `Papers.arxiv_2311_09456.ito_formula_semimartingale_predictable`,
  `Papers.arxiv_2311_09456.ito_formula_semimartingale_all_time`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Section 3, eqs. (3.10)--(3.12): multidimensional semimartingale Itô expansion for
  $du(\mathbf{X}_t)$ with corrected column index summation over $dB_j(t)$.

## Formalization Notes

None (index structure on $dB_j(t)$ matches standard multidimensional Itô calculus; the eq. (3.10)
index counterexample is formalized in `Papers.arxiv_2311_09456.RobinMartingale`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_09456

open Filter _root_.MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology
open TauCeti TauCeti.Probability

/-! ### Section 1: Multilinear Basis Expansions and Pathwise Multidimensional Itô Identity -/

section MultilinearAndTaylor

private lemma cmlm_apply_one_sum {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ v) = ∑ i : Fin d, v i * L (fun _ ↦ EuclideanSpace.single i 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv_sum : v = ∑ i : Fin d, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv : (fun _ : Fin 1 ↦ v) =
      Function.update (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin d))) 0
        (∑ i : Fin d, v i • b i) := by
    funext k; rw [Subsingleton.elim k 0, Function.update_self]; exact hv_sum
  rw [hv, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul]
  congr 2; funext k; rw [Subsingleton.elim k 0, Function.update_self]
  simp [b]

private lemma cmlm_apply_two_sum {d : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    L (fun _ ↦ v) = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) *
        L ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hv_sum : v = ∑ i : Fin d, v i • b i := by
    simpa only [b, EuclideanSpace.basisFun_repr] using (b.sum_repr v).symm
  have hv0 : (fun _ : Fin 2 ↦ v) = Function.update (fun _ : Fin 2 ↦ v) 0
      (∑ i : Fin d, v i • b i) := by
    funext k; fin_cases k
    · simp only [Fin.zero_eta, Function.update_self]; exact hv_sum
    · rfl
  rw [hv0, ← ContinuousMultilinearMap.coe_coe, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MultilinearMap.map_update_smul, smul_eq_mul]
  have hv1 : Function.update (fun _ : Fin 2 ↦ v) 0 (b i) =
      Function.update (Function.update (fun _ : Fin 2 ↦ v) 0 (b i)) 1
        (∑ j : Fin d, v j • b j) := by
    funext k; fin_cases k
    · simp
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne one_ne_zero]; exact hv_sum
  rw [hv1, MultilinearMap.map_update_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.map_update_smul, ContinuousMultilinearMap.coe_coe, smul_eq_mul, ← mul_assoc]
  congr 2; funext k; fin_cases k <;> simp [b]

private lemma taylor_second_remainder_ball {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ < δ →
        |u (x + y) - u x - iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
            (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)| ≤
          (1 / 2 : ℝ) * ε * ‖y‖ ^ 2 := by
  obtain ⟨δ₀, hδ₀_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).uniformContinuousOn_of_continuous
      (hu.continuous_iteratedFDeriv le_rfl).continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun x hx y hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := hy.trans_le (min_le_right _ _)
  have hyδ : ‖y‖ < δ₀ := hy.trans_le (min_le_left _ _)
  have hxK : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
    rw [mem_closedBall_zero_iff] at hx ⊢; linarith
  have hformula := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) (f := u) (x := x) (y := y)
    (fun _ _ ↦ hu.contDiffAt)
  have hsum :
      (∑ k ∈ Finset.range 2, ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k u x (fun _ ↦ y))) =
        u x + iteratedFDeriv ℝ 1 u x (fun _ ↦ y) := by
    simp [Finset.sum_range_succ, Nat.factorial, smul_eq_mul]
  have hint_half : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
      fun t _ ↦ ((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) _ _)]; norm_num
  have hcont_t : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) :=
    ((hu.continuous_iteratedFDeriv le_rfl).comp (continuous_const.add
      (continuous_id.smul continuous_const))).eval_const _
  have hdiff : u (x + y) - u x - iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
          iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) := by
    have hhalf_eq : (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) =
        ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y) := by
      rw [intervalIntegral.integral_mul_const, hint_half]; ring
    have hi_t : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul hcont_t).intervalIntegrable (μ := volume) _ _
    have hi_c : IntervalIntegrable (fun t : ℝ ↦
        (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (μ := volume) _ _
    rw [hformula, hsum, hhalf_eq]
    simp only [Nat.factorial, pow_one, smul_eq_mul, mul_one, Nat.cast_one, inv_one, one_mul]
    rw [show u x + iteratedFDeriv ℝ 1 u x (fun _ ↦ y) +
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) - u x -
        iteratedFDeriv ℝ 1 u x (fun _ ↦ y) -
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) =
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y)) -
        (∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 u x (fun _ ↦ y)) by ring,
      ← intervalIntegral.integral_sub hi_t hi_c]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff]
  have hi_diff : IntervalIntegrable (fun t : ℝ ↦ (1 - t) *
      (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul (hcont_t.sub continuous_const)).intervalIntegrable
      (μ := volume) _ _
  have hnorm_le : |∫ t in (0 : ℝ)..1, (1 - t) *
      (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) - iteratedFDeriv ℝ 2 u x (fun _ ↦ y))| ≤
      ∫ t in (0 : ℝ)..1, ‖(1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))‖ := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ (1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))) zero_le_one
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(1 - t) * (iteratedFDeriv ℝ 2 u (x + t • y) (fun _ ↦ y) -
        iteratedFDeriv ℝ 2 u x (fun _ ↦ y))‖ ≤ (1 - t) * (ε * ‖y‖ ^ 2) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hxyK : x + t • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      have ht_le : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      calc ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le _ _
        _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ R + 1 * 1 := add_le_add hx (mul_le_mul ht_le hy1.le (norm_nonneg y) zero_le_one)
        _ = R + 1 := by ring
    have hdist : dist (x + t • y) x < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hyδ
    have hosc := (huc _ hxyK _ hxK hdist).le
    rw [dist_eq_norm] at hosc
    have hop := (iteratedFDeriv ℝ 2 u (x + t • y) - iteratedFDeriv ℝ 2 u x).le_opNorm
      (fun _ : Fin 2 ↦ y)
    simp only [sub_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    rw [norm_mul, Real.norm_eq_abs (1 - t), abs_of_nonneg h1t]
    exact mul_le_mul_of_nonneg_left (hop.trans (mul_le_mul_of_nonneg_right hosc (sq_nonneg _))) h1t
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (ε * ‖y‖ ^ 2)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (μ := volume) _ _
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hi_diff.norm hi2 hbound
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t) * (ε * ‖y‖ ^ 2) = (1 / 2 : ℝ) * ε * ‖y‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, hint_half]; ring
  exact hnorm_le.trans (hint_le.trans_eq hcalc)

private lemma pathwise_multidim_ito_identity {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) {t : ℝ≥0} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hx_cont : Continuous x) {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition t (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0))
    {L1 : ℝ}
    (hS1 : Tendsto (fun m ↦ ∑ k : Fin (N m), ∑ i : Fin d,
      fderiv ℝ u (x (grid m k.castSucc)) (EuclideanSpace.single i 1) *
        (x (grid m k.succ) i - x (grid m k.castSucc) i)) atTop (𝓝 L1))
    {V_plus V_minus : Fin d → Fin d → StieltjesFunction ℝ}
    (hqv_plus : ∀ i j : Fin d, HasPathwiseQuadVarAlong
      (fun r ↦ x r.toNNReal i + x r.toNNReal j) (V_plus i j) 0 (t : ℝ) atTop
      (fun m k ↦ (grid m k : ℝ)))
    (hqv_minus : ∀ i j : Fin d, HasPathwiseQuadVarAlong
      (fun r ↦ x r.toNNReal i - x r.toNNReal j) (V_minus i j) 0 (t : ℝ) atTop
      (fun m k ↦ (grid m k : ℝ))) :
    u (x t) - u (x 0) = L1 + (1 / 8 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      ((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V_plus i j).measure) -
        (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V_minus i j).measure)) := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let S1 (m : ℕ) : ℝ := ∑ k : Fin (N m), ∑ i : Fin d,
    fderiv ℝ u (x (grid m k.castSucc)) (e i) * (x (grid m k.succ) i - x (grid m k.castSucc) i)
  let S2 (m : ℕ) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin (N m),
    fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
      ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
        (x (grid m k.succ) j - x (grid m k.castSucc) j))
  let Rem (m : ℕ) : ℝ := ∑ k : Fin (N m),
    let Y := x (grid m k.succ) - x (grid m k.castSucc)
    (u (x (grid m k.succ)) - u (x (grid m k.castSucc)) -
      iteratedFDeriv ℝ 1 u (x (grid m k.castSucc)) (fun _ ↦ Y) -
      (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (x (grid m k.castSucc)) (fun _ ↦ Y))
  have hdecomp (m : ℕ) : u (x t) - u (x 0) = S1 m + S2 m + Rem m := by
    have htel : u (x t) - u (x 0) =
        ∑ k : Fin (N m), (u (x (grid m k.succ)) - u (x (grid m k.castSucc))) := by
      have hsum := Finset.sum_range_sub (fun k : ℕ ↦
        u (x (grid m (Fin.ofNat (N m + 1) (min k (N m)))))) (N m)
      have h0 : grid m (Fin.ofNat (N m + 1) (min 0 (N m))) = 0 := by
        simpa [Fin.ofNat] using (hgrid m).zero_eq
      have hN : grid m (Fin.ofNat (N m + 1) (min (N m) (N m))) = t := by
        have hidx : (Fin.ofNat (N m + 1) (min (N m) (N m)) : Fin (N m + 1)) = Fin.last (N m) := by
          ext; simp
        simpa [hidx] using (hgrid m).last_eq
      rw [hN, h0, ← Fin.sum_univ_eq_sum_range] at hsum
      rw [← hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : (Fin.ofNat (N m + 1) (min ((k : ℕ) + 1) (N m)) : Fin (N m + 1)) = k.succ := by
        ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)]
      have hk0 : (Fin.ofNat (N m + 1) (min (k : ℕ) (N m)) : Fin (N m + 1)) = k.castSucc := by
        ext; simp
      rw [hk1, hk0]
    have h1 (k : Fin (N m)) :
        iteratedFDeriv ℝ 1 u (x (grid m k.castSucc))
            (fun _ ↦ x (grid m k.succ) - x (grid m k.castSucc)) =
          ∑ i : Fin d, fderiv ℝ u (x (grid m k.castSucc)) (e i) *
            (x (grid m k.succ) i - x (grid m k.castSucc) i) := by
      rw [cmlm_apply_one_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDeriv_one_apply]; simp [e, mul_comm]
    have h2 (k : Fin (N m)) :
        (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (x (grid m k.castSucc))
            (fun _ ↦ x (grid m k.succ) - x (grid m k.castSucc)) =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
              ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
                (x (grid m k.succ) j - x (grid m k.castSucc) j)) := by
      rw [cmlm_apply_two_sum, one_div]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
          (x (grid m k.succ) j - x (grid m k.castSucc) j)) *
          fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) = _
      ring
    have hS2_swap : S2 m = ∑ k : Fin (N m), (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
          ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
            (x (grid m k.succ) j - x (grid m k.castSucc) j)) := by
      dsimp only [S2]
      have hswap : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin (N m),
          fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
            ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
              (x (grid m k.succ) j - x (grid m k.castSucc) j))) =
          ∑ k : Fin (N m), ∑ i : Fin d, ∑ j : Fin d,
            fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
              ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
                (x (grid m k.succ) j - x (grid m k.castSucc) j)) := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
    rw [htel, hS2_swap]; dsimp only [S1, Rem]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← h1 k, ← h2 k]; ring
  have hS2 : Tendsto S2 atTop (𝓝 ((1 / 8 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      ((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
          ∂(V_plus i j).measure) -
        (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
          ∂(V_minus i j).measure)))) := by
    have hpair (i j : Fin d) : Tendsto (fun m ↦ ∑ k : Fin (N m),
        fderiv ℝ (fderiv ℝ u) (x (grid m k.castSucc)) (e i) (e j) *
          ((x (grid m k.succ) i - x (grid m k.castSucc) i) *
            (x (grid m k.succ) j - x (grid m k.castSucc) j))) atTop
        (𝓝 (((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
            ∂(V_plus i j).measure) -
          (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
            ∂(V_minus i j).measure)) / 4)) := by
      let h : ℝ → ℝ := fun r ↦ fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
      have h_cont : ContinuousOn h (Icc 0 (t : ℝ)) := by
        have h2 : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ u) z (e i) (e j)) :=
          (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
            ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
              (e i)).continuous.comp
                ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero))
        exact (h2.comp (hx_cont.comp continuous_real_toNNReal)).continuousOn
      have hdiff := (((hasPathwiseQuadVarAlong_iff.mp (hqv_plus i j)).2.2.2.2 h h_cont).sub
        ((hasPathwiseQuadVarAlong_iff.mp (hqv_minus i j)).2.2.2.2 h h_cont)).div_const 4
      refine hdiff.congr fun m ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [h, Real.toNNReal_coe]; ring
    have hsum_ij := (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ hpair i j).const_mul (1 / 2 : ℝ)
    refine (hsum_ij.congr' (Eventually.of_forall fun _ ↦ rfl)).mono_right
      (le_of_eq (congrArg 𝓝 ?_))
    simp_rw [← Finset.sum_div]; ring
  have hnorm_sq_tend : Tendsto (fun m ↦ ∑ k : Fin (N m),
      ‖x (grid m k.succ) - x (grid m k.castSucc)‖ ^ 2) atTop
      (𝓝 (∑ i : Fin d, ((V_plus i i (t : ℝ) - V_plus i i 0) / 4))) := by
    have hi_tend (i : Fin d) : Tendsto (fun m ↦
        (1 / 4 : ℝ) * covariationSum (fun r ↦ x r.toNNReal i + x r.toNNReal i)
          (fun r ↦ x r.toNNReal i + x r.toNNReal i) (fun k ↦ (grid m k : ℝ))) atTop
        (𝓝 ((1 / 4 : ℝ) * (V_plus i i (t : ℝ) - V_plus i i 0))) :=
      ((hqv_plus i i).tendsto_covariationSum_self t.coe_nonneg).const_mul (1 / 4 : ℝ)
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hi_tend i).congr'
      (Eventually.of_forall fun m ↦ ?_) |>.mono_right (le_of_eq ?_)
    · simp_rw [covariationSum_self, Finset.mul_sum, Real.toNNReal_coe]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply]; ring
    · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hRem : Tendsto Rem atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let B : ℝ := ∑ i : Fin d, ((V_plus i i (t : ℝ) - V_plus i i 0) / 4) + 1
    have hB_pos : 0 < B := by
      have hnn : 0 ≤ ∑ i : Fin d, ((V_plus i i (t : ℝ) - V_plus i i 0) / 4) :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (sub_nonneg.mpr ((V_plus i i).mono t.coe_nonneg))
          (by norm_num)
      linarith
    have hB_ev : ∀ᶠ m in atTop,
        ∑ k : Fin (N m), ‖x (grid m k.succ) - x (grid m k.castSucc)‖ ^ 2 ≤ B :=
      (hnorm_sq_tend.eventually (Iio_mem_nhds (by linarith : _ < B))).mono fun _ h ↦ h.le
    obtain ⟨R, hR⟩ :=
      (isCompact_Icc.image_of_continuousOn hx_cont.continuousOn).isBounded.subset_closedBall 0
    obtain ⟨δ, hδ_pos, htaylor⟩ :=
      taylor_second_remainder_ball hu R (ε := ε / B) (div_pos hε hB_pos)
    obtain ⟨δ_x, hδx_pos, huc_x⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont.continuousOn) δ hδ_pos
    have hmesh_ev : ∀ᶠ m in atTop, (partitionMesh (grid m) : ℝ) < δ_x :=
      hmesh.eventually (Iio_mem_nhds hδx_pos)
    filter_upwards [hB_ev, hmesh_ev] with m hmB hm_mesh
    rw [Real.dist_eq, sub_zero]
    have hmem (j : Fin (N m + 1)) : grid m j ∈ Icc 0 t := (hgrid m).mem_Icc j
    calc |Rem m| ≤ ∑ k : Fin (N m), |u (x (grid m k.succ)) - u (x (grid m k.castSucc)) -
            iteratedFDeriv ℝ 1 u (x (grid m k.castSucc))
              (fun _ ↦ x (grid m k.succ) - x (grid m k.castSucc)) -
            (2 : ℝ)⁻¹ * iteratedFDeriv ℝ 2 u (x (grid m k.castSucc))
              (fun _ ↦ x (grid m k.succ) - x (grid m k.castSucc))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (N m),
            (1 / 2 : ℝ) * (ε / B) * ‖x (grid m k.succ) - x (grid m k.castSucc)‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hxk : x (grid m k.castSucc) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
            hR ⟨grid m k.castSucc, hmem k.castSucc, rfl⟩
          have hdist_t : dist (grid m k.succ) (grid m k.castSucc) < δ_x := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr
              (NNReal.coe_le_coe.mpr ((hgrid m).monotone (Fin.castSucc_le_succ k))))]
            exact (coe_sub_coe_le_partitionMesh (hgrid m).monotone k).trans_lt hm_mesh
          have hnorm_y : ‖x (grid m k.succ) - x (grid m k.castSucc)‖ < δ := by
            rw [← dist_eq_norm]
            exact huc_x _ (hmem k.succ) _ (hmem k.castSucc) hdist_t
          have hrem := htaylor (x (grid m k.castSucc)) hxk
            (x (grid m k.succ) - x (grid m k.castSucc)) hnorm_y
          simpa [add_sub_cancel] using hrem
      _ = (1 / 2 : ℝ) * (ε / B) *
            ∑ k : Fin (N m), ‖x (grid m k.succ) - x (grid m k.castSucc)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * (ε / B) * B :=
          mul_le_mul_of_nonneg_left hmB (by positivity)
      _ = ε / 2 := by field_simp [hB_pos.ne']
      _ < ε := half_lt_self hε
  have hlim : Tendsto (fun m ↦ S1 m + S2 m + Rem m) atTop (𝓝 (L1 + (1 / 8 : ℝ) * ∑ i : Fin d,
      ∑ j : Fin d, ((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
        ∂(V_plus i j).measure) -
        (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (x r.toNNReal) (e i) (e j)
          ∂(V_minus i j).measure)))) := by
    simpa only [add_zero] using (hS1.add hS2).add hRem
  dsimp only [e] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ hdecomp m) hlim

end MultilinearAndTaylor

/-! ### Section 2: Multidimensional Continuous Semimartingale Itô Formula -/

section SemimartingaleItoFormula

private lemma locallyBrownianIntegrable_fderiv_comp_mul {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    {σ : ℝ≥0 → Ω → ℝ} (hσ : LocallyBrownianIntegrable ℱ P σ) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ u (predictableLeftSample X s ω) (EuclideanSpace.single i 1) * σ s ω) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ u z (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ fderiv ℝ u (predictableLeftSample X s ω) (EuclideanSpace.single i 1)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hcont.stronglyMeasurable.comp_measurable
      (isStronglyPredictable_predictableLeftSample fun s ↦ (hX_ad s).stronglyMeasurable).measurable
  exact hσ.mul_continuous_predictable hpred (hX_cont.mono fun _ hc ↦
    (hcont.comp hc).congr fun s ↦ by
      dsimp only [Function.comp_apply]
      rw [predictableLeftSample_eq_of_continuous hc s])

private lemma integrableOn_ito_hessian_term {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (T : ℝ≥0) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (σ i k)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ∑ i : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, σ i k s ω * σ j k s ω) *
        fderiv ℝ (fderiv ℝ u) (X s ω)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (Ioc 0 T) nnvolume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have h2 (i j : Fin d) : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ u) z (e i) (e j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (e i)).continuous.comp
        ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero))
  filter_upwards [hX_cont, ae_all_iff.mpr fun p : Fin d × Fin d ↦
    (hσ p.1 p.2).ae_integrableOn_sq] with ω hcX hsq
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hcont_ij : Continuous (fun s : ℝ≥0 ↦ fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) :=
    (h2 i j).comp hcX
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hcont_ij.continuousOn
  have hsum_int : IntegrableOn (fun s ↦ ∑ k : Fin d, σ i k s ω * σ j k s ω) (Ioc 0 T) nnvolume := by
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    have hdom : IntegrableOn (fun s ↦ (σ i k s ω) ^ 2 + (σ j k s ω) ^ 2) (Ioc 0 T) nnvolume :=
      (hsq (i, k) T).add (hsq (j, k) T)
    have h1 : Measurable (fun s ↦ σ i k s ω) :=
      ((hσ i k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω)))
    have h2m : Measurable (fun s ↦ σ j k s ω) :=
      ((hσ j k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω)))
    refine hdom.mono' (h1.mul h2m).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono
      fun s _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [sq_nonneg (σ i k s ω + σ j k s ω)],
      by nlinarith [sq_nonneg (σ i k s ω - σ j k s ω)]⟩
  refine (hsum_int.norm.const_mul C).mono'
    (hsum_int.aestronglyMeasurable.mul
      (hcont_ij.continuousOn.aestronglyMeasurable measurableSet_Ioc))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩)
    (abs_nonneg _)

private lemma ito_formula_semimartingale_fixed_time {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ≥0)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {A : Fin d → ℝ≥0 → Ω → ℝ}
    (hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ A i s ω))
    (hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 t))
    {σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (σ i k))
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ t, ∀ i : Fin d,
      X s ω i = X 0 ω i + A i s ω + multiLocalItoIntegral hB (σ i) s ω) :
    (fun ω ↦ u (X t ω) - u (X 0 ω)) =ᵐ[P] fun ω ↦
      (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (EuclideanSpace.single i 1)) (A i) t ω) +
      (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) *
          σ i k s ω') t ω) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let G : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω ↦ fderiv ℝ u (X s ω) (e i)
  have hG_cont_map (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hG_ad (i : Fin d) : Adapted ℱ (G i) := fun s ↦
    (hG_cont_map i).measurable.comp (hX_ad s)
  have hG_cont (i : Fin d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ G i s ω) :=
    hX_cont.mono fun _ hc ↦ (hG_cont_map i).comp hc
  have hpred_G (i : Fin d) :
      IsStronglyPredictable ℱ (fun s ω ↦ fderiv ℝ u (predictableLeftSample X s ω) (e i)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hG_cont_map i).stronglyMeasurable.comp_measurable
      (isStronglyPredictable_predictableLeftSample fun s ↦ (hX_ad s).stronglyMeasurable).measurable
  have hGX_congr (i k : Fin d) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ predictableLeftSample (G i) s ω' * σ i k s ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') :=
    (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      ((hσ i k).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample fun s ↦ ((hG_ad i) s).stronglyMeasurable)
        ((hG_cont i).mono fun _ hGc ↦ hGc.congr fun s ↦
          (predictableLeftSample_eq_of_continuous hGc s).symm))
      ((hpred_G i).mul (hσ i k).isStronglyPredictable)
      fun _ ↦ hX_cont.mono fun ω hcX ↦ .of_forall fun s ↦ by
        have hGc : Continuous (fun s ↦ G i s ω) := (hG_cont_map i).comp hcX
        rw [predictableLeftSample_eq_of_continuous hGc s,
          predictableLeftSample_eq_of_continuous hcX s]
  have hM_coord (i : Fin d) :
      TendstoInMeasure P
        (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
          G i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω *
            (X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i -
              X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω i))
        atTop
        (fun ω ↦ stieltjesProcessIntegral (G i) (A i) t ω +
          multiLocalItoIntegral hB
            (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω) := by
    have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
    have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
    have hM0_ae : multiLocalItoIntegral hB (σ i) 0 =ᵐ[P] 0 :=
      hB.multiLocalItoIntegral_zero_time_ae_eq hcB (hσ i)
    have hM_riem := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hcB (hG_ad i) (hG_cont i)
      ((hB.isStronglyPredictable_multiLocalItoIntegral (σ i)).stronglyAdapted.adapted) (hσ i)
      (T := t) (b := 0) (.of_forall fun _ ↦ integrableOn_zero) (by
        filter_upwards [hM0_ae] with ω h0 s _
        simp only [Pi.zero_apply] at h0
        simp only [Pi.zero_apply, integral_zero, add_zero, h0, zero_add])
    have hM_riem' : TendstoInMeasure P
        (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
          G i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω *
            (multiLocalItoIntegral hB (σ i) ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω -
              multiLocalItoIntegral hB (σ i) (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω))
        atTop
        (fun ω ↦ multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω) := by
      refine hM_riem.congr_right ?_
      filter_upwards [ae_all_iff.mpr fun k ↦ (hGX_congr i k).ae_eq_eval t] with ω hk
      simp only [multiLocalItoIntegral_apply, Pi.zero_apply, mul_zero, integral_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ hk k
    let SA (m : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (2 ^ m),
      G i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω *
        (A i ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω -
          A i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω)
    have hA_sm (s : ℝ≥0) (hs : s ≤ t) : AEStronglyMeasurable (A i s) P := by
      have hsm : StronglyMeasurable (fun ω ↦ X s ω i - X 0 ω i -
          multiLocalItoIntegral hB (σ i) s ω) := by
        have hXsm (r : ℝ≥0) : StronglyMeasurable (fun ω ↦ X r ω i) :=
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
            ((hX_ad r).mono (ℱ.le r) le_rfl) |>.stronglyMeasurable
        exact ((hXsm s).sub (hXsm 0)).sub
          ((hB.isStronglyPredictable_multiLocalItoIntegral (σ i)).stronglyAdapted s |>.mono
            (ℱ.le s))
      refine hsm.aestronglyMeasurable.congr ?_
      filter_upwards [hX] with ω hω
      have heq := hω s hs i; linarith
    have hSA_asm (m : ℕ) : AEStronglyMeasurable (SA m) P := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hk1 : (((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0) ≤ t := by
        have hle : ((k + 1 : ℕ) : ℝ≥0) ≤ (2 ^ m : ℝ≥0) := by
          exact_mod_cast (Finset.mem_range.mp hk)
        exact div_le_of_le_mul₀ (by positivity) zero_le
          ((mul_le_mul_of_nonneg_right hle zero_le).trans_eq (mul_comm _ _))
      have hk0 : (((k : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0) ≤ t :=
        le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_succ k) zero_le) (by positivity)) hk1
      have hGsm : AEStronglyMeasurable
          (fun ω ↦ G i (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) P :=
        (((hG_ad i) _).mono (ℱ.le _) le_rfl).aestronglyMeasurable
      exact hGsm.mul ((hA_sm _ hk1).sub (hA_sm _ hk0))
    have hSA_tend :
        TendstoInMeasure P SA atTop (fun ω ↦ stieltjesProcessIntegral (G i) (A i) t ω) := by
      refine tendstoInMeasure_of_tendsto_ae hSA_asm ?_
      filter_upwards [hG_cont i, hA_cont i, hA_bv i] with ω hcG hcA hbvA
      have hlim := tendsto_leftItoSum_stieltjesProcessIntegral hcG.continuousOn
        hcA.continuousOn hbvA
        (fun m ↦ (hπ m).monotone) (fun m ↦ (hπ m).zero_eq) (fun m ↦ (hπ m).last_eq)
        (fun m j ↦ coe_sub_coe_le_partitionMesh (hπ m).monotone j) hmesh
      refine hlim.congr fun m ↦ ?_
      dsimp only [SA]
      rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [uniformNNRealGrid_apply]
    refine (tendstoInMeasure_add_real hSA_tend hM_riem').congr_left fun m ↦ ?_
    filter_upwards [hX] with ω hω
    dsimp only [SA]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0) ≤ t := by
      have hle : ((k + 1 : ℕ) : ℝ≥0) ≤ (2 ^ m : ℝ≥0) := by
        exact_mod_cast (Finset.mem_range.mp hk)
      exact div_le_of_le_mul₀ (by positivity) zero_le
        ((mul_le_mul_of_nonneg_right hle zero_le).trans_eq (mul_comm _ _))
    have hk0 : (((k : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0) ≤ t :=
      le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ k) zero_le) (by positivity)) hk1
    rw [hω _ hk1 i, hω _ hk0 i]
    ring
  have hS1_prob := tendstoInMeasure_finset_sum_real (Finset.univ : Finset (Fin d))
    (fun i _ ↦ hM_coord i)
  choose τ hτ_loc hτ_mono hτ_pos hτ_bi using fun i k ↦
    (hσ i k).exists_isLocalizingSequence_brownianIntegrable
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun R ω ↦
    Finset.univ.inf fun p : Fin d × Fin d ↦ τ p.1 p.2 R ω
  have hlt_inf_iff {R : ℕ} {ω : Ω} {a : WithTop ℝ≥0} :
      a < ν R ω ↔ a < ⊤ ∧ ∀ i k : Fin d, a < τ i k R ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h i k; exact h.trans_le (Finset.inf_le (Finset.mem_univ (i, k)))
      · intro h
        by_cases hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty
        · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ
            (fun p : Fin d × Fin d ↦ τ p.1 p.2 R ω) hne
          have hinf : ν R ω = τ p₀.1 p₀.2 R ω :=
            le_antisymm (Finset.inf_le (Finset.mem_univ p₀))
              (Finset.le_inf fun p _ ↦ hp₀ p (Finset.mem_univ p))
          exact hinf.symm ▸ h p₀.1 p₀.2
        · have hemp : (Finset.univ : Finset (Fin d × Fin d)) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hne
          dsimp only [ν]; rw [hemp, Finset.inf_empty]; exact lt_top_iff_ne_top.mpr ha
  have hν_st (R : ℕ) : IsStoppingTime ℱ (ν R) := by
    intro s
    have heq : {ω | ν R ω ≤ (s : WithTop ℝ≥0)} =
        ⋃ p : Fin d × Fin d, {ω | τ p.1 p.2 R ω ≤ (s : WithTop ℝ≥0)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h; by_contra hno; push Not at hno
        exact (hlt_inf_iff.mpr ⟨WithTop.coe_lt_top s, fun i k ↦ hno (i, k)⟩).not_ge h
      · rintro ⟨p, hp⟩; exact (Finset.inf_le (Finset.mem_univ p)).trans hp
    rw [heq]; exact MeasurableSet.iUnion fun p ↦ (hτ_loc p.1 p.2).isStoppingTime R s
  have hν_top : ∀ᵐ ω ∂P, Tendsto (fun R ↦ ν R ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦ (hτ_loc p.1 p.2).tendsto_top]
      with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    have hev : ∀ p : Fin d × Fin d, ∀ᶠ R in atTop, a < τ p.1 p.2 R ω := fun p ↦
      (tendsto_order.mp (hω p)).1 a ha
    filter_upwards [Filter.eventually_all.mpr hev] with R hR
    exact hlt_inf_iff.mpr ⟨ha, fun i k ↦ hR (i, k)⟩
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      u (X t ω) - u (X 0 ω) =
        (∑ i : Fin d, stieltjesProcessIntegral (G i) (A i) t ω) +
        (∑ i : Fin d, multiLocalItoIntegral hB
          (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω) +
        (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
          (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
            fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) ∂nnvolume := by
    let σR : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i k s ω ↦
      if (s : WithTop ℝ≥0) ≤ ν R ω then σ i k s ω else 0
    have hσR_bi (i k : Fin d) : BrownianIntegrable ℱ P (σR i k) := by
      have heq : σR i k = fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then
          (if (s : WithTop ℝ≥0) ≤ τ i k R ω then σ i k s ω else 0) else 0 := by
        ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ ν R ω
        · dsimp only [σR]
          have hτ : (s : WithTop ℝ≥0) ≤ τ i k R ω :=
            h.trans (Finset.inf_le (f := fun p : Fin d × Fin d ↦ τ p.1 p.2 R ω)
              (Finset.mem_univ (i, k)))
          simp only [h, hτ, ↓reduceIte]
        · dsimp only [σR]; simp only [h, ↓reduceIte]
      rw [heq]; exact (hτ_bi i k R).ite_le (hν_st R)
    let MR : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ indepMultiIto hB (σR i)
    let M_sgn (b : Bool) (i j : Fin d) : ℝ≥0 → Ω → ℝ :=
      indepMultiIto hB
        (fun k s ω ↦ if b then σR i k s ω + σR j k s ω else σR i k s ω - σR j k s ω)
    let g_sgn (b : Bool) (i j : Fin d) : ℝ≥0 → Ω → ℝ := fun s ω ↦
      ∑ k : Fin d, (if b then σR i k s ω + σR j k s ω else σR i k s ω - σR j k s ω) ^ 2
    have hσ_sgn_bi (b : Bool) (i j k : Fin d) : BrownianIntegrable ℱ P
        (fun s ω ↦ if b then σR i k s ω + σR j k s ω else σR i k s ω - σR j k s ω) := by
      cases b
      · exact (hσR_bi i k).sub (hσR_bi j k)
      · exact (hσR_bi i k).add (hσR_bi j k)
    have hM_sgn_eq (b : Bool) (i j : Fin d) :
        M_sgn b i j ≡ᵐ[P] fun s ω ↦ if b then MR i s ω + MR j s ω else MR i s ω - MR j s ω := by
      have hk (k : Fin d) :
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω ↦ if b then σR i k s ω + σR j k s ω else σR i k s ω - σR j k s ω) ≡ᵐ[P]
          fun s ω ↦ if b then
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (σR i k) s ω +
              (hB.coord_isFilteredPreBrownianReal k).itoIntegral (σR j k) s ω else
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (σR i k) s ω -
              (hB.coord_isFilteredPreBrownianReal k).itoIntegral (σR j k) s ω := by
        cases b
        · exact (hB.coord_isFilteredPreBrownianReal k).itoIntegral_sub_indist (hcB k)
            (hσR_bi i k) (hσR_bi j k)
        · exact (hB.coord_isFilteredPreBrownianReal k).itoIntegral_add_indist (hcB k)
            (hσR_bi i k) (hσR_bi j k)
      filter_upwards [ae_all_iff.mpr hk] with ω hω s
      cases b <;>
        simp only [M_sgn, MR, indepMultiIto_apply, Bool.false_eq_true, ↓reduceIte] at hω ⊢
      · rw [Finset.sum_congr rfl fun k _ ↦ hω k s, ← Finset.sum_sub_distrib]
      · rw [Finset.sum_congr rfl fun k _ ↦ hω k s, ← Finset.sum_add_distrib]
    have hg_nn (b : Bool) (i j : Fin d) (s : ℝ≥0) (ω : Ω) : 0 ≤ g_sgn b i j s ω :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hg_int (b : Bool) (i j : Fin d) : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
        IntegrableOn (fun s ↦ g_sgn b i j s ω) (Ioc 0 S) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦
          (hσR_bi p.1 p.2).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hsq S
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hdom : IntegrableOn (fun s ↦ 2 * ((σR i k s ω) ^ 2 + (σR j k s ω) ^ 2))
          (Ioc 0 S) nnvolume := ((hsq (i, k) S).add (hsq (j, k) S)).const_mul 2
      have hmeas : AEStronglyMeasurable (fun s ↦
          (if b then σR i k s ω + σR j k s ω else σR i k s ω - σR j k s ω) ^ 2)
          (nnvolume.restrict (Ioc 0 S)) := by
        have h1 : Measurable (fun s ↦ σR i k s ω) :=
          ((hσR_bi i k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω)))
        have h2 : Measurable (fun s ↦ σR j k s ω) :=
          ((hσR_bi j k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω)))
        cases b
        · exact ((h1.sub h2).pow_const 2).aestronglyMeasurable
        · exact ((h1.add h2).pow_const 2).aestronglyMeasurable
      refine hdom.mono' hmeas (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      split_ifs <;> nlinarith [sq_nonneg (σR i k s ω + σR j k s ω),
        sq_nonneg (σR i k s ω - σR j k s ω)]
    have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
    have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
    have hmesh_min (u : ℝ≥0) :
        Tendsto (fun m ↦ (partitionMesh (fun l ↦ min (uniformNNRealGrid t m l) u) : ℝ))
          atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
        (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u)) hmesh
    let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (t : ℝ)}
    let f_cov : (Bool × (Fin d × Fin d)) × (Unit ⊕ Q_rat) → ℕ → Ω → ℝ
      | ⟨(b, i, j), Sum.inl ()⟩, m, ω =>
          covariationSum (fun s ↦ M_sgn b i j s ω) (fun s ↦ M_sgn b i j s ω)
            (fun l ↦ min (uniformNNRealGrid t m l) t)
      | ⟨(b, i, j), Sum.inr q⟩, m, ω =>
          covariationSum (fun s ↦ M_sgn b i j s ω) (fun s ↦ M_sgn b i j s ω)
            (fun l ↦ min (uniformNNRealGrid t m l) ⟨q.1, q.2.1⟩)
    let lim_cov : (Bool × (Fin d × Fin d)) × (Unit ⊕ Q_rat) → Ω → ℝ
      | ⟨(b, i, j), Sum.inl ()⟩, ω => ∫ s in Ioc 0 t, g_sgn b i j s ω ∂nnvolume
      | ⟨(b, i, j), Sum.inr q⟩, ω => ∫ s in Ioc 0 ⟨q.1, q.2.1⟩, g_sgn b i j s ω ∂nnvolume
    obtain ⟨φ, hφ, hae_cov⟩ := exists_strictMono_ae_forall_countable (f := f_cov) (g := lim_cov)
      fun a ↦ by
        rcases a with ⟨⟨b, i, j⟩, s⟩
        have hclip (u : ℝ≥0) (hu_le : u ≤ t) : TendstoInMeasure P
            (fun m ω ↦ covariationSum (fun s ↦ M_sgn b i j s ω) (fun s ↦ M_sgn b i j s ω)
              (fun l ↦ min (uniformNNRealGrid t m l) u))
            atTop (fun ω ↦ ∫ s in Ioc 0 u, g_sgn b i j s ω ∂nnvolume) := by
          have hm := hB.tendstoInMeasure_covariationSum_indepMultiIto hcB (hσ_sgn_bi b i j)
            (fun m ↦ isGridPartition_min hu_le (hπ m)) (hmesh_min u)
          refine hm.congr_right ?_
          filter_upwards [ae_all_iff.mpr fun p : Fin d × Fin d ↦
            (hσR_bi p.1 p.2).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hsq
          simp only [multiItoQuadVar_apply, itoQuadVar_apply, g_sgn]
          refine (integral_finsetSum Finset.univ fun k _ ↦ ?_).symm
          have hdom : IntegrableOn (fun s ↦ 2 * ((σR i k s ω) ^ 2 + (σR j k s ω) ^ 2))
              (Ioc 0 u) nnvolume := ((hsq (i, k) u).add (hsq (j, k) u)).const_mul 2
          have h1 : Measurable (fun s ↦ σR i k s ω) :=
            ((hσR_bi i k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk (measurable_const (a := ω)))
          have h2 : Measurable (fun s ↦ σR j k s ω) :=
            ((hσR_bi j k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
              (measurable_id.prodMk (measurable_const (a := ω)))
          refine hdom.mono' (by
            cases b
            · exact ((h1.sub h2).pow_const 2).aestronglyMeasurable
            · exact ((h1.add h2).pow_const 2).aestronglyMeasurable)
            (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          split_ifs <;> nlinarith [sq_nonneg (σR i k s ω + σR j k s ω),
            sq_nonneg (σR i k s ω - σR j k s ω)]
        cases s with
        | inl _ => exact hclip t le_rfl
        | inr q => exact hclip ⟨q.1, q.2.1⟩ (NNReal.coe_le_coe.mp q.2.2)
    obtain ⟨ψ, hψ, hS1_ae⟩ := (hS1_prob.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    have hc_Msgn : ∀ (b : Bool) (i j : Fin d), ∀ᵐ ω ∂P, Continuous (fun s ↦ M_sgn b i j s ω) :=
      fun b i j ↦ hB.ae_continuous_indepMultiIto hcB (hσ_sgn_bi b i j)
    filter_upwards [hX_cont, ae_all_iff.mpr hA_cont, ae_all_iff.mpr hA_bv, hX,
      ae_all_iff.mpr fun i : Fin d ↦
        hB.stoppedProcess_multiLocalItoIntegral_indist hcB (hσ i) (hν_st R),
      ae_all_iff.mpr fun i : Fin d ↦
        hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB (hσR_bi i),
      ae_all_iff.mpr fun b : Bool ↦ ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦
        hc_Msgn b i j,
      ae_all_iff.mpr fun b : Bool ↦ ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦
        hg_int b i j,
      ae_all_iff.mpr fun b : Bool ↦ ae_all_iff.mpr fun i : Fin d ↦ ae_all_iff.mpr fun j : Fin d ↦
        hM_sgn_eq b i j,
      hae_cov, hS1_ae] with
      ω hcX hcA hbvA hXω hstop_M hloc_M hcMsgn hgint hMeq hcovω hS1ω htν
    have hMR_eq (i : Fin d) (s : ℝ≥0) (hs : s ≤ t) :
        multiLocalItoIntegral hB (σ i) s ω = MR i s ω := by
      have hs_ν : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs).trans htν.le
      have h1 := hstop_M i s
      rw [stoppedProcess_eq_of_le hs_ν] at h1
      exact h1.trans (hloc_M i s)
    let V (b : Bool) (i j : Fin d) := densityStieltjes (hg_nn b i j · ω) (hgint b i j)
    have hqv_raw (b : Bool) (i j : Fin d) : HasPathwiseQuadVarAlong
        (fun r ↦ M_sgn b i j r.toNNReal ω) (V b i j) 0 (t : ℝ) atTop
        (fun m l ↦ (uniformNNRealGrid t (φ (ψ m)) l : ℝ)) := by
      have hqv_φ : HasPathwiseQuadVarAlong
          (fun r ↦ M_sgn b i j r.toNNReal ω) (V b i j) 0 (t : ℝ) atTop
          (fun m l ↦ (uniformNNRealGrid t (φ m) l : ℝ)) := by
        refine hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcMsgn b i j)
          (continuous_densityStieltjes _ (hgint b i j)) (by simp)
          (fun m ↦ hπ (φ m)) (hmesh.comp hφ.tendsto_atTop) ?_ ?_
        · simpa only [f_cov, lim_cov, V, densityStieltjes_apply, Real.toNNReal_coe]
            using hcovω ⟨(b, i, j), Sum.inl ()⟩
        · intro q hq
          have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
          simpa only [f_cov, lim_cov, hq_nn, V, densityStieltjes_apply]
            using hcovω ⟨(b, i, j), Sum.inr ⟨q, hq⟩⟩
      exact hasPathwiseQuadVarAlong_comp_nat hqv_φ hψ
    have hqv_sgn (b : Bool) (i j : Fin d) : HasPathwiseQuadVarAlong
        (fun r ↦ if b then X r.toNNReal ω i + X r.toNNReal ω j else
          X r.toNNReal ω i - X r.toNNReal ω j) (V b i j) 0 (t : ℝ) atTop
        (fun m l ↦ (uniformNNRealGrid t (φ (ψ m)) l : ℝ)) := by
      let A_sgn (r : ℝ) : ℝ := if b then
        X 0 ω i + X 0 ω j + A i r.toNNReal ω + A j r.toNNReal ω else
        X 0 ω i - X 0 ω j + A i r.toNNReal ω - A j r.toNNReal ω
      have hAc : ContinuousOn A_sgn (Icc 0 (t : ℝ)) := by
        have hci : ContinuousOn (fun r : ℝ ↦ A i r.toNNReal ω) (Icc 0 (t : ℝ)) :=
          ((hcA i).comp continuous_real_toNNReal).continuousOn
        have hcj : ContinuousOn (fun r : ℝ ↦ A j r.toNNReal ω) (Icc 0 (t : ℝ)) :=
          ((hcA j).comp continuous_real_toNNReal).continuousOn
        cases b
        · exact (((continuousOn_const (c := X 0 ω i - X 0 ω j)).add hci).sub hcj).congr
            fun r _ ↦ by simp [A_sgn]
        · exact (((continuousOn_const (c := X 0 ω i + X 0 ω j)).add hci).add hcj).congr
            fun r _ ↦ by simp [A_sgn]
      have hAbv : BoundedVariationOn A_sgn (Icc 0 (t : ℝ)) := by
        have hbv_i : BoundedVariationOn (fun r : ℝ ↦ A i r.toNNReal ω) (Icc 0 (t : ℝ)) := by
          simpa only [NNReal.coe_zero] using
            (boundedVariationOn_comp_toNNReal_iff (fun s ↦ A i s ω) 0 t).mpr (hbvA i)
        have hbv_j : BoundedVariationOn (fun r : ℝ ↦ A j r.toNNReal ω) (Icc 0 (t : ℝ)) := by
          simpa only [NNReal.coe_zero] using
            (boundedVariationOn_comp_toNNReal_iff (fun s ↦ A j s ω) 0 t).mpr (hbvA j)
        have hbv_c (c : ℝ) : BoundedVariationOn (fun _ : ℝ ↦ c) (Icc 0 (t : ℝ)) :=
          (monotoneOn_const (c := c) (s := Icc 0 (t : ℝ))).boundedVariationOn (C := |c|)
            fun _ _ ↦ le_rfl
        cases b
        · exact (((hbv_c (X 0 ω i - X 0 ω j)).add hbv_i).sub hbv_j).congr fun r _ ↦ by
            simp [A_sgn]
        · exact (((hbv_c (X 0 ω i + X 0 ω j)).add hbv_i).add hbv_j).congr fun r _ ↦ by
            simp [A_sgn]
      refine hasPathwiseQuadVarAlong_congr_Icc
        ((hqv_raw b i j).add_of_boundedVariationOn t.coe_nonneg hAc hAbv) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
      dsimp only [Pi.add_apply, A_sgn]
      rw [hMeq b i j r.toNNReal, ← hMR_eq i r.toNNReal hr_le, ← hMR_eq j r.toNNReal hr_le,
        hXω r.toNNReal hr_le i, hXω r.toNNReal hr_le j]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    have hS1' : Tendsto (fun m ↦ ∑ k : Fin (2 ^ (φ (ψ m))), ∑ i : Fin d,
        fderiv ℝ u (X (uniformNNRealGrid t (φ (ψ m)) k.castSucc) ω) (e i) *
          (X (uniformNNRealGrid t (φ (ψ m)) k.succ) ω i -
            X (uniformNNRealGrid t (φ (ψ m)) k.castSucc) ω i))
        atTop
        (𝓝 ((∑ i : Fin d, stieltjesProcessIntegral (G i) (A i) t ω) +
          ∑ i : Fin d, multiLocalItoIntegral hB
            (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω)) := by
      refine (hS1ω.mono_right (le_of_eq (congrArg 𝓝 Finset.sum_add_distrib))).congr fun m ↦ ?_
      dsimp only [Function.comp_apply, G]
      rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [uniformNNRealGrid_apply]
    have hito := pathwise_multidim_ito_identity hu hcX (fun m ↦ hπ (φ (ψ m)))
      ((hmesh.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) hS1'
      (fun i j ↦ by simpa only [↓reduceIte] using hqv_sgn true i j)
      (fun i j ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using hqv_sgn false i j)
    have h2_cont (i j : Fin d) : ContinuousOn
        (fun r : ℝ ↦ fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω) (e i) (e j)) (Icc 0 (t : ℝ)) := by
      have hc2 : Continuous (fun z ↦ fderiv ℝ (fderiv ℝ u) z (e i) (e j)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
            (e i)).continuous.comp
              ((hu.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero))
      exact (hc2.comp (hcX.comp continuous_real_toNNReal)).continuousOn
    have hst_eq (b : Bool) (i j : Fin d) :
        ∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω) (e i) (e j)
          ∂(V b i j).measure =
        ∫ s in Ioc 0 t,
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j) * g_sgn b i j s ω ∂nnvolume := by
      simpa only [Real.toNNReal_coe] using setIntegral_densityStieltjes_eq
        (hg_nn b i j · ω) (hgint b i j) t (h2_cont i j)
    have hint_sgn (b : Bool) (i j : Fin d) :
        IntegrableOn (fun s ↦ fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j) * g_sgn b i j s ω)
          (Ioc 0 t) nnvolume := by
      have hcont_s : ContinuousOn (fun s : ℝ≥0 ↦ fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j))
          (Icc 0 t) :=
        ((h2_cont i j).comp NNReal.continuous_coe.continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ≥0) t) ↦
            ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩).congr fun s _ ↦ by
          dsimp only [Function.comp_apply]; rw [Real.toNNReal_coe]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_s
      refine ((hgint b i j t).norm.const_mul C).mono'
        (((hcont_s.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self).mul
          (hgint b i j t).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs.2⟩)
        (abs_nonneg _)
    have hdiff_int (i j : Fin d) :
        (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω) (e i) (e j)
          ∂(V true i j).measure) -
        (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω) (e i) (e j)
          ∂(V false i j).measure) =
        ∫ s in Ioc 0 t,
          (4 : ℝ) * ((∑ k : Fin d, σ i k s ω * σ j k s ω) *
            fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) ∂nnvolume := by
      rw [hst_eq true i j, hst_eq false i j,
        ← integral_sub (hint_sgn true i j) (hint_sgn false i j)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hle : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs.2).trans htν.le
      have hσR_eq (a b' : Fin d) : σR a b' s ω = σ a b' s ω := by
        dsimp only [σR]; simp only [hle, ↓reduceIte]
      have hg_diff : g_sgn true i j s ω - g_sgn false i j s ω =
          4 * ∑ k : Fin d, σ i k s ω * σ j k s ω := by
        simp only [g_sgn, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hσR_eq i k, hσR_eq j k]; ring
      rw [← mul_sub, hg_diff]; ring
    have hpair_int (i j : Fin d) :
        IntegrableOn (fun s ↦ (4 : ℝ) * ((∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j))) (Ioc 0 t) nnvolume := by
      have heq : (fun s ↦ (4 : ℝ) * ((∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j))) =ᵐ[nnvolume.restrict (Ioc 0 t)]
          fun s ↦ fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j) * g_sgn true i j s ω -
            fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j) * g_sgn false i j s ω := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
        have hle : (s : WithTop ℝ≥0) ≤ ν R ω := (WithTop.coe_le_coe.mpr hs.2).trans htν.le
        have hσR_eq (a b' : Fin d) : σR a b' s ω = σ a b' s ω := by
          dsimp only [σR]; simp only [hle, ↓reduceIte]
        simp only [g_sgn, Bool.false_eq_true, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [show (∑ k : Fin d, ((σR i k s ω + σR j k s ω) ^ 2 -
            (σR i k s ω - σR j k s ω) ^ 2)) =
            4 * ∑ k : Fin d, σ i k s ω * σ j k s ω by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hσR_eq i k, hσR_eq j k]; ring]
        ring
      exact ((hint_sgn true i j).sub (hint_sgn false i j)).congr_fun_ae heq.symm
    rw [hito]; congr 1
    dsimp only [e] at hdiff_int hpair_int
    have hinner (i : Fin d) :
        (∑ j : Fin d,
          ((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V true i j).measure) -
            (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V false i j).measure))) =
          ∫ s in Ioc 0 t, ∑ j : Fin d,
            (4 : ℝ) * ((∑ k : Fin d, σ i k s ω * σ j k s ω) *
              fderiv ℝ (fderiv ℝ u) (X s ω)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∂nnvolume := by
      simp_rw [hdiff_int]
      exact (integral_finsetSum Finset.univ fun j _ ↦ hpair_int i j).symm
    have houter :
        (∑ i : Fin d, ∑ j : Fin d,
          ((∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V true i j).measure) -
            (∫ r in Ioc 0 (t : ℝ), fderiv ℝ (fderiv ℝ u) (X r.toNNReal ω)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂(V false i j).measure))) =
          ∫ s in Ioc 0 t, ∑ i : Fin d, ∑ j : Fin d,
            (4 : ℝ) * ((∑ k : Fin d, σ i k s ω * σ j k s ω) *
              fderiv ℝ (fderiv ℝ u) (X s ω)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ∂nnvolume := by
      simp_rw [hinner]
      exact (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hpair_int i j).symm
    rw [houter, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  filter_upwards [hν_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  exact hR R hR'

/-- **$d$-Dimensional $C^2$ Itô formula for continuous Brownian semimartingales** on `[0, T]`:
simultaneous `P`-almost-sure identity for all `t ≤ T`, with finite-variation part `A` integrated
as a Stieltjes process integral and stochastic integral driven by `B` against
`predictableLeftSample X`. -/
theorem ito_formula_semimartingale {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {A : Fin d → ℝ≥0 → Ω → ℝ}
    (hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ A i s ω))
    (hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T))
    {σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (σ i k))
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      X s ω i = X 0 ω i + A i s ω + multiLocalItoIntegral hB (σ i) s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, u (X t ω) - u (X 0 ω) =
      (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (EuclideanSpace.single i 1)) (A i) t ω) +
      (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) *
          σ i k s ω') t ω) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        ∂nnvolume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hcont_G (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hcL : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ u (X t ω) - u (X 0 ω)) (Icc 0 T) :=
    hX_cont.mono fun _ hcX ↦ ((hu.continuous.comp hcX).sub continuous_const).continuousOn
  have hloc_int (i : Fin d) (k : Fin d) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') :=
    locallyBrownianIntegrable_fderiv_comp_mul hu hX_ad hX_cont (hσ i k) i
  have hcR : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦
      (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) (A i) t ω) +
      (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) ∂nnvolume) (Icc 0 T) := by
    filter_upwards [hX_cont, ae_all_iff.mpr hA_cont, ae_all_iff.mpr hA_bv,
      ae_all_iff.mpr fun i : Fin d ↦
        hB.ae_continuous_multiLocalItoIntegral hcB (fun k ↦ hloc_int i k),
      integrableOn_ito_hessian_term hu T hX_cont hσ] with ω hcX hcA hbvA hcM hint
    have hc1 : ContinuousOn (fun t : ℝ≥0 ↦
        ∑ i : Fin d, stieltjesProcessIntegral (fun s ω' ↦ fderiv ℝ u (X s ω') (e i)) (A i) t ω)
        (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_stieltjesProcessIntegral ((hcont_G i).comp hcX).continuousOn
          (hcA i).continuousOn (hbvA i)
    have hc2 : ContinuousOn (fun t : ℝ≥0 ↦ ∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') t ω)
        (Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ (hcM i).continuousOn
    have hc3 : ContinuousOn (fun t : ℝ≥0 ↦ (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (e i) (e j)) ∂nnvolume) (Icc 0 T) :=
      continuousOn_const.mul ((continuousOn_and_boundedVariationOn_integral_Ioc hint).1.congr
        fun t ht ↦ by dsimp only; rw [min_eq_left ht.2])
    exact (hc1.add hc2).add hc3
  have hfix (t : ℝ≥0) (ht : t ≤ T) :=
    ito_formula_semimartingale_fixed_time hB hcB hu t hX_ad hX_cont hA_cont
      (fun i ↦ (hA_bv i).mono fun _ h ↦ h.mono (Icc_subset_Icc_right ht)) hσ
      (hX.mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T hcL hcR (hfix T le_rfl) (hfix 0 zero_le)
    fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_semimartingale` where `X s ω'` appears
directly inside `multiLocalItoIntegral` instead of `predictableLeftSample X s ω'`. -/
theorem ito_formula_semimartingale_predictable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {A : Fin d → ℝ≥0 → Ω → ℝ}
    (hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ A i s ω))
    (hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ A i s ω) (Icc 0 T))
    {σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (σ i k))
    (hX : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i : Fin d,
      X s ω i = X 0 ω i + A i s ω + multiLocalItoIntegral hB (σ i) s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, u (X t ω) - u (X 0 ω) =
      (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (EuclideanSpace.single i 1)) (A i) t ω) +
      (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (X s ω') (EuclideanSpace.single i 1) * σ i k s ω') t ω) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        ∂nnvolume := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hcont_G (i : Fin d) :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ u z (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp
      ((hu.fderiv_right (m := 1) le_rfl).continuous)
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  have hcongr (i k : Fin d) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (e i) * σ i k s ω') ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (e i) * σ i k s ω') := by
    have hpred_r : IsStronglyPredictable ℱ (fun s ω' ↦ fderiv ℝ u (X s ω') (e i) * σ i k s ω') := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((hcont_G i).stronglyMeasurable.comp_measurable hX_pred.measurable).mul
        (hσ i k).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcB k)
      (locallyBrownianIntegrable_fderiv_comp_mul hu hX_ad hX_cont (hσ i k) i) hpred_r
      fun _ ↦ hX_cont.mono fun _ hc ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hc s]
  filter_upwards [ito_formula_semimartingale hB hcB hu hX_ad hX_cont hA_cont hA_bv hσ hX,
    ae_all_iff.mpr fun p : Fin d × Fin d ↦ hcongr p.1 p.2] with ω hito heq t ht
  rw [hito t ht]
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq (i, k) t

/-- Global all-time $d$-dimensional $C^2$ Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`) for continuous
Brownian semimartingales with locally bounded-variation finite-variation components `A i`. -/
theorem ito_formula_semimartingale_all_time {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    {A : Fin d → ℝ≥0 → Ω → ℝ}
    (hA_cont : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous (fun s ↦ A i s ω))
    (hA_bv : ∀ i : Fin d, ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun s ↦ A i s ω) univ)
    {σ : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k : Fin d, LocallyBrownianIntegrable ℱ P (σ i k))
    (hX : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ∀ i : Fin d,
      X s ω i = X 0 ω i + A i s ω + multiLocalItoIntegral hB (σ i) s ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, u (X t ω) - u (X 0 ω) =
      (∑ i : Fin d, stieltjesProcessIntegral
        (fun s ω' ↦ fderiv ℝ u (X s ω') (EuclideanSpace.single i 1)) (A i) t ω) +
      (∑ i : Fin d, multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ u (predictableLeftSample X s ω') (EuclideanSpace.single i 1) *
          σ i k s ω') t ω) +
      (1 / 2 : ℝ) * ∫ s in Ioc 0 t,
        (∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, σ i k s ω * σ j k s ω) *
          fderiv ℝ (fderiv ℝ u) (X s ω) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        ∂nnvolume := by
  have hN (N : ℕ) := ito_formula_semimartingale (T := (N : ℝ≥0)) hB hcB hu hX_ad hX_cont
    hA_cont (fun i ↦ (hA_bv i).mono fun _ h ↦ by simpa using h (0 : ℝ≥0) (N : ℝ≥0) trivial trivial)
    hσ (hX.mono fun _ h s _ ↦ h s)
  filter_upwards [ae_all_iff.mpr hN] with ω hω t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hω N t (NNReal.coe_le_coe.mp hle)

end SemimartingaleItoFormula

end Papers.arxiv_2311_09456

end
