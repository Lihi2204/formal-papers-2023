module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris Mordukhovich, Vo
   Thanh Phat, Dat Ba Tran, "Inexact proximal methods for weakly convex functions",
   arXiv:2307.15596, https://arxiv.org/abs/2307.15596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15596/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2307_15596.ContinuousFramework
import Papers.arxiv_2307_15596.IPGMGlobalKL
import Papers.arxiv_2307_15596.InexactPGM
import Papers.arxiv_2307_15596.InexactPPM
import Papers.arxiv_2307_15596.Preliminaries
import Papers.arxiv_2307_15596.SurrogateKL
import TauCeti.Analysis.Calculus.Gradient

/-!
# 2D Non-Vacuity Witnesses for Inexact Proximal Methods

Non-vacuity witnesses for `InexactPPM` (`Theorem 3.11`, `Theorem 3.12`) and `InexactPGM`
(`Theorem 3.17`, `Theorem 3.22`, `Remark 3.23`) on `EuclideanSpace ℝ (Fin 2)` under standard Lean
axioms.

## Main declarations

- `exists_nontrivial_inexactPPM_2d`: 2D weakly convex non-convex witness instantiating
  `InexactPPM`, `convergence_ppm`, `convergence_kl_ppm`, and `convergence_kl_ppm_rates`.
- `exists_nontrivial_inexactPGM_2d`: 2D analytic + semialgebraic non-convex witness instantiating
  `InexactPGM`, `stationarity_of_pgm`, `remark_kl_surrogate_analytic_semialgebraic`,
  `convergence_rate_ipgm`, and `convergence_rate_ipgm_rates`.
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

private lemma eucl2_norm_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma eucl2_sub_norm_sq (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    ‖x - !₂[a, b]‖ ^ 2 = (x 0 - a) ^ 2 + (x 1 - b) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma eucl2_sub_norm_sq' (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

private lemma eucl2_norm_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma eucl2_norm_zero_snd (v : ℝ) : ‖(!₂[0, v] : EuclideanSpace ℝ (Fin 2))‖ = |v| := by
  rw [eucl2_norm_pair]; simp [Real.sqrt_sq_eq_abs]

private lemma eucl2_norm_diag (v : ℝ) :
    ‖(!₂[v, v] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 * |v| := by
  rw [eucl2_norm_pair, ← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

private lemma klPowerFun_half_deriv {M t : ℝ} (ht : 0 < t) :
    deriv (klPowerFun M (1 / 2)) t = (M / 2) * t ^ (-(1 / 2 : ℝ)) := by
  have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - (1 / 2 : ℝ))
    (Or.inl ht.ne')).const_mul M
  rw [show M * ((1 - (1 / 2 : ℝ)) * t ^ (1 - (1 / 2 : ℝ) - 1)) =
      (M / 2) * t ^ (-(1 / 2 : ℝ)) by norm_num; ring] at h1
  rw [klPowerFun_def]; exact h1.deriv

private lemma infinite_compl_nullIter_of {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : E → E} (S : InexactZeroScheme G)
    (hnull : (nullIterSet S.x).Infinite)
    (hcontra : ∀ M : ℕ, (∀ k ≥ M, k ∈ nullIterSet S.x) → (∀ m : ℕ, S.x (M + m) = S.x M) →
      Tendsto (fun k ↦ S.r k + S.eps k) atTop (𝓝 0) → False) :
    (nullIterSet S.x)ᶜ.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let M : ℕ := if hne : hfin.toFinset.Nonempty then hfin.toFinset.max' hne + 1 else 0
  have hall : ∀ k ≥ M, k ∈ nullIterSet S.x := fun k hk ↦ by_contra fun hno ↦ by
    have hm := hfin.mem_toFinset.2 hno; have hle := Finset.le_max' hfin.toFinset k hm
    dsimp only [M] at hk; split_ifs at hk with hne <;> [omega; exact hne ⟨k, hm⟩]
  have hconst : ∀ m : ℕ, S.x (M + m) = S.x M := fun m ↦ Nat.rec rfl (fun k ih ↦ by
    rw [Nat.add_succ, Nat.succ_eq_add_one,
      mem_nullIterSet_iff.1 (hall _ (Nat.le_add_right M k)), ih]) m
  exact hcontra M hall hconst (by
    simpa only [add_zero] using (S.tendsto_r_zero_iff_infinite_nullIter.2 hnull).add
      (S.tendsto_eps_zero_iff_infinite_nullIter.2 hnull))

/-! ### 1. 2D Non-Vacuity Witness for IPPM -/

section IPPMWitness

private noncomputable def ippmPhi (t : ℝ) : ℝ := t ^ 2 / 2 + 1 / (2 * (1 + t ^ 2))

private lemma ippmPhi_deriv1 (t : ℝ) : HasDerivAt ippmPhi (t - t / (1 + t ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    simpa [mul_comm] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
  have ha : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s ^ 2)) (4 * t) t :=
    (((hasDerivAt_pow 2 t).const_add 1).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact (h1.add ((hasDerivAt_const t (1 : ℝ)).fun_div ha (by positivity))).congr_deriv
    (by field_simp [show 1 + t ^ 2 ≠ 0 by positivity]; ring)

private lemma ippmPhi_deriv2 (t : ℝ) :
    HasDerivAt (deriv ippmPhi) (1 + (3 * t ^ 2 - 1) / (1 + t ^ 2) ^ 3) t := by
  rw [show deriv ippmPhi = fun s : ℝ ↦ s - s / (1 + s ^ 2) ^ 2 from
    funext fun s ↦ (ippmPhi_deriv1 s).deriv]
  have hd : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t :=
    (((hasDerivAt_pow 2 t).const_add 1).pow 2).congr_deriv (by ring)
  refine ((hasDerivAt_id t).sub ((hasDerivAt_id t).fun_div hd (by positivity))).congr_deriv ?_
  simp only [id_eq]; field_simp [show 1 + t ^ 2 ≠ 0 by positivity]; ring

private lemma ippmPhi_convexOn : ConvexOn ℝ Set.univ ippmPhi := by
  refine convexOn_univ_of_deriv2_nonneg (fun t ↦ (ippmPhi_deriv1 t).differentiableAt)
    (fun t ↦ (ippmPhi_deriv2 t).differentiableAt) fun t ↦ ?_
  change 0 ≤ deriv (deriv ippmPhi) t; rw [(ippmPhi_deriv2 t).deriv]
  have hp : 0 < (1 + t ^ 2) ^ 3 := by positivity
  rw [show (1 : ℝ) + (3 * t ^ 2 - 1) / (1 + t ^ 2) ^ 3 =
      ((1 + t ^ 2) ^ 3 + (3 * t ^ 2 - 1)) / (1 + t ^ 2) ^ 3 by field_simp [hp.ne']]
  exact div_nonneg (by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]) hp.le

private noncomputable def ippmWitnessG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((x 0) ^ 2 / 4 + 1 / (2 * (1 + (x 0) ^ 2)) + (x 1) ^ 2 / 4 : ℝ) : EReal)

private lemma ippmWitnessG_isWeaklyConvex : IsWeaklyConvex (1 / 2) ippmWitnessG := by
  rw [isWeaklyConvex_iff]
  refine ⟨by norm_num, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
    have hc := fun i : Fin 2 ↦ PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) i
    exact (((hc 0 |>.pow 2).div_const 4).add (continuous_const.div (continuous_const.mul
      (continuous_const.add ((hc 0).pow 2))) fun x ↦ by dsimp; positivity)).add
      (((hc 1).pow 2).div_const 4)
  · change VariationalAnalysis.IsStronglyConvexWith (-(1 / 2)) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (((x 0) ^ 2 / 4 + 1 / (2 * (1 + (x 0) ^ 2)) + (x 1) ^ 2 / 4 : ℝ) : EReal))
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((x 0) ^ 2 / 4 + 1 / (2 * (1 + (x 0) ^ 2)) + (x 1) ^ 2 / 4) -
          (-(1 / 2 : ℝ)) / 2 * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ippmPhi (x 0) + (x 1) ^ 2 / 2 := by
      ext x; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [ippmPhi]; ring
    have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / 2) := by
      simpa [div_eq_inv_mul] using
        (Even.convexOn_pow (𝕜 := ℝ) (n := 2) ⟨1, rfl⟩).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hfun]; exact (ippmPhi_convexOn.comp_linearMap (EuclideanSpace.projₗ (0 : Fin 2))).add
      (hsq.comp_linearMap (EuclideanSpace.projₗ (1 : Fin 2)))

private lemma ippmWitnessG_not_convex :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ippmWitnessG p.1 ≤ (p.2 : EReal)} := by
  intro hconv
  have hp : ∀ s : ℝ, s ^ 2 = 1 / 4 → (!₂[s, 0], (37 / 80 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | ippmWitnessG p.1 ≤ (p.2 : EReal)} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq, ippmWitnessG, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, EReal.coe_le_coe_iff]; rw [hs]; norm_num
  have hmid := hconv (hp (-1 / 2) (by norm_num)) (hp (1 / 2) (by norm_num))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hfst : ((1 / 2 : ℝ) • (!₂[-1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • !₂[1 / 2, 0]) = 0 := by ext i; fin_cases i <;> simp; ring
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst, ippmWitnessG,
    PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    mul_one, zero_add, EReal.coe_le_coe_iff] at hmid; norm_num at hmid

private lemma ippm_prox_coord1 (z : EuclideanSpace ℝ (Fin 2)) :
    (proxOp ippmWitnessG (1 / 2) z) 1 = (4 / 5) * z 1 := by
  have hp_mem := proxOp_mem_highOrderProxOp_of_weaklyConvex ippmWitnessG_isWeaklyConvex
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1) z
  set p := proxOp ippmWitnessG (1 / 2) z
  have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp_mem
    (Set.mem_univ (!₂[p 0, (4 / 5) * z 1] : EuclideanSpace ℝ (Fin 2)))
  simp only [Set.mem_ofPred_eq, VariationalAnalysis.highOrderProxObj_apply, ippmWitnessG,
    Real.rpow_two, ← EReal.coe_add, EReal.coe_le_coe_iff, eucl2_sub_norm_sq',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmin
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))

private lemma ippm_prox_0_v (v : ℝ) :
    proxOp ippmWitnessG (1 / 2) !₂[0, v] = !₂[0, (4 / 5) * v] := by
  have hp_mem := proxOp_mem_highOrderProxOp_of_weaklyConvex ippmWitnessG_isWeaklyConvex
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1) !₂[0, v]
  set p := proxOp ippmWitnessG (1 / 2) !₂[0, v]
  have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp_mem
    (Set.mem_univ (!₂[0, p 1] : EuclideanSpace ℝ (Fin 2)))
  simp only [Set.mem_ofPred_eq, VariationalAnalysis.highOrderProxObj_apply, ippmWitnessG,
    Real.rpow_two, ← EReal.coe_add, EReal.coe_le_coe_iff, eucl2_sub_norm_sq',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmin
  have hid : (p 0 ^ 2 / 4 + 1 / (2 * (1 + p 0 ^ 2)) + p 1 ^ 2 / 4 + ((0 - p 0) ^ 2 +
      (v - p 1) ^ 2) / (2 * (1 / 2))) - (0 ^ 2 / 4 + 1 / (2 * (1 + 0 ^ 2)) + p 1 ^ 2 / 4 +
      ((0 - 0) ^ 2 + (v - p 1) ^ 2) / (2 * (1 / 2))) = (p 0) ^ 2 / 2 + ((p 0) ^ 2 *
      (1 + 3 * (p 0) ^ 2)) / (4 * (1 + (p 0) ^ 2)) := by
    field_simp [show 1 + (p 0) ^ 2 ≠ 0 by positivity]; ring
  have hp0 : p 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (by
    linarith [show 0 ≤ (p 0) ^ 2 * (1 + 3 * (p 0) ^ 2) / (4 * (1 + (p 0) ^ 2)) by positivity])
    (sq_nonneg _))
  ext i; fin_cases i <;> [exact hp0; exact (ippm_prox_coord1 !₂[0, v]).trans (by simp)]

private lemma ippm_prox_zero : proxOp ippmWitnessG (1 / 2) 0 = 0 := by
  rw [show (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] from by ext i; fin_cases i <;> simp,
    ippm_prox_0_v, mul_zero]

private lemma ippm_moreauEnv_le_on_strip {z : EuclideanSpace ℝ (Fin 2)} (hz0 : |z 0| ≤ 1) :
    (VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2) z).toReal ≤
      1 / 2 + (z 1) ^ 2 / 5 := by
  have htr := EReal.toReal_le_toReal
    (VariationalAnalysis.highOrderMoreauEnv_le ippmWitnessG 2 (1 / 2) z !₂[z 0, (4 / 5) * z 1])
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex ippmWitnessG_isWeaklyConvex
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1) z)
    (by rw [VariationalAnalysis.highOrderProxObj_apply, ippmWitnessG]; exact EReal.coe_ne_top _)
  rw [VariationalAnalysis.highOrderProxObj_apply, ippmWitnessG, Real.rpow_two, ← EReal.coe_add,
    EReal.toReal_coe, eucl2_sub_norm_sq] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htr
  have h0_bound : (z 0) ^ 2 / 4 + 1 / (2 * (1 + (z 0) ^ 2)) ≤ 1 / 2 := by
    rw [← sub_nonneg, show 1 / 2 - ((z 0) ^ 2 / 4 + 1 / (2 * (1 + (z 0) ^ 2))) = (z 0) ^ 2 *
        (1 - (z 0) ^ 2) / (4 * (1 + (z 0) ^ 2)) by
      field_simp [show 1 + (z 0) ^ 2 ≠ 0 by positivity]; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg _)
      (sub_nonneg.2 ((sq_le_one_iff_abs_le_one (z 0)).2 hz0))) (by positivity)
  linarith

private lemma ippm_moreauEnv_at_zero :
    (VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2) 0).toReal = 1 / 2 := by
  have hp_mem := proxOp_mem_highOrderProxOp_of_weaklyConvex ippmWitnessG_isWeaklyConvex
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1) 0
  rw [ippm_prox_zero] at hp_mem
  rw [VariationalAnalysis.toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hp_mem,
    ippmWitnessG, EReal.toReal_coe]; simp

private lemma ippm_moreauEnv_kl :
    HasDesingularizedKLAt (VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2)) 0
      (klPowerFun (Real.sqrt 5) (1 / 2)) := by
  let e : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2) z).toReal
  have he_coe : VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2) = fun z ↦
      (e z : EReal) := funext fun z ↦ (EReal.coe_toReal
    (highOrderMoreauEnv_ne_top_of_weaklyConvex ippmWitnessG_isWeaklyConvex z)
    (highOrderMoreauEnv_ne_bot_of_weaklyConvex ippmWitnessG_isWeaklyConvex
      (by norm_num) (by norm_num) z)).symm
  have he_cd : ContDiff ℝ 1 e := contDiff_one_moreauEnv_of_weaklyConvex
    ippmWitnessG_isWeaklyConvex (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hgrad : ∀ x, gradient e x = (2 : ℝ) • (x - proxOp ippmWitnessG (1 / 2) x) := fun x ↦ by
    rw [gradient_moreauEnv_of_weaklyConvex ippmWitnessG_isWeaklyConvex
      (by norm_num) (by norm_num) x, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
      (VariationalAnalysis.highOrderMoreauEnv ippmWitnessG 2 (1 / 2)) 0 := by
    rw [he_coe, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        he_cd.contDiffAt, (he_cd.differentiable one_ne_zero 0).hasGradientAt.hasFDerivAt.fderiv,
      hgrad 0, ippm_prox_zero, sub_self, smul_zero, map_zero, Set.mem_singleton_iff]
  rw [hasDesingularizedKLAt_iff]
  refine ⟨⟨0, h0_sub⟩, ⊤, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
    isKLDesingularizer_klPowerFun (Real.sqrt_pos.2 (by norm_num)) (by norm_num) (by simp),
    fun x hx _ _ hlt _ ξ hξ ↦ ?_⟩
  rw [he_coe, VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt he_cd.contDiffAt,
    Set.mem_singleton_iff] at hξ
  subst hξ; rw [← TauCeti.norm_gradient_eq_norm_fderiv]
  have he0 : e 0 = 1 / 2 := ippm_moreauEnv_at_zero
  change e 0 < e x at hlt; rw [he0] at hlt
  change 1 ≤ deriv (klPowerFun (Real.sqrt 5) (1 / 2)) (e x - e 0) * ‖gradient e x‖; rw [he0]
  have hpos : 0 < e x - 1 / 2 := sub_pos.2 hlt
  have hx0 : |x 0| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (x 1)]
    exact (sq_le_one_iff_abs_le_one (x 0)).1 (hsq.trans (by nlinarith [norm_nonneg x]))
  have he_le : e x - 1 / 2 ≤ (x 1) ^ 2 / 5 := by linarith [ippm_moreauEnv_le_on_strip hx0]
  have hx1_ne : x 1 ≠ 0 := fun hz ↦ by rw [hz, zero_pow two_ne_zero, zero_div] at he_le; linarith
  have hgrad_lb : (2 / 5 : ℝ) * |x 1| ≤ ‖gradient e x‖ := by
    rw [hgrad x, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsq : (x 1 - (proxOp ippmWitnessG (1 / 2) x) 1) ^ 2 ≤
        ‖x - proxOp ippmWitnessG (1 / 2) x‖ ^ 2 := by
      rw [eucl2_sub_norm_sq']; linarith [sq_nonneg (x 0 - (proxOp ippmWitnessG (1 / 2) x) 0)]
    have ⟨hneg, hcoord⟩ := abs_le_of_sq_le_sq' hsq (norm_nonneg _)
    rw [ippm_prox_coord1 x, show x 1 - (4 / 5) * x 1 = (1 / 5) * x 1 by ring] at hcoord hneg
    have hle : (1 / 5 : ℝ) * |x 1| ≤ ‖x - proxOp ippmWitnessG (1 / 2) x‖ := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), ← abs_mul]; exact abs_le.2 ⟨hneg, hcoord⟩
    linarith
  have hrpow_ge : Real.sqrt 5 / |x 1| ≤ (e x - 1 / 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (e x - 1 / 2) ≤ |x 1| / Real.sqrt 5 := (Real.sqrt_le_sqrt he_le).trans_eq
      (by rw [Real.sqrt_div (sq_nonneg _) 5, Real.sqrt_sq_eq_abs])
    have hinv := (one_div_le_one_div (div_pos (abs_pos.2 hx1_ne)
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5))) (Real.sqrt_pos.2 hpos)).2 hsq
    rwa [one_div_div, one_div] at hinv
  rw [klPowerFun_half_deriv hpos]
  exact (show 1 ≤ (Real.sqrt 5 / 2) * (Real.sqrt 5 / |x 1|) * ((2 / 5 : ℝ) * |x 1|) by
    field_simp [abs_ne_zero.2 hx1_ne]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]).trans (by gcongr)

private noncomputable def ippmRecStep (st : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if (2 / 5) * |st.1| ≤ st.2.2 + st.2.1 then (st.1, st.2.1 / 2, st.2.2 / 2)
  else (st.1 - (1 / 2) * (((2 / 5) * |st.1| - st.2.1) / ((2 / 5) * |st.1|)) * ((2 / 5) * st.1),
    st.2.1, st.2.2)

private noncomputable def ippmIterState (k : ℕ) : ℝ × ℝ × ℝ :=
  Nat.iterate ippmRecStep k (5, 1 / 2, 1 / 2)

private lemma ippmIterState_succ (k : ℕ) :
    ippmIterState (k + 1) = ippmRecStep (ippmIterState k) :=
  Function.iterate_succ_apply' ippmRecStep k (5, 1 / 2, 1 / 2)

private lemma ippm_alg {v e : ℝ} (hv : 0 < v) : v - (1 / 2) *
    (((2 / 5) * v - e) / ((2 / 5) * v)) * ((2 / 5) * v) = (4 / 5) * v + (1 / 2) * e := by
  field_simp [hv.ne']; ring

private lemma ippmIterState_pos (k : ℕ) :
    0 < (ippmIterState k).1 ∧ 0 < (ippmIterState k).2.1 ∧ 0 < (ippmIterState k).2.2 ∧
      (ippmIterState k).2.1 = (ippmIterState k).2.2 ∧ (ippmIterState k).1 ≤ 5 := by
  induction k with
  | zero => simp [ippmIterState]
  | succ k ih =>
    obtain ⟨hv, heps, hr, heq, hv5⟩ := ih
    rw [ippmIterState_succ]; dsimp only [ippmRecStep]; split_ifs with h
    · exact ⟨hv, half_pos heps, half_pos hr, by simp [heq], hv5⟩
    · push Not at h; rw [abs_of_pos hv] at h ⊢; rw [ippm_alg hv]
      exact ⟨by linarith, heps, hr, heq, by linarith⟩

private lemma ippmIterState_step_drop {k : ℕ}
    (hk : ¬ ((2 / 5) * |(ippmIterState k).1| ≤ (ippmIterState k).2.2 + (ippmIterState k).2.1)) :
    (ippmIterState (k + 1)).1 = (4 / 5) * (ippmIterState k).1 + (1 / 2) * (ippmIterState k).2.1 ∧
      (ippmIterState (k + 1)).1 ≤ (9 / 10) * (ippmIterState k).1 := by
  obtain ⟨hv, _, _, heq, _⟩ := ippmIterState_pos k
  rw [ippmIterState_succ]; dsimp only [ippmRecStep]; rw [ite_eq_right hk, abs_of_pos hv]
  rw [abs_of_pos hv] at hk; push Not at hk; dsimp only; rw [ippm_alg hv]; exact ⟨rfl, by linarith⟩

private lemma ippm_gSeq_eq (k : ℕ) :
    ((1 / 2 : ℝ)⁻¹ • (!₂[0, (ippmIterState k).1] -
        proxOp ippmWitnessG (1 / 2) !₂[0, (ippmIterState k).1])) =
      !₂[0, (2 / 5) * (ippmIterState k).1] := by
  rw [ippm_prox_0_v]; ext i; fin_cases i <;> [simp; (dsimp; ring)]

private lemma ippm_gSeq_norm (k : ℕ) :
    ‖!₂[0, (2 / 5) * (ippmIterState k).1]‖ = (2 / 5) * |(ippmIterState k).1| := by
  rw [eucl2_norm_zero_snd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]

private noncomputable def ippmWitnessA : InexactPPM ippmWitnessG (1 / 2) :=
  { x := fun k ↦ !₂[0, (ippmIterState k).1]
    p := fun k ↦ proxOp ippmWitnessG (1 / 2) !₂[0, (ippmIterState k).1]
    gSeq := fun k ↦ (1 / 2 : ℝ)⁻¹ • (!₂[0, (ippmIterState k).1] -
      proxOp ippmWitnessG (1 / 2) !₂[0, (ippmIterState k).1])
    d := fun k ↦ let gk := (1 / 2 : ℝ)⁻¹ • (!₂[0, (ippmIterState k).1] -
        proxOp ippmWitnessG (1 / 2) !₂[0, (ippmIterState k).1])
      if ‖gk‖ ≤ (ippmIterState k).2.2 + (ippmIterState k).2.1 then 0
      else -((‖gk‖ - (ippmIterState k).2.1) / ‖gk‖) • gk
    eps := fun k ↦ (ippmIterState k).2.1, r := fun k ↦ (ippmIterState k).2.2, t := fun _ ↦ 1 / 2
    lam := 1 / 2, tau₁ := 1 / 2, tau₂ := 1 / 2, mu := 1 / 2, theta := 1 / 2
    lam_pos := by norm_num, rho_mul_lam_lt := by norm_num, tau₁_pos := by norm_num
    tau₁_le_tau₂ := by norm_num, tau₂_lt := by norm_num, mu_mem := by norm_num
    theta_mem := by norm_num, eps_pos := by simp [ippmIterState], r_pos := by simp [ippmIterState]
    p_spec := fun k ↦ by
      simp only [sub_self, norm_zero]; exact mul_nonneg (by norm_num) (ippmIterState_pos k).2.1.le
    gSeq_eq := fun _ ↦ rfl, d_eq := fun _ ↦ rfl, t_mem := fun _ ↦ by simp
    r_succ := fun k ↦ by
      rw [ippm_gSeq_eq, ippm_gSeq_norm, ippmIterState_succ]; dsimp [ippmRecStep]
      split_ifs <;> ring
    eps_succ := fun k ↦ by
      rw [ippm_gSeq_eq, ippm_gSeq_norm, ippmIterState_succ]; dsimp [ippmRecStep]
      split_ifs <;> ring
    x_succ := fun k ↦ by
      change !₂[0, (ippmIterState (k + 1)).1] = _
      rw [ippm_gSeq_eq]; dsimp only; rw [ippm_gSeq_norm, ippmIterState_succ]; dsimp [ippmRecStep]
      split_ifs <;> [simp; (ext i; fin_cases i <;> [simp; (dsimp; ring)])] }

private lemma ippm_mem_nullIter_iff (k : ℕ) :
    k ∈ nullIterSet ippmWitnessA.x ↔
      (2 / 5) * |(ippmIterState k).1| ≤ (ippmIterState k).2.2 + (ippmIterState k).2.1 := by
  refine ⟨fun hk ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hv_eq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (mem_nullIterSet_iff.1 hk)
    change (ippmIterState (k + 1)).1 = (ippmIterState k).1 at hv_eq
    rw [(ippmIterState_step_drop hlt).1] at hv_eq
    obtain ⟨hv, _, _, heq, _⟩ := ippmIterState_pos k
    rw [abs_of_pos hv] at hlt; push Not at hlt; linarith
  · rw [mem_nullIterSet_iff]; change !₂[0, (ippmIterState (k + 1)).1] = !₂[0, (ippmIterState k).1]
    rw [ippmIterState_succ]; dsimp only [ippmRecStep]; rw [ite_eq_left hle]

private lemma ippmWitnessA_null_inf : (nullIterSet ippmWitnessA.x).Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let S := ippmWitnessA.toInexactZeroScheme ippmWitnessG_isWeaklyConvex
  have hSx : S.x = ippmWitnessA.x := InexactPPM.toInexactZeroScheme_x _ _
  obtain ⟨N, hN⟩ := S.bounds_of_finite_nullIter (by rwa [hSx])
  have hlt : ∀ m : ℕ, (ippmIterState (N + m)).1 ≤ (9 / 10 : ℝ) ^ m * (ippmIterState N).1 :=
    Nat.rec (by simp) fun m ih ↦ by
      have hk := (ippm_mem_nullIter_iff (N + m)).not.1
        (hSx ▸ (hN (N + m) (Nat.le_add_right N m)).1)
      rw [Nat.add_succ, Nat.succ_eq_add_one, pow_succ', mul_assoc]
      exact (ippmIterState_step_drop hk).2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hlim0 : Tendsto (fun m : ℕ ↦ (9 / 10 : ℝ) ^ m * (ippmIterState N).1) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1)).mul_const (ippmIterState N).1
  obtain ⟨m, hm⟩ :=
    eventually_atTop.1 (hlim0.eventually (Iio_mem_nhds (ippmIterState_pos N).2.2.1))
  have hnorm_g := (hN (N + m) (Nat.le_add_right N m)).2.2.2.1
  rw [InexactPPM.toInexactZeroScheme_r, InexactPPM.toInexactZeroScheme_eps,
    InexactPPM.toInexactZeroScheme_g] at hnorm_g
  change (ippmIterState N).2.2 + (ippmIterState N).2.1 < ‖ippmWitnessA.gSeq (N + m)‖ at hnorm_g
  have hgn : ‖ippmWitnessA.gSeq (N + m)‖ = (2 / 5) * (ippmIterState (N + m)).1 := by
    change ‖((1 / 2 : ℝ)⁻¹ • (!₂[0, (ippmIterState (N + m)).1] -
        proxOp ippmWitnessG (1 / 2) !₂[0, (ippmIterState (N + m)).1]))‖ = _
    rw [ippm_gSeq_eq, ippm_gSeq_norm, abs_of_pos (ippmIterState_pos (N + m)).1]
  linarith [hm m le_rfl, hlt m, (ippmIterState_pos (N + m)).1, (ippmIterState_pos N).2.1]

private lemma ippmWitnessA_nonnull_inf : (nullIterSet ippmWitnessA.x)ᶜ.Infinite := by
  let S := ippmWitnessA.toInexactZeroScheme ippmWitnessG_isWeaklyConvex
  have hSx : S.x = ippmWitnessA.x := InexactPPM.toInexactZeroScheme_x _ _
  rw [← hSx]
  refine infinite_compl_nullIter_of S (hSx ▸ ippmWitnessA_null_inf) fun M hall hconst hsum ↦ ?_
  rw [InexactPPM.toInexactZeroScheme_r, InexactPPM.toInexactZeroScheme_eps] at hsum
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsum.eventually
    (Iio_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 2 / 5) (ippmIterState_pos M).1)))
  let m := max K M - M
  have hnull := (ippm_mem_nullIter_iff (M + m)).1 (hSx ▸ hall (M + m) (Nat.le_add_right M m))
  have hvM : (ippmIterState (M + m)).1 = (ippmIterState M).1 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (hSx ▸ hconst m)
  rw [hvM, abs_of_pos (ippmIterState_pos M).1] at hnull; have hKm := hK (M + m) (by omega)
  change (ippmIterState (M + m)).2.2 + (ippmIterState (M + m)).2.1 < _ at hKm; linarith

theorem exists_nontrivial_inexactPPM_2d :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EReal) (A : InexactPPM g (1 / 2)),
      IsWeaklyConvex (1 / 2) g ∧
      ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      A.eps 0 ≤ A.r 0 ∧ A.theta ≤ A.mu ∧
      (nullIterSet A.x).Infinite ∧ (nullIterSet A.x)ᶜ.Infinite ∧
      ¬ Tendsto (fun k : ℕ ↦ ‖A.x k‖) atTop atTop ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.clusterSet A.x ∧
      Tendsto A.eps atTop (𝓝 0) ∧ Tendsto A.r atTop (𝓝 0) ∧
      Tendsto A.x atTop (𝓝 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.innerLimitingSubdiff g 0 ∧
      Optimization.ConvergesRLinearlyTo (nonNullSeq A.x) 0 := by
  have hnot_unbdd : ¬ Tendsto (fun k : ℕ ↦ ‖ippmWitnessA.x k‖) atTop atTop := by
    rw [tendsto_atTop_atTop]; push Not; refine ⟨6, fun K ↦ ⟨K, Nat.le_refl K, ?_⟩⟩
    change ‖(!₂[0, (ippmIterState K).1] : EuclideanSpace ℝ (Fin 2))‖ < 6
    rw [eucl2_norm_zero_snd, abs_of_pos (ippmIterState_pos K).1]
    linarith [(ippmIterState_pos K).2.2.2.2]
  have hcl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Optimization.clusterSet ippmWitnessA.x := by
    have hmono : Antitone (fun k : ℕ ↦ (ippmIterState k).1) := antitone_nat_of_succ_le fun k ↦ by
      by_cases hk : (2 / 5) * |(ippmIterState k).1| ≤
          (ippmIterState k).2.2 + (ippmIterState k).2.1
      · rw [ippmIterState_succ]; dsimp only [ippmRecStep]; rw [ite_eq_left hk]
      · exact (ippmIterState_step_drop hk).2.trans (by linarith [(ippmIterState_pos k).1])
    have hgeom : ∀ j : ℕ,
        (ippmIterState (nonNullIndex ippmWitnessA.x j)).1 ≤ (9 / 10 : ℝ) ^ j * 5 :=
      Nat.rec (by rw [pow_zero, one_mul]; exact (ippmIterState_pos _).2.2.2.2) fun j ih ↦ by
        rw [pow_succ', mul_assoc]
        have hk' := (ippm_mem_nullIter_iff _).not.1
          (nonNullIndex_notMem_nullIter ippmWitnessA_nonnull_inf j)
        exact (hmono (Nat.succ_le_of_lt (nonNullIndex_strictMono ippmWitnessA_nonnull_inf
          (Nat.lt_succ_self j)))).trans ((ippmIterState_step_drop hk').2.trans
            (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 9 / 10)))
    have hnonnull_lim : Tendsto (nonNullSeq ippmWitnessA.x) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (9 / 10 : ℝ) < 1)).mul_const 5)
      rw [sub_zero, nonNullSeq_apply]
      change ‖(!₂[0, (ippmIterState (nonNullIndex ippmWitnessA.x j)).1] :
        EuclideanSpace ℝ (Fin 2))‖ ≤ _
      rw [eucl2_norm_zero_snd, abs_of_pos (ippmIterState_pos _).1]; exact hgeom j
    rw [Optimization.clusterSet_eq_singleton_of_tendsto
      ((tendsto_iff_tendsto_nonNullSeq ippmWitnessA_nonnull_inf).2 hnonnull_lim)]
    exact Set.mem_singleton _
  have hppm := convergence_ppm ippmWitnessG_isWeaklyConvex ippmWitnessA hnot_unbdd
  have hkl := convergence_kl_ppm ippmWitnessG_isWeaklyConvex ippmWitnessA le_rfl hcl
    (hasKLPropertyAt_iff.2 ⟨klPowerFun (Real.sqrt 5) (1 / 2), ippm_moreauEnv_kl⟩)
  have hrates := convergence_kl_ppm_rates ippmWitnessG_isWeaklyConvex ippmWitnessA
    le_rfl hcl ippmWitnessA_nonnull_inf (Real.sqrt_pos.2 (by norm_num))
    (by norm_num) ippm_moreauEnv_kl
  exact ⟨ippmWitnessG, ippmWitnessA, ippmWitnessG_isWeaklyConvex, ippmWitnessG_not_convex,
    le_rfl, le_rfl, ippmWitnessA_null_inf, ippmWitnessA_nonnull_inf, hnot_unbdd, hcl,
    hppm.1.1, hppm.1.2, hkl.1, hkl.2, hrates.1 (by norm_num)⟩

end IPPMWitness

/-! ### 2. 2D Non-Vacuity Witness for IPGM -/

section IPGMWitness

private noncomputable def ipgmWitnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ‖x - !₂[2, 2]‖ ^ 2

private noncomputable def ipgmWitnessG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((|x 0| + |x 1|) / 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)

private lemma ipgmWitnessF_analyticAt (y : EuclideanSpace ℝ (Fin 2)) :
    AnalyticAt ℝ ipgmWitnessF y := by
  have hp (i : Fin 2) : AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) y :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticOnNhd Set.univ y trivial
  rw [show ipgmWitnessF = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * ((x 0 - 2) ^ 2 +
    (x 1 - 2) ^ 2) from funext fun x ↦ by dsimp [ipgmWitnessF]; rw [eucl2_sub_norm_sq]]
  exact analyticAt_const.mul
    ((((hp 0).sub analyticAt_const).pow 2).add (((hp 1).sub analyticAt_const).pow 2))

private lemma ipgmWitnessF_contDiff : ContDiff ℝ 2 ipgmWitnessF :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)

private lemma ipgmWitnessF_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ipgmWitnessF x = (1 / 2 : ℝ) • (x - !₂[2, 2]) := by
  refine (hasGradientAt_iff_hasFDerivAt.2 (((TauCeti.hasGradientAt_norm_sq_sub
    (!₂[2, 2] : EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt.const_mul (1 / 4 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_))).gradient
  change (1 / 4 : ℝ) * ⟪(2 : ℝ) • (x - !₂[2, 2]), v⟫_ℝ = ⟪(1 / 2 : ℝ) • (x - !₂[2, 2]), v⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_left]; ring

private lemma ipgmWitnessF_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad (1 / 2) ipgmWitnessF (gradient ipgmWitnessF) := by
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦
    ((ipgmWitnessF_contDiff.differentiable (by decide) x).hasGradientAt.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl), fun x y ↦ ?_⟩
  rw [ipgmWitnessF_gradient, ipgmWitnessF_gradient, ← smul_sub,
    show (x - !₂[2, 2]) - (y - !₂[2, 2]) = x - y by abel,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma ipgmWitnessF_desc : SatisfiesDescent ipgmWitnessF (1 / 2) :=
  SatisfiesDescent.of_hasLipschitzGrad (by norm_num) (ipgmWitnessF_contDiff.of_le one_le_two)
    ipgmWitnessF_hasLipschitzGrad

private lemma ipgmWitnessG_isWeaklyConvex : IsWeaklyConvex (1 / 4) ipgmWitnessG := by
  rw [isWeaklyConvex_iff]
  refine ⟨by norm_num, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
    have hc := fun i : Fin 2 ↦ PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) i
    exact (((hc 0).abs.add (hc 1).abs).div_const 2).sub
      (continuous_const.mul (continuous_norm.pow 2))
  · change VariationalAnalysis.IsStronglyConvexWith (-(1 / 4)) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (((|x 0| + |x 1|) / 2 - (1 / 8 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    have habs : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 2 : ℝ) * |t|) :=
      ((convexOn_norm convex_univ).congr fun t _ ↦ Real.norm_eq_abs t).smul (by norm_num)
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((|x 0| + |x 1|) / 2 -
        (1 / 8 : ℝ) * ‖x‖ ^ 2) - (-(1 / 4 : ℝ)) / 2 * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * |x 0| + (1 / 2 : ℝ) * |x 1| by
      ext x; ring]
    exact (habs.comp_linearMap (EuclideanSpace.projₗ (0 : Fin 2))).add
      (habs.comp_linearMap (EuclideanSpace.projₗ (1 : Fin 2)))

private lemma ipgmWitnessG_not_convex :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ipgmWitnessG p.1 ≤ (p.2 : EReal)} := by
  intro hconv
  have hp : ∀ s : ℝ, s = 0 ∨ s = 4 → (!₂[s, 0], (0 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | ipgmWitnessG p.1 ≤ (p.2 : EReal)} := fun s hs ↦ by
    simp only [Set.mem_ofPred_eq, ipgmWitnessG, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, EReal.coe_le_coe_iff]
    rcases hs with rfl | rfl <;> norm_num
  have hmid := hconv (hp 0 (Or.inl rfl)) (hp 4 (Or.inr rfl))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hfst : ((1 / 2 : ℝ) • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 / 2 : ℝ) • !₂[4, 0]) = !₂[2, 0] := by ext i; fin_cases i <;> simp; norm_num
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hfst, ipgmWitnessG,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, EReal.coe_le_coe_iff] at hmid; norm_num at hmid

private lemma ipgm_isSemialgebraicEReal_half_abs (i : Fin 2) :
    VariationalAnalysis.IsSemialgebraicEReal (fun x : Fin 2 → ℝ ↦ ((|x i| / 2 : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_⟩
  let P0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X i.castSucc
  let Ppos := MvPolynomial.C 2 * MvPolynomial.X (Fin.last 2) - P0
  let Pneg := MvPolynomial.C 2 * MvPolynomial.X (Fin.last 2) + P0
  convert ((TauCeti.isSemialgebraic_eval_nonneg P0).inter
      (TauCeti.isSemialgebraic_eval_eq_zero Ppos)).union
    ((TauCeti.isSemialgebraic_eval_neg P0).inter
      (TauCeti.isSemialgebraic_eval_eq_zero Pneg)) using 1
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, map_sub, map_add,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, P0, Ppos, Pneg, Fin.init,
    EReal.coe_eq_coe_iff]
  by_cases hi : 0 ≤ z i.castSucc
  · rw [abs_of_nonneg hi]; exact ⟨fun h ↦ Or.inl ⟨hi, by linarith⟩,
      fun h ↦ h.elim (fun a ↦ by linarith) (fun a ↦ absurd a.1 (not_lt_of_ge hi))⟩
  · have hneg := lt_of_not_ge hi; rw [abs_of_neg hneg]; exact ⟨fun h ↦ Or.inr ⟨hneg, by linarith⟩,
      fun h ↦ h.elim (fun a ↦ absurd a.1 (not_le_of_gt hneg)) (fun a ↦ by linarith)⟩

private lemma ipgmWitnessG_semialgebraic :
    VariationalAnalysis.IsSemialgebraicEReal
      (ipgmWitnessG ∘ (EuclideanSpace.equiv (Fin 2) ℝ).symm) := by
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (-(1 / 8 : ℝ)) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
  convert VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_add
      (ipgm_isSemialgebraicEReal_half_abs 0) (ipgm_isSemialgebraicEReal_half_abs 1))
    (VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P) using 1
  ext x; simp only [Function.comp_apply, ipgmWitnessG, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, P, map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  change (|x 0| + |x 1|) / 2 - 1 / 8 * (x 0 ^ 2 + x 1 ^ 2) = _; ring

private lemma ipgm_compositeProxOp_eq {u v : ℝ} (hu : -1 ≤ u) (hv : -1 ≤ v) :
    compositeProxOp ipgmWitnessF ipgmWitnessG 1 !₂[u, v] =
      !₂[(2 / 3) * u + 2 / 3, (2 / 3) * v + 2 / 3] := by
  have hz_eq : forwardStep ipgmWitnessF 1 !₂[u, v] = !₂[(u + 2) / 2, (v + 2) / 2] := by
    rw [forwardStep_apply, ipgmWitnessF_gradient]; ext i; fin_cases i <;> [dsimp; dsimp] <;> ring
  set z : EuclideanSpace ℝ (Fin 2) := !₂[(u + 2) / 2, (v + 2) / 2]
  let yStar : EuclideanSpace ℝ (Fin 2) := !₂[(2 / 3) * u + 2 / 3, (2 / 3) * v + 2 / 3]
  have hp_mem := proxOp_mem_highOrderProxOp_of_weaklyConvex ipgmWitnessG_isWeaklyConvex
    zero_lt_one (by norm_num : (1 / 4 : ℝ) * 1 < 1) z
  rw [compositeProxOp_apply, hz_eq]; set p := proxOp ipgmWitnessG 1 z
  have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hp_mem
    (Set.mem_univ yStar)
  simp only [Set.mem_ofPred_eq, VariationalAnalysis.highOrderProxObj_apply, ipgmWitnessG,
    Real.rpow_two, ← EReal.coe_add, EReal.coe_le_coe_iff, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, PiLp.sub_apply] at hmin
  have hyd : |yStar 0| + |yStar 1| = yStar 0 + yStar 1 := by
    rw [abs_of_nonneg (by dsimp [yStar]; linarith), abs_of_nonneg (by dsimp [yStar]; linarith)]
  have hid : ((|p 0| + |p 1|) / 2 - (1 / 8) * ((p 0) ^ 2 + (p 1) ^ 2) + ((z 0 - p 0) ^ 2 +
      (z 1 - p 1) ^ 2) / (2 * 1)) - ((|yStar 0| + |yStar 1|) / 2 - (1 / 8) * ((yStar 0) ^ 2 +
      (yStar 1) ^ 2) + ((z 0 - yStar 0) ^ 2 + (z 1 - yStar 1) ^ 2) / (2 * 1)) =
      (|p 0| - p 0) / 2 + (|p 1| - p 1) / 2 + (3 / 8) * (p 0 - yStar 0) ^ 2 +
      (3 / 8) * (p 1 - yStar 1) ^ 2 := by rw [hyd]; dsimp [z, yStar]; ring
  have hsq_sum : (3 / 8) * (p 0 - yStar 0) ^ 2 + (3 / 8) * (p 1 - yStar 1) ^ 2 ≤ 0 := by
    linarith [le_abs_self (p 0), le_abs_self (p 1)]
  have hp0 : p 0 = yStar 0 := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    (by linarith [sq_nonneg (p 1 - yStar 1)]) (sq_nonneg _)))
  have hp1 : p 1 = yStar 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
    (by linarith [sq_nonneg (p 0 - yStar 0)]) (sq_nonneg _)))
  ext i; fin_cases i <;> [exact hp0; exact hp1]

private noncomputable def ipgmRecStep (st : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if Real.sqrt 2 * ((st.1 - 2) / 3) ≤ st.2.2 + st.2.1 then (st.1, st.2.1 / 2, st.2.2 / 2)
  else ((2 / 3) * st.1 + 2 / 3, st.2.1, st.2.2)

private noncomputable def ipgmIterState (k : ℕ) : ℝ × ℝ × ℝ :=
  Nat.iterate ipgmRecStep k (4, 1 / 4, 1 / 4)

private lemma ipgmIterState_succ (k : ℕ) :
    ipgmIterState (k + 1) = ipgmRecStep (ipgmIterState k) :=
  Function.iterate_succ_apply' ipgmRecStep k (4, 1 / 4, 1 / 4)

private lemma ipgmIterState_inv (k : ℕ) :
    2 < (ipgmIterState k).1 ∧ (ipgmIterState k).1 ≤ 4 ∧ 0 < (ipgmIterState k).2.1 ∧
      0 < (ipgmIterState k).2.2 ∧ (ipgmIterState k).2.1 = (ipgmIterState k).2.2 := by
  induction k with
  | zero => simp [ipgmIterState]; norm_num
  | succ k ih =>
    obtain ⟨hv2, hv4, he, hr, heq⟩ := ih
    rw [ipgmIterState_succ]; dsimp only [ipgmRecStep]; split_ifs
    · exact ⟨hv2, hv4, half_pos he, half_pos hr, by simp [heq]⟩
    · change 2 < 2 / 3 * (ipgmIterState k).1 + 2 / 3 ∧ 2 / 3 * (ipgmIterState k).1 + 2 / 3 ≤ 4 ∧ _
      exact ⟨by linarith, by linarith, he, hr, heq⟩

private lemma ipgm_gSeq_norm (k : ℕ) :
    ‖(1 : ℝ)⁻¹ • ((!₂[(ipgmIterState k).1, (ipgmIterState k).1] : EuclideanSpace ℝ (Fin 2)) -
        compositeProxOp ipgmWitnessF ipgmWitnessG 1
          !₂[(ipgmIterState k).1, (ipgmIterState k).1])‖ =
      Real.sqrt 2 * (((ipgmIterState k).1 - 2) / 3) := by
  have hv2 := (ipgmIterState_inv k).1; rw [ipgm_compositeProxOp_eq (by linarith) (by linarith)]
  have hvec : (1 : ℝ)⁻¹ • ((!₂[(ipgmIterState k).1, (ipgmIterState k).1] :
        EuclideanSpace ℝ (Fin 2)) - !₂[(2 / 3) * (ipgmIterState k).1 + 2 / 3,
      (2 / 3) * (ipgmIterState k).1 + 2 / 3]) =
      !₂[((ipgmIterState k).1 - 2) / 3, ((ipgmIterState k).1 - 2) / 3] := by
    ext i; fin_cases i <;> [dsimp; dsimp] <;> ring
  rw [hvec, eucl2_norm_diag, abs_of_pos (by linarith)]

private noncomputable def ipgmWitnessA : InexactPGM ipgmWitnessF ipgmWitnessG (1 / 2) (1 / 4) :=
  { x := fun k ↦ !₂[(ipgmIterState k).1, (ipgmIterState k).1]
    p := fun k ↦ compositeProxOp ipgmWitnessF ipgmWitnessG 1
      !₂[(ipgmIterState k).1, (ipgmIterState k).1]
    gSeq := fun k ↦ (1 : ℝ)⁻¹ • ((!₂[(ipgmIterState k).1, (ipgmIterState k).1] :
      EuclideanSpace ℝ (Fin 2)) -
      compositeProxOp ipgmWitnessF ipgmWitnessG 1 !₂[(ipgmIterState k).1, (ipgmIterState k).1])
    eps := fun k ↦ (ipgmIterState k).2.1, r := fun k ↦ (ipgmIterState k).2.2
    rho := fun k ↦ ipgmConst (1 / 2) (1 / 4) 1 * (ipgmIterState k).2.1 ^ 2
    lam := 1, mu := 1 / 2, theta := 1 / 2, lam_pos := one_pos, step_lt := by norm_num
    eps_pos := by simp [ipgmIterState], r_pos := by simp [ipgmIterState]
    mu_mem := by norm_num, theta_mem := by norm_num, gSeq_eq := fun _ ↦ rfl
    rho_nonneg := fun _ ↦
      mul_nonneg (ipgmConst_pos one_pos (by norm_num) (by norm_num)).le (sq_nonneg _)
    p_spec := fun k ↦ by
      have hp := proxOp_mem_highOrderProxOp_of_weaklyConvex ipgmWitnessG_isWeaklyConvex
        one_pos (by norm_num : (1 / 4 : ℝ) * 1 < 1)
        (forwardStep ipgmWitnessF 1 !₂[(ipgmIterState k).1, (ipgmIterState k).1])
      rw [compositeProxOp_apply, hp.2.2]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (le_min (by positivity)
        (mul_nonneg (ipgmConst_pos one_pos (by norm_num) (by norm_num)).le (sq_nonneg _))))
    r_succ := fun k ↦ by
      rw [ipgm_gSeq_norm, ipgmIterState_succ]; dsimp [ipgmRecStep]; split_ifs <;> ring
    eps_succ := fun k ↦ by
      rw [ipgm_gSeq_norm, ipgmIterState_succ]; dsimp [ipgmRecStep]; split_ifs <;> ring
    x_succ := fun k ↦ by
      change !₂[(ipgmIterState (k + 1)).1, (ipgmIterState (k + 1)).1] = _
      rw [ipgm_gSeq_norm, ipgmIterState_succ]; dsimp only [ipgmRecStep]
      split_ifs <;> [rfl; rw [ipgm_compositeProxOp_eq (by linarith [(ipgmIterState_inv k).1])
        (by linarith [(ipgmIterState_inv k).1])]] }

private lemma ipgm_mem_nullIter_iff (k : ℕ) :
    k ∈ nullIterSet ipgmWitnessA.x ↔ Real.sqrt 2 * (((ipgmIterState k).1 - 2) / 3) ≤
      (ipgmIterState k).2.2 + (ipgmIterState k).2.1 := by
  refine ⟨fun hk ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hv_eq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (mem_nullIterSet_iff.1 hk)
    change (ipgmIterState (k + 1)).1 = (ipgmIterState k).1 at hv_eq
    rw [ipgmIterState_succ] at hv_eq; dsimp only [ipgmRecStep] at hv_eq
    rw [ite_eq_right hlt] at hv_eq; linarith [(ipgmIterState_inv k).1]
  · rw [mem_nullIterSet_iff]; change !₂[(ipgmIterState (k + 1)).1, (ipgmIterState (k + 1)).1] =
      !₂[(ipgmIterState k).1, (ipgmIterState k).1]
    rw [ipgmIterState_succ]; dsimp only [ipgmRecStep]; rw [ite_eq_left hle]

private lemma ipgmWitnessA_null_inf : (nullIterSet ipgmWitnessA.x).Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  let S := ipgmWitnessA.toInexactZeroScheme ipgmWitnessF_desc ipgmWitnessG_isWeaklyConvex
  have hSx : S.x = ipgmWitnessA.x := InexactPGM.toInexactZeroScheme_x _ _ _
  obtain ⟨N, hN⟩ := S.bounds_of_finite_nullIter (by rwa [hSx])
  have hlt : ∀ m : ℕ, (ipgmIterState (N + m)).1 - 2 ≤
      (2 / 3 : ℝ) ^ m * ((ipgmIterState N).1 - 2) := Nat.rec (by simp) fun m ih ↦ by
    have hk := (ipgm_mem_nullIter_iff (N + m)).not.1 (hSx ▸ (hN (N + m) (Nat.le_add_right N m)).1)
    rw [Nat.add_succ, Nat.succ_eq_add_one, ipgmIterState_succ]; dsimp only [ipgmRecStep]
    rw [ite_eq_right hk, pow_succ', mul_assoc]
    linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hlim0 : Tendsto (fun m : ℕ ↦
      Real.sqrt 2 * (((2 / 3 : ℝ) ^ m * ((ipgmIterState N).1 - 2)) / 3)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    simpa using ((hpow.mul_const ((ipgmIterState N).1 - 2)).div_const 3).const_mul (Real.sqrt 2)
  obtain ⟨m, hm⟩ :=
    eventually_atTop.1 (hlim0.eventually (Iio_mem_nhds (ipgmIterState_inv N).2.2.2.1))
  have hnorm := (hN (N + m) (Nat.le_add_right N m)).2.2.2.1
  rw [InexactPGM.toInexactZeroScheme_r, InexactPGM.toInexactZeroScheme_eps,
    InexactPGM.toInexactZeroScheme_g] at hnorm
  change (ipgmIterState N).2.2 + (ipgmIterState N).2.1 < ‖ipgmWitnessA.gSeq (N + m)‖ at hnorm
  have hgn := ipgm_gSeq_norm (N + m); change ‖ipgmWitnessA.gSeq (N + m)‖ = _ at hgn
  linarith [hm m le_rfl, (ipgmIterState_inv N).2.2.1, mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hlt m) (by norm_num : (0 : ℝ) ≤ 3)) (Real.sqrt_nonneg 2)]

private lemma ipgmWitnessA_nonnull_inf : (nullIterSet ipgmWitnessA.x)ᶜ.Infinite := by
  let S := ipgmWitnessA.toInexactZeroScheme ipgmWitnessF_desc ipgmWitnessG_isWeaklyConvex
  have hSx : S.x = ipgmWitnessA.x := InexactPGM.toInexactZeroScheme_x _ _ _
  rw [← hSx]
  refine infinite_compl_nullIter_of S (hSx ▸ ipgmWitnessA_null_inf) fun M hall hconst hsum ↦ ?_
  rw [InexactPGM.toInexactZeroScheme_r, InexactPGM.toInexactZeroScheme_eps] at hsum
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsum.eventually (Iio_mem_nhds (mul_pos
    (Real.sqrt_pos.2 two_pos) (div_pos (sub_pos.2 (ipgmIterState_inv M).1)
      (by norm_num : (0 : ℝ) < 3)))))
  let m := max K M - M
  have hnull := (ipgm_mem_nullIter_iff (M + m)).1 (hSx ▸ hall (M + m) (Nat.le_add_right M m))
  have hvM : (ipgmIterState (M + m)).1 = (ipgmIterState M).1 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hSx ▸ hconst m)
  rw [hvM] at hnull; have hKm := hK (M + m) (by omega)
  change (ipgmIterState (M + m)).2.2 + (ipgmIterState (M + m)).2.1 < _ at hKm; linarith

private lemma ipgm_kl_upgrade_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {p : E} {M : ℝ} (hM : 0 < M)
    (hkl : HasDesingularizedKLAt φ p (klPowerFun M 0)) :
    HasDesingularizedKLAt φ p (klPowerFun (2 * M) (1 / 2)) := by
  obtain ⟨hne, η, U, hU, hKL, hineq⟩ := hasDesingularizedKLAt_iff.1 hkl
  refine hasDesingularizedKLAt_iff.2 ⟨hne, min η 1, U, hU, isKLDesingularizer_klPowerFun
    (by linarith) (by norm_num) (lt_min (isKLDesingularizer_iff.1 hKL).1 zero_lt_one),
    fun x hx hbot htop hlt hη x_ξ hx_ξ ↦ ?_⟩
  have h1 := hineq x hx hbot htop hlt (lt_of_lt_of_le hη (min_le_left _ _)) x_ξ hx_ξ
  set t : ℝ := (φ x).toReal - (φ p).toReal; have ht_pos : 0 < t := sub_pos.2 hlt
  have ht_lt1 : t < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1
    (lt_of_lt_of_le hη (by simp only [ENNReal.ofReal_one]; exact min_le_right η 1))
  have hd0 : deriv (klPowerFun M 0) t = M := by
    rw [show klPowerFun M 0 = fun s : ℝ ↦ M * s from
      funext fun s ↦ by rw [klPowerFun_apply, sub_zero, Real.rpow_one]]
    exact ((hasDerivAt_id t).const_mul M).congr_deriv (by ring) |>.deriv
  have hrpow_ge : 1 ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht_pos.le, ← Real.sqrt_eq_rpow]
    exact (one_le_inv₀ (Real.sqrt_pos.2 ht_pos)).2 (Real.sqrt_le_one.2 ht_lt1.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (by
    rw [hd0, klPowerFun_half_deriv ht_pos, show 2 * M / 2 = M by ring]
    exact le_mul_of_one_le_right hM.le hrpow_ge) (norm_nonneg x_ξ))

theorem exists_nontrivial_inexactPGM_2d :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (A : InexactPGM f g (1 / 2) (1 / 4)) (xBar : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 f ∧ TauCeti.HasLipschitzGrad (1 / 2) f (gradient f) ∧
      SatisfiesDescent f (1 / 2) ∧ AnalyticAt ℝ f xBar ∧
      IsWeaklyConvex (1 / 4) g ∧
      ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
      VariationalAnalysis.IsSemialgebraicEReal (g ∘ (EuclideanSpace.equiv (Fin 2) ℝ).symm) ∧
      A.eps 0 ≤ A.r 0 ∧ A.theta ≤ A.mu ∧
      (∀ k : ℕ, A.rho k = ipgmConst (1 / 2) (1 / 4) A.lam * A.eps k ^ 2) ∧
      (nullIterSet A.x).Infinite ∧ (nullIterSet A.x)ᶜ.Infinite ∧
      (∃ m : ℝ, ∀ k : ℕ, (m : EReal) ≤ (f (A.x k) : EReal) + g (A.x k)) ∧
      xBar ∈ Optimization.clusterSet A.x ∧
      Tendsto A.eps atTop (𝓝 0) ∧ Tendsto A.r atTop (𝓝 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal) + g z) xBar ∧
      Tendsto A.x atTop (𝓝 xBar) ∧ Summable (fun k : ℕ ↦ ‖A.x (k + 1) - A.x k‖) ∧
      HasKLPropertyAt (forwardBackwardSurrogate f g (1 / 2) (1 / 4) A.lam) (xBar, 0) ∧
      (∃ M > (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        HasDesingularizedKLAt (forwardBackwardSurrogate f g (1 / 2) (1 / 4) A.lam) (xBar, 0)
          (klPowerFun M q) ∧
        (q ≤ 1 / 2 → Optimization.ConvergesRLinearlyTo (nonNullSeq A.x) xBar) ∧
        (1 / 2 < q → ∃ γ > (0 : ℝ), ∃ N : ℕ, ∀ k ≥ N,
          ‖nonNullSeq A.x k - xBar‖ ≤ γ * (k : ℝ) ^ (-((1 - q) / (2 * q - 1))))) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  have hrho : ∀ k : ℕ, ipgmWitnessA.rho k =
      ipgmConst (1 / 2) (1 / 4) ipgmWitnessA.lam * ipgmWitnessA.eps k ^ 2 := fun _ ↦ rfl
  have hbdd : ∃ m : ℝ, ∀ k : ℕ, (m : EReal) ≤ (ipgmWitnessF (ipgmWitnessA.x k) : EReal) +
      ipgmWitnessG (ipgmWitnessA.x k) := ⟨0, fun k ↦ by
    set v := (ipgmIterState k).1; have hv2 := (ipgmIterState_inv k).1
    change (0 : EReal) ≤ (ipgmWitnessF !₂[v, v] : EReal) + ipgmWitnessG !₂[v, v]
    dsimp only [ipgmWitnessF, ipgmWitnessG]
    rw [← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, eucl2_sub_norm_sq, eucl2_norm_sq]
    simp [abs_of_pos (by linarith : 0 < v)]; nlinarith [sq_nonneg (v - 2)]⟩
  have hcl : xBar ∈ Optimization.clusterSet ipgmWitnessA.x := by
    have hmono : Antitone (fun k : ℕ ↦ (ipgmIterState k).1) := antitone_nat_of_succ_le fun k ↦ by
      rw [ipgmIterState_succ]; dsimp only [ipgmRecStep]
      split_ifs <;> [exact le_rfl; linarith [(ipgmIterState_inv k).1]]
    have hgeom : ∀ j : ℕ,
        (ipgmIterState (nonNullIndex ipgmWitnessA.x j)).1 - 2 ≤ (2 / 3 : ℝ) ^ j * 2 :=
      Nat.rec (by
        rw [pow_zero, one_mul]
        linarith [(ipgmIterState_inv (nonNullIndex ipgmWitnessA.x 0)).2.1]) fun j ih ↦ by
        set k := nonNullIndex ipgmWitnessA.x j
        rw [pow_succ', mul_assoc]
        have hk' := (ipgm_mem_nullIter_iff k).not.1
          (nonNullIndex_notMem_nullIter ipgmWitnessA_nonnull_inf j)
        have hstep : (ipgmIterState (k + 1)).1 - 2 ≤ (2 / 3 : ℝ) * ((ipgmIterState k).1 - 2) := by
          rw [ipgmIterState_succ]; dsimp only [ipgmRecStep]; rw [ite_eq_right hk']; ring_nf; rfl
        exact (sub_le_sub_right (hmono (Nat.succ_le_of_lt (nonNullIndex_strictMono
          ipgmWitnessA_nonnull_inf (Nat.lt_succ_self j)))) 2).trans
            (hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num)))
    have hnonnull_lim : Tendsto (nonNullSeq ipgmWitnessA.x) atTop (𝓝 xBar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 / 3 : ℝ) < 1)).mul_const 2).const_mul (Real.sqrt 2))
      rw [nonNullSeq_apply]; set v := (ipgmIterState (nonNullIndex ipgmWitnessA.x j)).1
      change ‖(!₂[v, v] : EuclideanSpace ℝ (Fin 2)) - xBar‖ ≤ _
      rw [show (!₂[v, v] : EuclideanSpace ℝ (Fin 2)) - xBar = !₂[v - 2, v - 2] by
          ext i; fin_cases i <;> simp [xBar],
        eucl2_norm_diag, abs_of_nonneg (sub_nonneg.2 (ipgmIterState_inv _).1.le)]
      exact mul_le_mul_of_nonneg_left (hgeom j) (Real.sqrt_nonneg 2)
    rw [Optimization.clusterSet_eq_singleton_of_tendsto
      ((tendsto_iff_tendsto_nonNullSeq ipgmWitnessA_nonnull_inf).2 hnonnull_lim)]
    exact Set.mem_singleton _
  have hstat := stationarity_of_pgm ipgmWitnessF_desc ipgmWitnessG_isWeaklyConvex ipgmWitnessA
    le_rfl le_rfl (Or.inr hrho) hbdd
  obtain ⟨hkl_prop, M, hM, q, hq, hdes⟩ := remark_kl_surrogate_analytic_semialgebraic
    (L := 1 / 2) (ϱ := 1 / 4) (lam := 1) (0 : ℝ) one_pos (by norm_num)
    (ipgmWitnessF_analyticAt xBar) ipgmWitnessG_isWeaklyConvex ipgmWitnessG_semialgebraic
  have hconv := convergence_rate_ipgm ipgmWitnessF_contDiff (by norm_num)
    ipgmWitnessF_hasLipschitzGrad ipgmWitnessG_isWeaklyConvex ipgmWitnessA le_rfl le_rfl hrho
    ipgmWitnessA_nonnull_inf hcl hkl_prop
  obtain ⟨M', hM', q', hq', hdes'⟩ : ∃ M' > (0 : ℝ), ∃ q' ∈ Set.Ioo (0 : ℝ) 1,
      HasDesingularizedKLAt (forwardBackwardSurrogate ipgmWitnessF ipgmWitnessG (1 / 2) (1 / 4) 1)
        (xBar, 0) (klPowerFun M' q') := by
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · exact ⟨2 * M, by linarith, 1 / 2, by norm_num, ipgm_kl_upgrade_zero hM hdes⟩
    · exact ⟨M, hM, q, ⟨hq_pos, hq.2⟩, hdes⟩
  have hrates := convergence_rate_ipgm_rates ipgmWitnessF_contDiff (by norm_num)
    ipgmWitnessF_hasLipschitzGrad ipgmWitnessG_isWeaklyConvex ipgmWitnessA le_rfl le_rfl hrho
    ipgmWitnessA_nonnull_inf hcl hM' hq' hdes'
  exact ⟨ipgmWitnessF, ipgmWitnessG, ipgmWitnessA, xBar, ipgmWitnessF_contDiff,
    ipgmWitnessF_hasLipschitzGrad, ipgmWitnessF_desc, ipgmWitnessF_analyticAt xBar,
    ipgmWitnessG_isWeaklyConvex, ipgmWitnessG_not_convex, ipgmWitnessG_semialgebraic,
    le_rfl, le_rfl, hrho, ipgmWitnessA_null_inf, ipgmWitnessA_nonnull_inf, hbdd, hcl,
    hstat.1.1, hstat.1.2, hconv.1, hconv.2.1, hconv.2.2, hkl_prop,
    ⟨M', hM', q', hq', hdes', hrates.1, hrates.2⟩⟩

end IPGMWitness

end Papers.arxiv_2307_15596
