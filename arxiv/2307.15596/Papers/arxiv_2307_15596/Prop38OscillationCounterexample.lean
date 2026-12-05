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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_15596.Defs

import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2307_15596.ContinuousFramework
import Papers.arxiv_2307_15596.Preliminaries
import TauCeti.Analysis.Calculus.Gradient

/-!
# Oscillatory Divergent Counterexample for Proposition 3.8 When `¬ (θ ≤ μ)`

Constructs a 2D `1`-descent KL objective `f(u, v) = (v² - log(1 + v²)) / 4` and an
`InexactZeroScheme (gradient f)` with `t_k = 1 < 2 / 1`, `ε₀ ≤ r₀`, `μ = 1 / 8 < θ = 1 / 2`,
infinitely many null and non-null steps, and a cluster point `xBar = (uBar, 0)` where `f`
satisfies the KL property yet `S.x` oscillates horizontally and fails to converge to `xBar`.

## Main declarations

- `prop38_theta_gt_mu_divergent_counterexample`: shows `θ ≤ μ` is necessary for full-sequence
  convergence (`convergence_irg_kl`) in `Proposition 3.8` (`main.tex:593-602`).
-/

public section

namespace Papers.arxiv_2307_15596

open Filter Set
open scoped Topology ENNReal InnerProductSpace

private lemma osc_eucl2_norm_pair (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma osc_eucl2_norm_zero_snd (v : ℝ) :
    ‖(!₂[0, v] : EuclideanSpace ℝ (Fin 2))‖ = |v| := by
  rw [osc_eucl2_norm_pair]; simp [Real.sqrt_sq_eq_abs]

private lemma osc_sum_Ico_sub_rev (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]; ring

private lemma osc_sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  have h := osc_sum_Ico_sub_rev f hab
  have hneg : ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) =
      -∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private noncomputable def prop38cPhi (v : ℝ) : ℝ :=
  (v ^ 2 - Real.log (1 + v ^ 2)) / 4

private noncomputable def prop38cGv (v : ℝ) : ℝ :=
  v ^ 3 / (2 * (1 + v ^ 2))

private noncomputable def prop38cF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  prop38cPhi (x 1)

private lemma prop38cPhi_deriv (v : ℝ) : HasDerivAt prop38cPhi (prop38cGv v) v := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * v) v :=
    (hasDerivAt_pow 2 v).congr_deriv (by simp)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * v) v := hsq.const_add 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * v / (1 + v ^ 2)) v :=
    h1.log (by positivity)
  refine ((hsq.sub hlog).div_const 4).congr_deriv ?_
  dsimp [prop38cGv]; field_simp [show 1 + v ^ 2 ≠ 0 by positivity]; ring

private lemma prop38cGv_deriv (v : ℝ) :
    HasDerivAt prop38cGv (v ^ 2 * (v ^ 2 + 3) / (2 * (1 + v ^ 2) ^ 2)) v := by
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * v ^ 2) v :=
    (hasDerivAt_pow 3 v).congr_deriv (by simp)
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * v) v :=
    (hasDerivAt_pow 2 v).congr_deriv (by simp)
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s ^ 2)) (4 * v) v :=
    ((hsq.const_add 1).const_mul 2).congr_deriv (by ring)
  refine (hnum.div hden (by positivity)).congr_deriv ?_
  field_simp [show 1 + v ^ 2 ≠ 0 by positivity]; ring

private lemma prop38cF_contDiff : ContDiff ℝ 1 prop38cF := by
  have hphi : ContDiff ℝ 1 prop38cPhi :=
    ((contDiff_id.pow 2).sub ((contDiff_const.add (contDiff_id.pow 2)).log
      fun v ↦ by positivity)).div_const 4
  exact hphi.comp (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma prop38cF_grad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient prop38cF x = !₂[0, prop38cGv (x 1)] := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hf := (prop38cPhi_deriv (x 1)).hasFDerivAt.comp x hp
  refine (hasGradientAt_iff_hasFDerivAt.2 (hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      mul_comm]))).gradient

private lemma prop38cF_desc : SatisfiesDescent prop38cF 1 := by
  refine (satisfiesDescent_iff_convexOn prop38cF_contDiff one_pos).2 ?_
  have hphi_sub_conv : ConvexOn ℝ Set.univ (fun v : ℝ ↦ v ^ 2 / 2 - prop38cPhi v) := by
    have hd1 : ∀ v : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - prop38cPhi s)
        (v - prop38cGv v) v := fun v ↦
      ((hasDerivAt_pow 2 v).div_const 2 |>.congr_deriv (by simp)).sub (prop38cPhi_deriv v)
    have hd2 : ∀ v : ℝ, HasDerivAt (deriv (fun s : ℝ ↦ s ^ 2 / 2 - prop38cPhi s))
        (1 - v ^ 2 * (v ^ 2 + 3) / (2 * (1 + v ^ 2) ^ 2)) v := fun v ↦ by
      rw [show deriv (fun s : ℝ ↦ s ^ 2 / 2 - prop38cPhi s) = fun s : ℝ ↦ s - prop38cGv s from
        funext fun s ↦ (hd1 s).deriv]
      exact (hasDerivAt_id v).sub (prop38cGv_deriv v)
    refine convexOn_univ_of_deriv2_nonneg (fun v ↦ (hd1 v).differentiableAt)
      (fun v ↦ (hd2 v).differentiableAt) fun v ↦ ?_
    change 0 ≤ deriv (deriv (fun s : ℝ ↦ s ^ 2 / 2 - prop38cPhi s)) v
    rw [(hd2 v).deriv, show 1 - v ^ 2 * (v ^ 2 + 3) / (2 * (1 + v ^ 2) ^ 2) =
        (v ^ 4 + v ^ 2 + 2) / (2 * (1 + v ^ 2) ^ 2) by
      field_simp [show 1 + v ^ 2 ≠ 0 by positivity]; ring]
    positivity
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / 2) := by
    simpa [div_eq_inv_mul] using
      (Even.convexOn_pow (𝕜 := ℝ) (n := 2) ⟨1, rfl⟩).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - prop38cF x) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 0) ^ 2 / 2 + ((x 1) ^ 2 / 2 - prop38cPhi (x 1)) := by
    ext x; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [prop38cF]; ring
  rw [hfun]
  exact (hsq.comp_linearMap (EuclideanSpace.projₗ (0 : Fin 2))).add
    (hphi_sub_conv.comp_linearMap (EuclideanSpace.projₗ (1 : Fin 2)))

private lemma prop38cPhi_bounds (v : ℝ) :
    0 ≤ prop38cPhi v ∧ prop38cPhi v ≤ v ^ 4 / 8 ∧ (v ≠ 0 → 0 < prop38cPhi v) := by
  let h1 : ℝ → ℝ := fun u ↦ u - Real.log (1 + u)
  let h2 : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - (u - Real.log (1 + u))
  have hh1_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt h1 (u / (1 + u)) u := fun u hu ↦ by
    have hpos : 1 + u ≠ 0 := by linarith [Set.mem_Ici.1 hu]
    refine ((hasDerivAt_id u).sub (((hasDerivAt_id u).const_add 1).log hpos)).congr_deriv ?_
    simp only [id_eq]; field_simp [hpos]; ring
  have hh2_d : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt h2 (u ^ 2 / (1 + u)) u := fun u hu ↦ by
    have hpos : 1 + u ≠ 0 := by linarith [Set.mem_Ici.1 hu]
    have hsq := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by simp; ring)
    refine (hsq.sub (hh1_d u hu)).congr_deriv ?_
    field_simp [hpos]; ring
  have hh1_sm : StrictMonoOn h1 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuousOn_id.sub ((continuousOn_const.add continuousOn_id).log
        fun u hu ↦ by dsimp; linarith [Set.mem_Ici.1 hu])) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hpos : 0 < u := hu
    have hd : HasDerivAt h1 (u / (1 + u)) u := hh1_d u hpos.le
    rw [hd.deriv]; exact div_pos hpos (by linarith)
  have hh2_sm : StrictMonoOn h2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (((continuousOn_pow 2).div_const 2).sub (continuousOn_id.sub
        ((continuousOn_const.add continuousOn_id).log
          fun u hu ↦ by dsimp; linarith [Set.mem_Ici.1 hu]))) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hpos : 0 < u := hu
    have hd : HasDerivAt h2 (u ^ 2 / (1 + u)) u := hh2_d u hpos.le
    rw [hd.deriv]; exact div_pos (sq_pos_of_pos hpos) (by linarith)
  have h1_0 : h1 0 = 0 := by simp [h1]
  have h2_0 : h2 0 = 0 := by simp [h2]
  have hv2_ge : 0 ≤ prop38cPhi v := by
    have hm := hh1_sm.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (sq_nonneg v) (sq_nonneg v)
    rw [h1_0] at hm; dsimp only [h1] at hm; dsimp [prop38cPhi]; linarith
  have hv2_le : prop38cPhi v ≤ v ^ 4 / 8 := by
    have hm := hh2_sm.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (sq_nonneg v) (sq_nonneg v)
    rw [h2_0] at hm; dsimp only [h2] at hm; dsimp [prop38cPhi]; linarith
  refine ⟨hv2_ge, hv2_le, fun hv_ne ↦ ?_⟩
  have hm := hh1_sm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (sq_nonneg v) (sq_pos_iff.2 hv_ne)
  rw [h1_0] at hm; dsimp only [h1] at hm; dsimp [prop38cPhi]; linarith

private lemma prop38cF_kl_at (uBar : ℝ) :
    HasKLPropertyAt (fun z ↦ (prop38cF z : EReal)) !₂[uBar, 0] := by
  let xBar : EuclideanSpace ℝ (Fin 2) := !₂[uBar, 0]
  have h0_sub : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ (prop38cF z : EReal)) xBar := by
    rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        prop38cF_contDiff.contDiffAt, Set.mem_singleton_iff,
      (prop38cF_contDiff.differentiable one_ne_zero xBar).hasGradientAt.hasFDerivAt.fderiv,
      prop38cF_grad]
    ext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      prop38cGv, xBar]
  refine hasKLPropertyAt_iff.2 ⟨klPowerFun 8 (3 / 4), hasDesingularizedKLAt_iff.2 ⟨⟨0, h0_sub⟩,
    ⊤, Metric.ball xBar 1, Metric.ball_mem_nhds xBar zero_lt_one,
    isKLDesingularizer_klPowerFun (by norm_num) (by norm_num) (by simp),
    fun x hx _ _ hlt _ ξ hξ ↦ ?_⟩⟩
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      prop38cF_contDiff.contDiffAt, Set.mem_singleton_iff] at hξ
  subst hξ; rw [← TauCeti.norm_gradient_eq_norm_fderiv]; simp only [EReal.toReal_coe] at hlt ⊢
  have hfxBar : prop38cF xBar = 0 := by simp [prop38cF, prop38cPhi, xBar]
  change prop38cF xBar < prop38cF x at hlt; rw [hfxBar] at hlt
  have hx1_ne : x 1 ≠ 0 := fun hz ↦ by simp [prop38cF, prop38cPhi, hz] at hlt
  have hx1_sq_lt : (x 1) ^ 2 < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hnorm_sq : ‖x - xBar‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - xBar)]
    have hsq : (x 1) ^ 2 ≤ ‖x - xBar‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, xBar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_zero]
      linarith [sq_nonneg ((x 0) - uBar)]
    linarith
  have hphi_ub : prop38cF x ≤ |x 1| ^ 4 / 8 := by
    have h1 := (prop38cPhi_bounds (x 1)).2.1
    have h4 : (x 1) ^ 4 = |x 1| ^ 4 := by
      calc (x 1) ^ 4 = ((x 1) ^ 2) ^ 2 := by ring
        _ = (|x 1| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |x 1| ^ 4 := by ring
    rwa [h4] at h1
  have hrpow_pow : ((prop38cF x) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (|x 1| ^ 3 / 2) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast (prop38cF x ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hlt.le]
    have hexp : (3 / 4 : ℝ) * (4 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hp3 : (prop38cF x) ^ (3 : ℕ) ≤ (|x 1| ^ 4 / 8) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hlt.le hphi_ub 3
    refine hp3.trans ?_
    have hnonneg : 0 ≤ |x 1| ^ 12 := by positivity
    rw [show (|x 1| ^ 4 / 8) ^ 3 = |x 1| ^ 12 / 512 by ring,
      show (|x 1| ^ 3 / 2) ^ 4 = |x 1| ^ 12 / 16 by ring]
    linarith
  have hrpow_le : (prop38cF x) ^ (3 / 4 : ℝ) ≤ |x 1| ^ 3 / 2 :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hrpow_pow
  have hx1_pos : 0 < |x 1| := abs_pos.2 hx1_ne
  have hrpow_ge : 2 / |x 1| ^ 3 ≤ (prop38cF x) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.rpow_neg hlt.le]
    have hinv := (inv_le_inv₀ (by positivity : 0 < |x 1| ^ 3 / 2)
      (Real.rpow_pos_of_pos hlt (3 / 4 : ℝ))).2 hrpow_le
    simpa only [inv_div] using hinv
  have hderiv : deriv (klPowerFun 8 (3 / 4)) (prop38cF x) = 2 * (prop38cF x) ^ (-(3 / 4 : ℝ)) := by
    have h1 := (Real.hasDerivAt_rpow_const (x := prop38cF x) (p := 1 - (3 / 4 : ℝ))
      (Or.inl hlt.ne')).const_mul 8
    rw [show 8 * ((1 - (3 / 4 : ℝ)) * (prop38cF x) ^ (1 - (3 / 4 : ℝ) - 1)) =
        2 * (prop38cF x) ^ (-(3 / 4 : ℝ)) by norm_num; ring] at h1
    rw [klPowerFun_def]; exact h1.deriv
  have hgrad_lb : |x 1| ^ 3 / 4 ≤ ‖gradient prop38cF x‖ := by
    rw [prop38cF_grad, osc_eucl2_norm_zero_snd, prop38cGv, abs_div, abs_pow,
      abs_of_pos (by positivity : 0 < 2 * (1 + (x 1) ^ 2))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  change 1 ≤ deriv (klPowerFun 8 (3 / 4)) (prop38cF x - prop38cF xBar) * ‖gradient prop38cF x‖
  rw [hfxBar, sub_zero, hderiv]
  exact (show 1 ≤ 2 * (2 / |x 1| ^ 3) * (|x 1| ^ 3 / 4) by
    field_simp [(pow_pos hx1_pos 3).ne']; norm_num).trans (by gcongr)

private structure Prop38cState where
  u : ℝ
  v : ℝ
  eps : ℝ
  r : ℝ
  dir : Bool
  n : ℕ

private noncomputable def prop38cStep (st : Prop38cState) : Prop38cState :=
  let gv := prop38cGv st.v
  let ng := Real.sqrt (st.eps ^ 2 + gv ^ 2)
  if ng ≤ st.r + st.eps then ⟨st.u, st.v, st.eps / 2, st.r / 8, st.dir, st.n + 1⟩
  else
    let alpha := (ng - st.eps) / ng
    let u' := st.u + (if st.dir then (1 : ℝ) else -1) * alpha * st.eps
    let v' := st.v * (1 - alpha * st.v ^ 2 / (2 * (1 + st.v ^ 2)))
    let dir' := if st.dir then (if u' < 1 then true else false)
      else (if u' ≤ 0 then true else false)
    ⟨u', v', st.eps, st.r, dir', st.n⟩

private noncomputable def prop38cState (k : ℕ) : Prop38cState :=
  Nat.iterate prop38cStep k ⟨0, 1 / 2, 1 / 64, 1 / 64, true, 0⟩

private lemma prop38cState_succ (k : ℕ) :
    prop38cState (k + 1) = prop38cStep (prop38cState k) :=
  Function.iterate_succ_apply' prop38cStep k ⟨0, 1 / 2, 1 / 64, 1 / 64, true, 0⟩

private noncomputable def prop38cA (n : ℕ) : ℝ :=
  Real.sqrt (((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 +
    2 * ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n))

private lemma prop38cA_pos (n : ℕ) : 0 < prop38cA n :=
  Real.sqrt_pos.2 (by positivity)

private lemma prop38cA_sq (n : ℕ) :
    (prop38cA n) ^ 2 = ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 +
      2 * ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n) :=
  Real.sq_sqrt (by positivity)

private lemma prop38cA_gt_base (n : ℕ) : (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n < prop38cA n := by
  have hsq : ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) ^ 2 < (prop38cA n) ^ 2 := by
    rw [prop38cA_sq, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      show ((1 / 4 : ℝ) ^ 2) = 1 / 16 by norm_num]
    have hrn_pos : 0 < ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 := by positivity
    have hprod : ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n) =
        (1 / 64 : ℝ) ^ 2 * (1 / 16 : ℝ) ^ n := by
      rw [show (1 / 16 : ℝ) = (1 / 8 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
    have h16_pos : 0 < (1 / 64 : ℝ) ^ 2 * (1 / 16) ^ n := by positivity
    rw [mul_assoc 2, hprod]; linarith [hrn_pos, h16_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (prop38cA_pos n).le hsq

private lemma prop38cA_le_double (n : ℕ) :
    prop38cA n ≤ 2 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) := by
  have hsq : (prop38cA n) ^ 2 ≤ (2 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n)) ^ 2 := by
    rw [prop38cA_sq]
    have h82 : (1 / 8 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by gcongr; norm_num
    have hle : ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 ≤
        ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h82 (by norm_num))
        (by positivity)
    have hprod : ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n) =
        ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
        show (1 / 4 : ℝ) ^ 2 = (1 / 8 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]; ring
    nlinarith
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq

private lemma prop38cA_succ_le (n : ℕ) : prop38cA (n + 1) ≤ (1 / 4) * prop38cA n := by
  have hsq : (prop38cA (n + 1)) ^ 2 ≤ ((1 / 4 : ℝ) * prop38cA n) ^ 2 := by
    rw [prop38cA_sq, show ((1 / 4 : ℝ) * prop38cA n) ^ 2 = (1 / 16 : ℝ) * (prop38cA n) ^ 2 by ring,
      prop38cA_sq]
    have hr : ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ (n + 1)) ^ 2 =
        (1 / 64 : ℝ) * ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 := by
      rw [pow_succ']; ring
    have hre : 2 * ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ (n + 1)) * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) =
        (1 / 16 : ℝ) * (2 * ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) *
          ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ n)) := by
      rw [pow_succ', pow_succ']; ring
    rw [hr, hre]; nlinarith [show 0 ≤ ((1 / 64 : ℝ) * (1 / 8 : ℝ) ^ n) ^ 2 by positivity]
  exact le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (by norm_num) (prop38cA_pos n).le) hsq

private lemma prop38cGv_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    prop38cGv a ≤ prop38cGv b := by
  dsimp [prop38cGv]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ha hab 3
  have h5 : 0 ≤ a ^ 2 * b ^ 2 * (b - a) := by positivity
  nlinarith

private lemma prop38cGv_bounds {v : ℝ} (hv0 : 0 < v) (hv2 : v ≤ 1 / 2) :
    2 * prop38cGv v ≤ v ^ 3 ∧ v ^ 3 ≤ (5 / 2) * prop38cGv v := by
  dsimp [prop38cGv]
  have h1 : 1 ≤ 1 + v ^ 2 := by nlinarith
  have h2 : 1 + v ^ 2 ≤ 5 / 4 := by nlinarith
  have hp : 0 < 2 * (1 + v ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hp]; nlinarith [pow_pos hv0 3]
  · rw [← mul_div_assoc, le_div_iff₀ hp]; nlinarith [pow_pos hv0 3]

private lemma prop38cState_invariants (k : ℕ) :
    0 < (prop38cState k).v ∧ (prop38cState k).v ≤ 1 / 2 ∧
      (prop38cState k).eps = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (prop38cState k).n ∧
      (prop38cState k).r = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ (prop38cState k).n ∧
      (343 / 512 : ℝ) * prop38cA (prop38cState k).n < prop38cGv (prop38cState k).v ∧
      ((prop38cState k).dir = true → -(1 / 64 : ℝ) < (prop38cState k).u ∧
        (prop38cState k).u < 1) ∧
      ((prop38cState k).dir = false → 0 < (prop38cState k).u ∧
        (prop38cState k).u < 1 + 1 / 64) := by
  induction k with
  | zero =>
    refine ⟨by simp [prop38cState], by simp [prop38cState], by simp [prop38cState],
      by simp [prop38cState], ?_, fun _ ↦ by simp [prop38cState],
      fun h ↦ by simp [prop38cState] at h⟩
    have hA0 : prop38cA 0 < 1 / 20 := by
      have hsq : (prop38cA 0) ^ 2 < (1 / 20 : ℝ) ^ 2 := by
        rw [prop38cA_sq]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    change (343 / 512 : ℝ) * prop38cA 0 < prop38cGv (1 / 2)
    have hgv0 : prop38cGv (1 / 2) = 1 / 20 := by dsimp [prop38cGv]; norm_num
    rw [hgv0]; nlinarith [prop38cA_pos 0]
  | succ k ih =>
    obtain ⟨hv0, hv2, he, hr, hgv_lb, hdt, hdf⟩ := ih; set st := prop38cState k
    have he_pos : 0 < st.eps := by rw [he]; positivity
    have he_le : st.eps ≤ 1 / 64 := by
      rw [he]; exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    have hr_pos : 0 < st.r := by rw [hr]; positivity
    have hgv_pos : 0 < prop38cGv st.v := by dsimp [prop38cGv]; positivity
    set ng := Real.sqrt (st.eps ^ 2 + (prop38cGv st.v) ^ 2)
    have hng_pos : 0 < ng := Real.sqrt_pos.2 (by positivity)
    rw [prop38cState_succ]; dsimp only [prop38cStep]
    by_cases hnull : ng ≤ st.r + st.eps
    · rw [ite_eq_left hnull]; dsimp only
      refine ⟨hv0, hv2,
        by change st.eps / 2 = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (st.n + 1); rw [he, pow_succ']; ring,
        by change st.r / 8 = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ (st.n + 1); rw [hr, pow_succ']; ring, ?_,
        hdt, hdf⟩
      have hA_step := prop38cA_succ_le st.n
      nlinarith [prop38cA_pos st.n, prop38cA_pos (st.n + 1)]
    · rw [ite_eq_right hnull]; dsimp only
      push Not at hnull
      have hgv_gt_A : prop38cA st.n < prop38cGv st.v := by
        have hsq : (prop38cA st.n) ^ 2 < (prop38cGv st.v) ^ 2 := by
          have hsq1 : (st.r + st.eps) ^ 2 < st.eps ^ 2 + (prop38cGv st.v) ^ 2 :=
            (Real.sq_sqrt (by positivity : 0 ≤ st.eps ^ 2 + (prop38cGv st.v) ^ 2)) ▸
              pow_lt_pow_left₀ hnull (by positivity) two_ne_zero
          rw [prop38cA_sq, ← he, ← hr]; linarith
        exact lt_of_pow_lt_pow_left₀ 2 hgv_pos.le hsq
      set alpha := (ng - st.eps) / ng
      have halpha0 : 0 < alpha := div_pos (sub_pos.2 (lt_of_le_of_lt (by linarith) hnull)) hng_pos
      have halpha1 : alpha < 1 := by rw [div_lt_one hng_pos]; linarith
      have hv_frac_pos : 0 < alpha * st.v ^ 2 / (2 * (1 + st.v ^ 2)) := by positivity
      have hv_frac_lt : alpha * st.v ^ 2 / (2 * (1 + st.v ^ 2)) < 1 / 8 := by
        have h1 : st.v ^ 2 / (2 * (1 + st.v ^ 2)) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        rw [mul_div_assoc]
        exact (mul_lt_of_lt_one_left (by positivity) halpha1).trans_le h1
      set v' := st.v * (1 - alpha * st.v ^ 2 / (2 * (1 + st.v ^ 2)))
      have hv'_pos : 0 < v' := mul_pos hv0 (by linarith)
      have hv'_gt : (7 / 8 : ℝ) * st.v < v' := by nlinarith
      have hv'_lt : v' < st.v := by nlinarith
      have hgv'_lb : (343 / 512 : ℝ) * prop38cA st.n < prop38cGv v' := by
        have hratio_gv : (343 / 512 : ℝ) * prop38cGv st.v ≤ prop38cGv v' := by
          dsimp [prop38cGv]; rw [← mul_div_assoc]
          have hden : 2 * (1 + v' ^ 2) ≤ 2 * (1 + st.v ^ 2) := by nlinarith
          have hnum : (343 / 512 : ℝ) * st.v ^ 3 ≤ v' ^ 3 := by
            have := pow_le_pow_left₀ (by positivity : 0 ≤ (7 / 8 : ℝ) * st.v) hv'_gt.le 3
            linarith
          exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        nlinarith [hgv_gt_A]
      refine ⟨hv'_pos, by linarith, he, hr, hgv'_lb, ?_, ?_⟩
      · intro hdir'
        cases hd : (prop38cState k).dir
        · rw [hd] at hdir'; simp only [Bool.false_eq_true, ↓reduceIte] at hdir' ⊢
          split_ifs at hdir' with hu'
          exact ⟨by linarith [mul_lt_of_lt_one_left he_pos halpha1, (hdf hd).1], by linarith⟩
        · rw [hd] at hdir'; simp only [↓reduceIte] at hdir' ⊢
          split_ifs at hdir' with hu'
          exact ⟨by linarith [mul_pos halpha0 he_pos, (hdt hd).1], hu'⟩
      · intro hdir'
        cases hd : (prop38cState k).dir
        · rw [hd] at hdir'; simp only [Bool.false_eq_true, ↓reduceIte] at hdir' ⊢
          split_ifs at hdir' with hu'
          push Not at hu'
          exact ⟨hu', by linarith [mul_pos halpha0 he_pos, (hdf hd).2]⟩
        · rw [hd] at hdir'; simp only [↓reduceIte] at hdir' ⊢
          split_ifs at hdir' with hu'
          push Not at hu'
          exact ⟨by linarith, by linarith [mul_lt_of_lt_one_left he_pos halpha1, (hdt hd).2]⟩

private lemma prop38c_g_norm (k : ℕ) :
    ‖(!₂[(if (prop38cState k).dir then (-1 : ℝ) else 1) * (prop38cState k).eps,
        prop38cGv (prop38cState k).v] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) := by
  rw [osc_eucl2_norm_pair]; congr 1
  cases (prop38cState k).dir <;> simp

private noncomputable def prop38cScheme : InexactZeroScheme (gradient prop38cF) :=
  { x := fun k ↦ !₂[(prop38cState k).u, (prop38cState k).v]
    g := fun k ↦ !₂[(if (prop38cState k).dir then (-1 : ℝ) else 1) * (prop38cState k).eps,
      prop38cGv (prop38cState k).v]
    d := fun k ↦
      let gk : EuclideanSpace ℝ (Fin 2) :=
        !₂[(if (prop38cState k).dir then (-1 : ℝ) else 1) * (prop38cState k).eps,
          prop38cGv (prop38cState k).v]
      if ‖gk‖ ≤ (prop38cState k).r + (prop38cState k).eps then 0
      else -((‖gk‖ - (prop38cState k).eps) / ‖gk‖) • gk
    eps := fun k ↦ (prop38cState k).eps
    r := fun k ↦ (prop38cState k).r
    t := fun _ ↦ 1
    mu := 1 / 8
    theta := 1 / 2
    eps_pos := by simp [prop38cState]
    r_pos := by simp [prop38cState]
    mu_mem := by norm_num
    theta_mem := by norm_num
    d_eq := fun _ ↦ rfl
    t_pos := fun _ ↦ one_pos
    g_spec := fun k ↦ by
      rw [prop38cF_grad]
      have hdiff : (!₂[(if (prop38cState k).dir then (-1 : ℝ) else 1) * (prop38cState k).eps,
            prop38cGv (prop38cState k).v] : EuclideanSpace ℝ (Fin 2)) -
          !₂[0, prop38cGv ((!₂[(prop38cState k).u, (prop38cState k).v] :
            EuclideanSpace ℝ (Fin 2)) 1)] =
          !₂[(if (prop38cState k).dir then (-1 : ℝ) else 1) * (prop38cState k).eps, 0] := by
        ext i; fin_cases i <;> simp
      have he_nn : 0 ≤ (prop38cState k).eps := by
        rw [(prop38cState_invariants k).2.2.1]; positivity
      rw [hdiff, osc_eucl2_norm_pair]
      cases (prop38cState k).dir <;> simp [Real.sqrt_sq he_nn]
    r_succ := fun k ↦ by
      rw [prop38c_g_norm, prop38cState_succ]; dsimp [prop38cStep]; split_ifs <;> ring
    eps_succ := fun k ↦ by
      rw [prop38c_g_norm, prop38cState_succ]; dsimp [prop38cStep]; split_ifs <;> ring
    x_succ := fun k ↦ by
      change !₂[(prop38cState (k + 1)).u, (prop38cState (k + 1)).v] = _
      dsimp only; rw [prop38c_g_norm, prop38cState_succ]; dsimp only [prop38cStep]
      by_cases hnull : Real.sqrt ((prop38cState k).eps ^ 2 +
          (prop38cGv (prop38cState k).v) ^ 2) ≤ (prop38cState k).r + (prop38cState k).eps
      · rw [ite_eq_left hnull, ite_eq_left hnull]; simp
      · rw [ite_eq_right hnull, ite_eq_right hnull]
        have hng_pos : Real.sqrt ((prop38cState k).eps ^ 2 +
            (prop38cGv (prop38cState k).v) ^ 2) ≠ 0 := by
          have := (prop38cState_invariants k).1; dsimp [prop38cGv]; positivity
        ext i; fin_cases i <;> [dsimp; dsimp]
        · cases (prop38cState k).dir <;> simp
        · dsimp [prop38cGv]; field_simp [hng_pos]; ring }

private lemma prop38c_mem_nullIter_iff (k : ℕ) :
    k ∈ nullIterSet prop38cScheme.x ↔
      Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) ≤
        (prop38cState k).r + (prop38cState k).eps := by
  refine ⟨fun hk ↦ by_contra fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hv_eq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (mem_nullIterSet_iff.1 hk)
    change (prop38cState (k + 1)).v = (prop38cState k).v at hv_eq
    rw [prop38cState_succ] at hv_eq; dsimp only [prop38cStep] at hv_eq
    rw [ite_eq_right hlt] at hv_eq; dsimp only at hv_eq
    have hv := (prop38cState_invariants k).1
    have he_pos : 0 < (prop38cState k).eps := by
      rw [(prop38cState_invariants k).2.2.1]; positivity
    have he_lt : (prop38cState k).eps < Real.sqrt ((prop38cState k).eps ^ 2 +
        (prop38cGv (prop38cState k).v) ^ 2) := by
      have hr : 0 < (prop38cState k).r := by
        rw [(prop38cState_invariants k).2.2.2.1]; positivity
      push Not at hlt; linarith
    have halpha : 0 < (Real.sqrt ((prop38cState k).eps ^ 2 +
        (prop38cGv (prop38cState k).v) ^ 2) - (prop38cState k).eps) /
        Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) :=
      div_pos (sub_pos.2 he_lt) (Real.sqrt_pos.2 (by positivity))
    have hdrop_pos : 0 < (prop38cState k).v *
        ((Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) -
            (prop38cState k).eps) /
          Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) *
          (prop38cState k).v ^ 2 / (2 * (1 + (prop38cState k).v ^ 2))) :=
      mul_pos hv (div_pos (mul_pos halpha (sq_pos_of_pos hv)) (by positivity))
    linarith
  · rw [mem_nullIterSet_iff]
    change !₂[(prop38cState (k + 1)).u, (prop38cState (k + 1)).v] =
      !₂[(prop38cState k).u, (prop38cState k).v]
    rw [prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_left hle]

private lemma prop38c_mem_nullIter_iff_gv_le (k : ℕ) :
    k ∈ nullIterSet prop38cScheme.x ↔
      prop38cGv (prop38cState k).v ≤ prop38cA (prop38cState k).n := by
  rw [prop38c_mem_nullIter_iff]
  obtain ⟨hv0, _, he, hr, _, _, _⟩ := prop38cState_invariants k
  have he_pos : 0 < (prop38cState k).eps := by rw [he]; positivity
  have hr_pos : 0 < (prop38cState k).r := by rw [hr]; positivity
  have hgv_pos : 0 < prop38cGv (prop38cState k).v := by dsimp [prop38cGv]; positivity
  have hAsq := prop38cA_sq (prop38cState k).n
  rw [← he, ← hr] at hAsq
  constructor <;> intro h
  · have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hgv_sq : (prop38cGv (prop38cState k).v) ^ 2 ≤ (prop38cA (prop38cState k).n) ^ 2 := by
      nlinarith [hAsq]
    exact le_of_pow_le_pow_left₀ (by decide) (prop38cA_pos (prop38cState k).n).le hgv_sq
  · have hsq : (prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2 ≤
        ((prop38cState k).r + (prop38cState k).eps) ^ 2 := by
      have h1 := pow_le_pow_left₀ hgv_pos.le h 2
      rw [hAsq] at h1; linarith
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩

private lemma prop38c_null_succ_not_null {k : ℕ} (hk : k ∈ nullIterSet prop38cScheme.x) :
    k + 1 ∉ nullIterSet prop38cScheme.x := by
  have hk' := (prop38c_mem_nullIter_iff k).1 hk
  rw [prop38c_mem_nullIter_iff_gv_le, not_le]
  have hgv := (prop38cState_invariants k).2.2.2.2.1
  rw [prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_left hk']; dsimp only
  have hA := prop38cA_succ_le (prop38cState k).n
  nlinarith [prop38cA_pos (prop38cState k).n, prop38cA_pos ((prop38cState k).n + 1)]

private lemma prop38c_null_inf : (nullIterSet prop38cScheme.x).Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := prop38cScheme.bounds_of_finite_nullIter hfin
  set stN := prop38cState N
  obtain ⟨hvN, _, heN, hrN, _, _, _⟩ := prop38cState_invariants N
  have heN_pos : 0 < stN.eps := by rw [heN]; positivity
  have hrN_pos : 0 < stN.r := by rw [hrN]; positivity
  let delta : ℝ := (stN.r / (stN.r + stN.eps)) * prop38cA stN.n
  have hdelta_pos : 0 < delta := mul_pos (div_pos hrN_pos (add_pos hrN_pos heN_pos))
    (prop38cA_pos stN.n)
  have htail : ∀ m : ℕ, (prop38cState (N + m)).n = stN.n ∧
      (prop38cState (N + m)).v ≤ stN.v - (m : ℝ) * delta :=
    Nat.rec ⟨rfl, by simp [stN]⟩ fun m ih ↦ by
      have hk_not := (hN (N + m) (Nat.le_add_right N m)).1
      have hgv_gt : prop38cA stN.n < prop38cGv (prop38cState (N + m)).v := by
        simpa [ih.1] using (prop38c_mem_nullIter_iff_gv_le (N + m)).not.1 hk_not
      have hnull := (prop38c_mem_nullIter_iff (N + m)).not.1 hk_not
      have hng_gt : stN.r + stN.eps < Real.sqrt ((prop38cState (N + m)).eps ^ 2 +
          (prop38cGv (prop38cState (N + m)).v) ^ 2) := by
        have h2 := (hN (N + m) (Nat.le_add_right N m)).2.2.2.1
        change stN.r + stN.eps <
          ‖(!₂[(if (prop38cState (N + m)).dir then (-1 : ℝ) else 1) *
              (prop38cState (N + m)).eps, prop38cGv (prop38cState (N + m)).v] :
            EuclideanSpace ℝ (Fin 2))‖ at h2
        rwa [prop38c_g_norm] at h2
      have he_eq : (prop38cState (N + m)).eps = stN.eps :=
        (hN (N + m) (Nat.le_add_right N m)).2.2.1
      have he_pos : 0 < (prop38cState (N + m)).eps := he_eq ▸ heN_pos
      set ng := Real.sqrt ((prop38cState (N + m)).eps ^ 2 +
        (prop38cGv (prop38cState (N + m)).v) ^ 2)
      have hng_pos : 0 < ng := Real.sqrt_pos.2 (by positivity)
      have halpha : stN.r / (stN.r + stN.eps) < (ng - (prop38cState (N + m)).eps) / ng := by
        rw [he_eq]
        have h1 : 1 - stN.eps / (stN.r + stN.eps) < 1 - stN.eps / ng := by
          refine sub_lt_sub_left ?_ 1
          exact div_lt_div_of_pos_left heN_pos (add_pos hrN_pos heN_pos) hng_gt
        rwa [one_sub_div (add_pos hrN_pos heN_pos).ne', one_sub_div hng_pos.ne',
          add_sub_cancel_right] at h1
      have hstep_drop : delta ≤ ((ng - (prop38cState (N + m)).eps) / ng) *
          prop38cGv (prop38cState (N + m)).v :=
        mul_le_mul halpha.le hgv_gt.le (prop38cA_pos stN.n).le
          (div_nonneg (by linarith) hng_pos.le)
      rw [Nat.add_succ, Nat.succ_eq_add_one, prop38cState_succ]; dsimp only [prop38cStep]
      rw [ite_eq_right hnull]
      refine ⟨ih.1, ?_⟩
      have hveq : (prop38cState (N + m)).v * (1 - ((ng - (prop38cState (N + m)).eps) / ng) *
          (prop38cState (N + m)).v ^ 2 / (2 * (1 + (prop38cState (N + m)).v ^ 2))) =
          (prop38cState (N + m)).v - ((ng - (prop38cState (N + m)).eps) / ng) *
            prop38cGv (prop38cState (N + m)).v := by
        dsimp [prop38cGv]; ring
      change (prop38cState (N + m)).v * _ ≤ _
      rw [hveq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (stN.v / delta)
  have hm_lt := (div_lt_iff₀ hdelta_pos).1 hm
  linarith [(prop38cState_invariants (N + m)).1, (htail m).2]

private lemma prop38c_nonnull_inf : (nullIterSet prop38cScheme.x)ᶜ.Infinite :=
  Set.infinite_of_forall_exists_gt fun n ↦ by
    obtain ⟨m, hm_null, hm_ge⟩ := prop38c_null_inf.exists_gt n
    exact ⟨m + 1, prop38c_null_succ_not_null hm_null, by omega⟩

private lemma prop38c_v_antitone : Antitone (fun k : ℕ ↦ (prop38cState k).v) :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨hv0, _, he, _, _, _, _⟩ := prop38cState_invariants k
    have he_pos : 0 < (prop38cState k).eps := by rw [he]; positivity
    rw [prop38cState_succ]; dsimp only [prop38cStep]
    by_cases hnull : Real.sqrt ((prop38cState k).eps ^ 2 +
        (prop38cGv (prop38cState k).v) ^ 2) ≤ (prop38cState k).r + (prop38cState k).eps
    · rw [ite_eq_left hnull]
    · rw [ite_eq_right hnull]; dsimp only; push Not at hnull
      have hr : 0 < (prop38cState k).r := by
        rw [(prop38cState_invariants k).2.2.2.1]; positivity
      have hng : (prop38cState k).eps < Real.sqrt ((prop38cState k).eps ^ 2 +
          (prop38cGv (prop38cState k).v) ^ 2) := by linarith
      have hng_pos : 0 < Real.sqrt ((prop38cState k).eps ^ 2 +
          (prop38cGv (prop38cState k).v) ^ 2) := by positivity
      have hal : 0 < (Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) -
          (prop38cState k).eps) / Real.sqrt ((prop38cState k).eps ^ 2 +
          (prop38cGv (prop38cState k).v) ^ 2) := div_pos (sub_pos.2 hng) hng_pos
      have hdrop_pos : 0 < (prop38cState k).v *
          ((Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) -
              (prop38cState k).eps) /
            Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2) *
            (prop38cState k).v ^ 2 / (2 * (1 + (prop38cState k).v ^ 2))) :=
        mul_pos hv0 (div_pos (mul_pos hal (sq_pos_of_pos hv0)) (by positivity))
      linarith

private lemma prop38c_v_tendsto_zero :
    Tendsto (fun k : ℕ ↦ (prop38cState k).v) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hA_lim : Tendsto (fun k : ℕ ↦ ((5 / 2 : ℝ) * prop38cA (prop38cState k).n)) atTop (𝓝 0) := by
    have hr := prop38cScheme.tendsto_r_zero_iff_infinite_nullIter.2 prop38c_null_inf
    have he := prop38cScheme.tendsto_eps_zero_iff_infinite_nullIter.2 prop38c_null_inf
    change Tendsto (fun k ↦ (prop38cState k).r) atTop (𝓝 0) at hr
    change Tendsto (fun k ↦ (prop38cState k).eps) atTop (𝓝 0) at he
    have hsq : Tendsto (fun k ↦ (prop38cState k).r ^ 2 +
        2 * (prop38cState k).r * (prop38cState k).eps) atTop (𝓝 0) := by
      simpa using (hr.pow 2).add ((hr.const_mul 2).mul he)
    have hA' : Tendsto (fun k ↦ prop38cA (prop38cState k).n) atTop (𝓝 0) := by
      simpa using (hsq.sqrt).congr fun k ↦ by
        rw [(prop38cState_invariants k).2.2.1, (prop38cState_invariants k).2.2.2.1]; rfl
    simpa using hA'.const_mul (5 / 2)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hA_lim.eventually (Iio_mem_nhds (pow_pos hε 3)))
  obtain ⟨K, hK_null, hK_gt⟩ := prop38c_null_inf.exists_gt K₁
  have hgvK := (prop38c_mem_nullIter_iff_gv_le K).1 hK_null
  have hvK3 : (prop38cState K).v ^ 3 ≤ (5 / 2) * prop38cA (prop38cState K).n :=
    (prop38cGv_bounds (prop38cState_invariants K).1 (prop38cState_invariants K).2.1).2.trans
      (by linarith)
  have hvK_lt : (prop38cState K).v < ε :=
    lt_of_pow_lt_pow_left₀ 3 hε.le (hvK3.trans_lt (hK₁ K hK_gt.le))
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (prop38cState_invariants k).1]
  exact (prop38c_v_antitone hk).trans_lt hvK_lt

private lemma prop38c_phase_travel (N : ℕ) :
    ∃ a b : ℕ, N ≤ a ∧ a < b ∧ (∀ k, a ≤ k → k < b → k ∉ nullIterSet prop38cScheme.x) ∧
      (1 / 160 : ℝ) ≤ ∑ k ∈ Finset.Ico a b, |(prop38cState (k + 1)).u - (prop38cState k).u| := by
  classical
  obtain ⟨m₀, hm₀_null, hm₀_gt⟩ := prop38c_null_inf.exists_gt N
  let a := m₀ + 1
  have ha_n : (prop38cState a).n = (prop38cState m₀).n + 1 := by
    have hk' := (prop38c_mem_nullIter_iff m₀).1 hm₀_null
    change (prop38cState (m₀ + 1)).n = _
    rw [prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_left hk']
  let m := (prop38cState a).n
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_sub : (prop38cState m₀).n = m - 1 := by dsimp [m]; omega
  have hva : (prop38cState a).v = (prop38cState m₀).v := by
    have hk' := (prop38c_mem_nullIter_iff m₀).1 hm₀_null
    change (prop38cState (m₀ + 1)).v = _
    rw [prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_left hk']
  have ha_gv_le : prop38cGv (prop38cState a).v ≤ prop38cA (m - 1) := by
    have hgv_le := (prop38c_mem_nullIter_iff_gv_le m₀).1 hm₀_null
    rw [hm_sub] at hgv_le; rwa [hva]
  have ha_gv_gt : (343 / 512 : ℝ) * prop38cA (m - 1) < prop38cGv (prop38cState a).v := by
    rw [hva, ← hm_sub]; exact (prop38cState_invariants m₀).2.2.2.2.1
  have hex_b : ∃ b : ℕ, a ≤ b ∧ b ∈ nullIterSet prop38cScheme.x := by
    obtain ⟨b, hb_null, hb_gt⟩ := prop38c_null_inf.exists_gt a
    exact ⟨b, hb_gt.le, hb_null⟩
  let b := Nat.find hex_b
  have hb_spec := Nat.find_spec hex_b
  have ha_not_null : a ∉ nullIterSet prop38cScheme.x := prop38c_null_succ_not_null hm₀_null
  have hab : a < b := lt_of_le_of_ne hb_spec.1 fun heq ↦ ha_not_null (heq ▸ hb_spec.2)
  have hnonnull : ∀ k, a ≤ k → k < b → k ∉ nullIterSet prop38cScheme.x := fun k hka hkb hnull ↦
    (Nat.find_min hex_b hkb) ⟨hka, hnull⟩
  have hconst_n : ∀ k, a ≤ k → k ≤ b → (prop38cState k).n = m := fun k hka hkb ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hka
    clear hka; induction d with
    | zero => rfl
    | succ d ih =>
      have hk_not := hnonnull (a + d) (Nat.le_add_right a d) (by omega)
      have h1 := (prop38c_mem_nullIter_iff (a + d)).not.1 hk_not
      rw [← Nat.add_assoc, prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_right h1]
      exact ih (by omega)
  have hb_n : (prop38cState b).n = m := hconst_n b hab.le le_rfl
  have hb_gv_le : prop38cGv (prop38cState b).v ≤ prop38cA m := by
    simpa [hb_n] using (prop38c_mem_nullIter_iff_gv_le b).1 hb_spec.2
  have hstep_k : ∀ k ∈ Finset.Ico a b,
      ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) *
        ((prop38cState k).v - (prop38cState (k + 1)).v) ≤
        |(prop38cState (k + 1)).u - (prop38cState k).u| := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hk_not := hnonnull k hk.1 hk.2
    have hnull := (prop38c_mem_nullIter_iff k).not.1 hk_not
    have hk_n : (prop38cState k).n = m := hconst_n k hk.1 hk.2.le
    have hk_eps : (prop38cState k).eps = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by
      rw [(prop38cState_invariants k).2.2.1, hk_n]
    have hgv_le : prop38cGv (prop38cState k).v ≤ prop38cA (m - 1) :=
      (prop38cGv_mono (prop38cState_invariants k).1.le (prop38c_v_antitone hk.1)).trans ha_gv_le
    set ng := Real.sqrt ((prop38cState k).eps ^ 2 + (prop38cGv (prop38cState k).v) ^ 2)
    have he_pos : 0 < (prop38cState k).eps := by rw [hk_eps]; positivity
    have hng_pos : 0 < ng := Real.sqrt_pos.2 (by positivity)
    have hng_gt : (prop38cState k).eps < ng := by
      have hr : 0 < (prop38cState k).r := by
        rw [(prop38cState_invariants k).2.2.2.1]; positivity
      push Not at hnull; linarith
    set alpha := (ng - (prop38cState k).eps) / ng
    have halpha_nn : 0 ≤ alpha := (div_pos (sub_pos.2 hng_gt) hng_pos).le
    rw [prop38cState_succ]; dsimp only [prop38cStep]; rw [ite_eq_right hnull]; dsimp only
    have hdu : |((prop38cState k).u + (if (prop38cState k).dir then (1 : ℝ) else -1) *
        alpha * (prop38cState k).eps) - (prop38cState k).u| =
        alpha * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m) := by
      rw [add_sub_cancel_left, hk_eps]
      cases (prop38cState k).dir <;> simp [abs_mul, abs_of_nonneg halpha_nn]
    have hdv : (prop38cState k).v - (prop38cState k).v *
        (1 - alpha * (prop38cState k).v ^ 2 / (2 * (1 + (prop38cState k).v ^ 2))) =
        alpha * prop38cGv (prop38cState k).v := by dsimp [prop38cGv]; ring
    rw [hdu, hdv]
    calc ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) *
          (alpha * prop38cGv (prop38cState k).v)
        ≤ ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) * (alpha * prop38cA (m - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgv_le halpha_nn)
            (div_nonneg (by positivity) (prop38cA_pos (m - 1)).le)
      _ = alpha * ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m) := by
          field_simp [(prop38cA_pos (m - 1)).ne']
  have hsum_step : ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) *
      ((prop38cState a).v - (prop38cState b).v) ≤
      ∑ k ∈ Finset.Ico a b, |(prop38cState (k + 1)).u - (prop38cState k).u| := by
    have htele := osc_sum_Ico_sub_rev (fun k ↦ (prop38cState k).v) hab.le
    rw [← htele, Finset.mul_sum]
    exact Finset.sum_le_sum hstep_k
  have ha_v3 : 5 * prop38cA m < (prop38cState a).v ^ 3 := by
    have hAm : 4 * prop38cA m ≤ prop38cA (m - 1) := by
      have h1 := prop38cA_succ_le (m - 1)
      rw [Nat.sub_add_cancel hm_pos] at h1; linarith
    have ha3 := (prop38cGv_bounds (prop38cState_invariants a).1 (prop38cState_invariants a).2.1).1
    nlinarith [prop38cA_pos m]
  have hb_v3 : (prop38cState b).v ^ 3 ≤ (5 / 2 : ℝ) * prop38cA m := by
    have hb3 := (prop38cGv_bounds (prop38cState_invariants b).1 (prop38cState_invariants b).2.1).2
    linarith
  have hvb_le : (prop38cState b).v ≤ (4 / 5 : ℝ) * (prop38cState a).v := by
    have h3 : (prop38cState b).v ^ 3 ≤ ((4 / 5 : ℝ) * (prop38cState a).v) ^ 3 := by
      have : (5 / 2 : ℝ) * prop38cA m < (64 / 125 : ℝ) * (prop38cState a).v ^ 3 := by
        nlinarith [prop38cA_pos m]
      linarith [show ((4 / 5 : ℝ) * (prop38cState a).v) ^ 3 =
        (64 / 125 : ℝ) * (prop38cState a).v ^ 3 by ring]
    exact le_of_pow_le_pow_left₀ (by decide)
      (mul_nonneg (by norm_num) (prop38cState_invariants a).1.le) h3
  have hv_diff : (prop38cState a).v / 5 ≤ (prop38cState a).v - (prop38cState b).v := by linarith
  have hratio_lb : (1 / 8 : ℝ) * (2 : ℝ) ^ m ≤
      (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1) := by
    have hA_ub : prop38cA (m - 1) ≤ 8 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m) := by
      refine (prop38cA_le_double (m - 1)).trans_eq ?_
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hm', Nat.succ_sub_one, pow_succ']; ring
    have h12 : (1 / 8 : ℝ) * (2 : ℝ) ^ m * (8 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m)) =
        (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by
      have h24 : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      calc (1 / 8 : ℝ) * (2 : ℝ) ^ m * (8 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m))
          = (1 / 64 : ℝ) * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by ring
        _ = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by rw [h24]
    rw [le_div_iff₀ (prop38cA_pos (m - 1))]
    exact (mul_le_mul_of_nonneg_left hA_ub (by positivity)).trans_eq h12
  have hprod_pow : ((1 / 160 : ℝ)) ^ 3 ≤
      (((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) * ((prop38cState a).v / 5)) ^ 3 := by
    have hAm_base := prop38cA_gt_base m
    have h3_1 : ((1 / 8 : ℝ) * (2 : ℝ) ^ m) ^ 3 ≤
        ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hratio_lb 3
    have h3_2 : 5 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m) / 125 ≤ ((prop38cState a).v / 5) ^ 3 := by
      rw [div_pow _ 5 3, show (5 : ℝ) ^ 3 = 125 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm_pos
    have hpow_alg : ((1 / 8 : ℝ) * (2 : ℝ) ^ m) ^ 3 * (5 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m) / 125) =
        (1 / 819200 : ℝ) * (2 : ℝ) ^ m := by
      have h8m : ((2 : ℝ) ^ m) ^ 3 = (8 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num]
      have h84 : (8 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
      rw [mul_pow, h8m]
      calc (1 / 8 : ℝ) ^ 3 * (8 : ℝ) ^ m * (5 * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ m) / 125)
          = (1 / 819200 : ℝ) * ((8 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by ring
        _ = (1 / 819200 : ℝ) * (2 : ℝ) ^ m := by rw [h84]
    have h160 : (1 / 160 : ℝ) ^ 3 ≤ (1 / 819200 : ℝ) * (2 : ℝ) ^ m := by linarith
    have hva_nn : 0 ≤ (prop38cState a).v / 5 := div_nonneg (prop38cState_invariants a).1.le
      (by norm_num)
    rw [mul_pow]
    exact h160.trans (hpow_alg ▸ mul_le_mul h3_1 h3_2 (by positivity)
      (pow_nonneg (div_nonneg (by positivity) (prop38cA_pos (m - 1)).le) 3))
  have hfinal_lb : (1 / 160 : ℝ) ≤
      ((1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m / prop38cA (m - 1)) * ((prop38cState a).v / 5) :=
    le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (div_nonneg (by positivity)
      (prop38cA_pos (m - 1)).le) (div_nonneg (prop38cState_invariants a).1.le (by norm_num)))
      hprod_pow
  have htravel := hfinal_lb.trans (mul_le_mul_of_nonneg_left hv_diff
    (div_nonneg (by positivity) (prop38cA_pos (m - 1)).le))
  exact ⟨a, b, by omega, hab, hnonnull, htravel.trans hsum_step⟩

private lemma prop38c_dir_not_eventually_const (K : ℕ) (d₀ : Bool) :
    ¬ (∀ k ≥ K, (prop38cState k).dir = d₀) := by
  intro hall
  have hsum_dir : ∀ M : ℕ, ∃ b ≥ K,
      (M : ℝ) / 160 ≤ |(prop38cState b).u - (prop38cState K).u| := by
    intro M
    induction M with
    | zero => exact ⟨K, le_rfl, by simp⟩
    | succ M ih =>
      obtain ⟨b₁, hb₁K, hb₁_lb⟩ := ih
      obtain ⟨a, b, hba, hab, _, htr⟩ := prop38c_phase_travel b₁
      have hmono : ∀ p q : ℕ, K ≤ p → p ≤ q →
          (d₀ = true → (prop38cState p).u ≤ (prop38cState q).u) ∧
          (d₀ = false → (prop38cState q).u ≤ (prop38cState p).u) := fun p q hp hpq ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
        clear hpq; induction d with
        | zero => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
        | succ d ihd =>
          have hk_dir := hall (p + d) (by omega)
          have hstep_dir :
              (d₀ = true → (prop38cState (p + d)).u ≤ (prop38cState (p + d + 1)).u) ∧
              (d₀ = false → (prop38cState (p + d + 1)).u ≤ (prop38cState (p + d)).u) := by
            have he_nn : 0 ≤ (prop38cState (p + d)).eps := by
              rw [(prop38cState_invariants (p + d)).2.2.1]; positivity
            have hr_pos : 0 < (prop38cState (p + d)).r := by
              rw [(prop38cState_invariants (p + d)).2.2.2.1]; positivity
            rw [prop38cState_succ]; dsimp only [prop38cStep]
            by_cases hnull : Real.sqrt ((prop38cState (p + d)).eps ^ 2 +
                (prop38cGv (prop38cState (p + d)).v) ^ 2) ≤
                (prop38cState (p + d)).r + (prop38cState (p + d)).eps
            · rw [ite_eq_left hnull]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
            · rw [ite_eq_right hnull]; dsimp only; push Not at hnull
              have hng_gt : (prop38cState (p + d)).eps < Real.sqrt ((prop38cState (p + d)).eps ^ 2 +
                  (prop38cGv (prop38cState (p + d)).v) ^ 2) := by linarith
              have halpha_nn : 0 ≤ (Real.sqrt ((prop38cState (p + d)).eps ^ 2 +
                  (prop38cGv (prop38cState (p + d)).v) ^ 2) - (prop38cState (p + d)).eps) /
                  Real.sqrt ((prop38cState (p + d)).eps ^ 2 +
                    (prop38cGv (prop38cState (p + d)).v) ^ 2) := by positivity
              rw [hk_dir]; cases d₀
              · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  linarith [mul_nonneg halpha_nn he_nn]⟩
              · exact ⟨fun _ ↦ by
                  simp only [↓reduceIte]; linarith [mul_nonneg halpha_nn he_nn],
                  fun h ↦ absurd h (by decide)⟩
          rw [← Nat.add_assoc]
          exact ⟨fun ht ↦ (ihd.1 ht).trans (hstep_dir.1 ht),
            fun hf ↦ (hstep_dir.2 hf).trans (ihd.2 hf)⟩
      have htele_abs : ∑ k ∈ Finset.Ico a b, |(prop38cState (k + 1)).u - (prop38cState k).u| =
          |(prop38cState b).u - (prop38cState a).u| := by
        cases d₀
        · have heq : ∑ k ∈ Finset.Ico a b, |(prop38cState (k + 1)).u - (prop38cState k).u| =
              ∑ k ∈ Finset.Ico a b, ((prop38cState k).u - (prop38cState (k + 1)).u) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_Ico] at hk
              have hle := (hmono k (k + 1) (by omega) (Nat.le_succ k)).2 rfl
              rw [abs_of_nonpos (sub_nonpos.2 hle)]; ring
          rw [heq, osc_sum_Ico_sub_rev (fun k ↦ (prop38cState k).u) hab.le,
            abs_of_nonpos (sub_nonpos.2 ((hmono a b (by omega) hab.le).2 rfl))]; ring
        · have heq : ∑ k ∈ Finset.Ico a b, |(prop38cState (k + 1)).u - (prop38cState k).u| =
              ∑ k ∈ Finset.Ico a b, ((prop38cState (k + 1)).u - (prop38cState k).u) :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_Ico] at hk
              exact abs_of_nonneg (sub_nonneg.2 ((hmono k (k + 1) (by omega)
                (Nat.le_succ k)).1 rfl))
          rw [heq, osc_sum_Ico_sub (fun k ↦ (prop38cState k).u) hab.le,
            abs_of_nonneg (sub_nonneg.2 ((hmono a b (by omega) hab.le).1 rfl))]
      refine ⟨b, by omega, ?_⟩
      have hsplit : |(prop38cState b).u - (prop38cState K).u| =
          |(prop38cState b).u - (prop38cState a).u| + |(prop38cState a).u - (prop38cState b₁).u| +
          |(prop38cState b₁).u - (prop38cState K).u| := by
        cases d₀
        · have h1 := (hmono K b₁ le_rfl hb₁K).2 rfl
          have h2 := (hmono b₁ a hb₁K hba).2 rfl
          have h3 := (hmono a b (by omega) hab.le).2 rfl
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
        · have h1 := (hmono K b₁ le_rfl hb₁K).1 rfl
          have h2 := (hmono b₁ a hb₁K hba).1 rfl
          have h3 := (hmono a b (by omega) hab.le).1 rfl
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
      rw [hsplit, Nat.cast_add, Nat.cast_one, add_div, ← htele_abs]
      linarith [abs_nonneg ((prop38cState a).u - (prop38cState b₁).u)]
  obtain ⟨b, _, hb_lb⟩ := hsum_dir 200
  have hb_u : -(1 / 64 : ℝ) < (prop38cState b).u ∧ (prop38cState b).u < 1 + 1 / 64 := by
    cases hd : (prop38cState b).dir
    · have h := (prop38cState_invariants b).2.2.2.2.2.2 hd; exact ⟨by linarith, h.2⟩
    · have h := (prop38cState_invariants b).2.2.2.2.2.1 hd; exact ⟨h.1, by linarith⟩
  have hK_u : -(1 / 64 : ℝ) < (prop38cState K).u ∧ (prop38cState K).u < 1 + 1 / 64 := by
    cases hd : (prop38cState K).dir
    · have h := (prop38cState_invariants K).2.2.2.2.2.2 hd; exact ⟨by linarith, h.2⟩
    · have h := (prop38cState_invariants K).2.2.2.2.2.1 hd; exact ⟨h.1, by linarith⟩
  have hdiff_lt : |(prop38cState b).u - (prop38cState K).u| < 5 / 4 := by
    rw [abs_lt]; constructor <;> linarith
  norm_num at hb_lb; linarith

private lemma prop38c_hi_lo_inf :
    (∀ N : ℕ, ∃ k ≥ N, (prop38cState k).u ∈ Set.Icc (1 : ℝ) (1 + 1 / 64)) ∧
    (∀ N : ℕ, ∃ k ≥ N, (prop38cState k).u ≤ 0) := by
  classical
  constructor <;> intro N
  · have h1 : ∃ k ≥ N, (prop38cState k).dir = true := by
      by_contra hnone; push Not at hnone
      exact prop38c_dir_not_eventually_const N false fun k hk ↦
        Bool.eq_false_iff.2 (hnone k hk)
    obtain ⟨k₁, hk₁N, hk₁_dir⟩ := h1
    have h2 : ∃ m : ℕ, (prop38cState (k₁ + m)).dir = false := by
      by_contra hnone; push Not at hnone
      exact prop38c_dir_not_eventually_const k₁ true fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact Bool.eq_true_of_not_eq_false (hnone m)
    let m := Nat.find h2
    have hm_pos : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
      have hs := Nat.find_spec h2
      change (prop38cState (k₁ + m)).dir = false at hs
      rw [hm0, add_zero, hk₁_dir] at hs; exact absurd hs (by decide)
    have hprev : (prop38cState (k₁ + (m - 1))).dir = true := by
      by_contra hf
      exact Nat.find_min h2 (by omega : m - 1 < m) (Bool.eq_false_iff.2 hf)
    have hnext : (prop38cState (k₁ + (m - 1) + 1)).dir = false := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hm_pos]; exact Nat.find_spec h2
    have hle_ub := ((prop38cState_invariants (k₁ + (m - 1) + 1)).2.2.2.2.2.2 hnext).2
    have hnot_lt : ¬ (prop38cState (k₁ + (m - 1) + 1)).u < 1 := by
      intro hlt
      rw [prop38cState_succ] at hnext hlt; dsimp only [prop38cStep] at hnext hlt
      by_cases hnull : Real.sqrt ((prop38cState (k₁ + (m - 1))).eps ^ 2 +
          (prop38cGv (prop38cState (k₁ + (m - 1))).v) ^ 2) ≤
          (prop38cState (k₁ + (m - 1))).r + (prop38cState (k₁ + (m - 1))).eps
      · rw [ite_eq_left hnull] at hnext; exact absurd (hprev ▸ hnext) (by decide)
      · rw [ite_eq_right hnull] at hnext hlt
        dsimp only at hnext hlt
        rw [hprev] at hnext hlt
        simp only [↓reduceIte] at hnext hlt
        rw [ite_eq_left hlt] at hnext; exact absurd hnext (by decide)
    exact ⟨k₁ + (m - 1) + 1, by omega, ⟨not_lt.1 hnot_lt, hle_ub.le⟩⟩
  · have h1 : ∃ k ≥ N, (prop38cState k).dir = false := by
      by_contra hnone; push Not at hnone
      exact prop38c_dir_not_eventually_const N true fun k hk ↦
        Bool.eq_true_of_not_eq_false (hnone k hk)
    obtain ⟨k₁, hk₁N, hk₁_dir⟩ := h1
    have h2 : ∃ m : ℕ, (prop38cState (k₁ + m)).dir = true := by
      by_contra hnone; push Not at hnone
      exact prop38c_dir_not_eventually_const k₁ false fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact Bool.eq_false_iff.2 (hnone m)
    let m := Nat.find h2
    have hm_pos : 0 < m := by
      refine Nat.pos_of_ne_zero fun hm0 ↦ ?_
      have hs := Nat.find_spec h2
      change (prop38cState (k₁ + m)).dir = true at hs
      rw [hm0, add_zero, hk₁_dir] at hs; exact absurd hs (by decide)
    have hprev : (prop38cState (k₁ + (m - 1))).dir = false := by
      by_contra ht
      exact Nat.find_min h2 (by omega : m - 1 < m) (Bool.eq_true_of_not_eq_false ht)
    have hnext : (prop38cState (k₁ + (m - 1) + 1)).dir = true := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hm_pos]; exact Nat.find_spec h2
    have hle0 : (prop38cState (k₁ + (m - 1) + 1)).u ≤ 0 := by
      by_contra hgt; push Not at hgt
      rw [prop38cState_succ] at hnext hgt; dsimp only [prop38cStep] at hnext hgt
      by_cases hnull : Real.sqrt ((prop38cState (k₁ + (m - 1))).eps ^ 2 +
          (prop38cGv (prop38cState (k₁ + (m - 1))).v) ^ 2) ≤
          (prop38cState (k₁ + (m - 1))).r + (prop38cState (k₁ + (m - 1))).eps
      · rw [ite_eq_left hnull] at hnext; exact absurd (hprev ▸ hnext) (by decide)
      · rw [ite_eq_right hnull] at hnext hgt
        dsimp only at hnext hgt
        rw [hprev] at hnext hgt
        simp only [Bool.false_eq_true, ↓reduceIte] at hnext hgt
        rw [ite_eq_right (not_le_of_gt hgt)] at hnext; exact absurd hnext (by decide)
    exact ⟨k₁ + (m - 1) + 1, by omega, hle0⟩

/-- Explicit 2D KL counterexample showing `S.theta ≤ S.mu` is necessary for full-sequence
convergence (`convergence_irg_kl`) in `Proposition 3.8` (`\label{convergence IRG KL}`,
`main.tex:593-602`), even with `S.eps 0 ≤ S.r 0` and infinitely many null and non-null steps. -/
theorem prop38_theta_gt_mu_divergent_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S : InexactZeroScheme (gradient f))
      (xBar : EuclideanSpace ℝ (Fin 2)),
      SatisfiesDescent f 1 ∧ (∀ k : ℕ, S.t k ∈ Set.Icc (1 : ℝ) 1) ∧ (1 : ℝ) < 2 / 1 ∧
      S.eps 0 ≤ S.r 0 ∧ ¬ (S.theta ≤ S.mu) ∧
      (nullIterSet S.x)ᶜ.Infinite ∧ (nullIterSet S.x).Infinite ∧
      xBar ∈ Optimization.clusterSet S.x ∧
      HasKLPropertyAt (fun x ↦ (f x : EReal)) xBar ∧
      ¬ Tendsto S.x atTop (𝓝 xBar) := by
  let I : Set ℕ := {k : ℕ | (prop38cState k).u ∈ Set.Icc (1 : ℝ) (1 + 1 / 64)}
  have hI_inf : I.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
    obtain ⟨k, _, hk_mem⟩ := prop38c_hi_lo_inf.1 (N + 1)
    exact ⟨k, hk_mem, by omega⟩
  let φ : ℕ → ℕ := Nat.nth (· ∈ I)
  have hφ_mem : ∀ m : ℕ, (prop38cState (φ m)).u ∈ Set.Icc (1 : ℝ) (1 + 1 / 64) := fun m ↦
    Nat.nth_mem_of_infinite hI_inf m
  have hφ_lim : Tendsto φ atTop atTop := (Nat.nth_strictMono hI_inf).tendsto_atTop
  have hcl_nonempty := Optimization.clusterSet_nonempty_of_isCompact
    (isCompact_Icc (a := (1 : ℝ)) (b := 1 + 1 / 64)) (Eventually.of_forall hφ_mem)
  obtain ⟨uBar, huBar_cl⟩ := hcl_nonempty
  have huBar_mem : uBar ∈ Set.Icc (1 : ℝ) (1 + 1 / 64) :=
    Optimization.clusterSet_subset_of_eventually_mem isClosed_Icc (Eventually.of_forall hφ_mem)
      huBar_cl
  let xBar : EuclideanSpace ℝ (Fin 2) := !₂[uBar, 0]
  have hxBar_cl : xBar ∈ Optimization.clusterSet prop38cScheme.x := by
    rw [Optimization.mem_clusterSet_iff, mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 hs
    rw [frequently_atTop]; intro N
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.1 prop38c_v_tendsto_zero (δ / 2) (half_pos hδ_pos)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (hφ_lim.eventually (eventually_ge_atTop (max N M₁)))
    obtain ⟨m, hmM₂, hm_ball⟩ := frequently_atTop.1
      ((Optimization.mem_clusterSet_iff.1 huBar_cl).frequently
        (Metric.ball_mem_nhds uBar (half_pos hδ_pos))) M₂
    have hφm_ge := hM₂ m hmM₂
    refine ⟨φ m, (le_max_left N M₁).trans hφm_ge, hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hv_dist := hM₁ (φ m) ((le_max_right N M₁).trans hφm_ge)
    rw [Real.dist_eq, sub_zero] at hv_dist
    have hu_dist : |(prop38cState (φ m)).u - uBar| < δ / 2 := by
      simpa [Real.dist_eq] using hm_ball
    change ‖(!₂[(prop38cState (φ m)).u, (prop38cState (φ m)).v] : EuclideanSpace ℝ (Fin 2)) -
        !₂[uBar, 0]‖ < δ
    rw [show (!₂[(prop38cState (φ m)).u, (prop38cState (φ m)).v] :
          EuclideanSpace ℝ (Fin 2)) - !₂[uBar, 0] =
        !₂[(prop38cState (φ m)).u - uBar, (prop38cState (φ m)).v] by
      ext i; fin_cases i <;> simp, osc_eucl2_norm_pair]
    have hsq : ((prop38cState (φ m)).u - uBar) ^ 2 + (prop38cState (φ m)).v ^ 2 < δ ^ 2 := by
      have h1 := sq_lt_sq' (abs_lt.1 hu_dist).1 (abs_lt.1 hu_dist).2
      have h2 := sq_lt_sq' (abs_lt.1 hv_dist).1 (abs_lt.1 hv_dist).2
      nlinarith
    exact Real.sqrt_lt' hδ_pos |>.2 hsq
  have hnot_lim : ¬ Tendsto prop38cScheme.x atTop (𝓝 xBar) := by
    intro hlim
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hlim (Metric.ball_mem_nhds xBar (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨k, hkN, hk_le0⟩ := prop38c_hi_lo_inf.2 N
    have hball := hN k hkN
    rw [Metric.mem_ball, dist_eq_norm] at hball
    have hcoord : |prop38cScheme.x k 0 - xBar 0| ≤ ‖prop38cScheme.x k - xBar‖ := by
      have hsq : (prop38cScheme.x k 0 - xBar 0) ^ 2 ≤ ‖prop38cScheme.x k - xBar‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply]
        linarith [sq_nonneg (prop38cScheme.x k 1 - xBar 1)]
      exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    change |(prop38cState k).u - uBar| ≤ ‖prop38cScheme.x k - xBar‖ at hcoord
    have hu1 : 1 ≤ uBar := huBar_mem.1
    rw [abs_of_nonpos (by linarith)] at hcoord; linarith
  exact ⟨prop38cF, prop38cScheme, xBar, prop38cF_desc, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    by norm_num, le_rfl, by dsimp [prop38cScheme]; norm_num, prop38c_nonnull_inf,
    prop38c_null_inf, hxBar_cl, prop38cF_kl_at uBar, hnot_lim⟩

end Papers.arxiv_2307_15596
