module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Hyeong Lee, "Chemical Integration of
   ODEs using Idealized Abstract Solutions", arXiv:2301.09987 (v1),
   https://arxiv.org/abs/2301.09987v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09987.KineticTransformations
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tikhonov Singular Perturbation Theory and Callback-Free QSST Equivalence

Formalizes Tikhonov's singular perturbation theorem for two-timescale nonautonomous ODEs and the
unconditional, callback-free asymptotic equivalence of `Ψ_QSST` as `μ ↓ 0` (`arXiv:2301.09987v1`).

## Main declarations

- `euclidNorm`, `euclidDist`, `tikhonov_fast_layer_bound`, `tikhonov_slow_perturbation_bound`.
- `tikhonov_asymptotic_equivalence`: existence, uniqueness, and `O(μ)` slow/fast convergence.
- `qsst_fast_nonneg_along_solution`, `qsst_asymptotic_equivalence`: callback-free QSST limit.
- `qsstLinearDecayPoly`, `not_isKineticPolyField_qsstLinearDecayPoly`,
  `qsst_linearDecay_asymptotic_witness`: non-vacuity witness on `ẋ = -1`.

## Source correspondence

- `appendix2.tex` (, lines
  17–43): `tikhonov_fast_layer_bound`, `tikhonov_slow_perturbation_bound`,
  `tikhonov_asymptotic_equivalence`.
- `chapter2.tex` (, lines 177–182) and
  `appendix2.tex` (, lines 48–124):
  `qsst_fast_nonneg_along_solution`, `qsst_asymptotic_equivalence`,
  `qsst_linearDecay_asymptotic_witness`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MvPolynomial ODE Set
open scoped NNReal Topology

namespace Papers.arxiv_2301_09987

/-! ## 1. Euclidean `ℓ²` Geometry and Two-Timescale Differential Inequalities -/

section LayerBounds

/-- Euclidean `ℓ²` norm `√(∑ i, (u i)²)` on a finite coordinate space `ι → ℝ`. -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (u i) ^ 2)

/-- Unfolding lemma for `euclidNorm`. -/
theorem euclidNorm_def {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    euclidNorm u = Real.sqrt (∑ i : ι, (u i) ^ 2) := by rfl

/-- Euclidean `ℓ²` distance `√(∑ i, (u i - v i)²)` on a finite coordinate space `ι → ℝ`. -/
noncomputable def euclidDist {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, (u i - v i) ^ 2)

/-- Unfolding lemma for `euclidDist`. -/
theorem euclidDist_def {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidDist u v = Real.sqrt (∑ i : ι, (u i - v i) ^ 2) := by rfl

@[simp] theorem euclidNorm_zero {ι : Type*} [Fintype ι] : euclidNorm (0 : ι → ℝ) = 0 := by
  simp [euclidNorm]

@[simp] theorem euclidDist_self {ι : Type*} [Fintype ι] (u : ι → ℝ) : euclidDist u u = 0 := by
  simp [euclidDist]

private lemma toLp_norm {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖WithLp.toLp 2 u‖ = euclidNorm u := by
  rw [PiLp.norm_eq_of_L2, euclidNorm_def]; simp [Real.norm_eq_abs, sq_abs]

private lemma toLp_dist {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) = euclidDist u v := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, toLp_norm, euclidDist_def, euclidNorm_def]; rfl

private lemma euclidDist_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidDist u v = euclidDist v u := by
  simpa only [toLp_dist] using dist_comm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma abs_sub_le_euclidDist {ι : Type*} [Fintype ι] (u v : ι → ℝ) (i : ι) :
    |u i - v i| ≤ euclidDist u v := by
  rw [← Real.sqrt_sq_eq_abs, euclidDist_def]
  exact Real.sqrt_le_sqrt
    (single_le_sum (f := fun j ↦ (u j - v j) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))

private lemma norm_sub_le_euclidDist {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    ‖u - v‖ ≤ euclidDist u v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
    have h := abs_sub_le_euclidDist u v i; rwa [← Real.norm_eq_abs] at h

private lemma norm_le_euclidNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ‖u‖ ≤ euclidNorm u := by
  simpa [euclidDist_def, euclidNorm_def] using norm_sub_le_euclidDist u 0

private lemma euclidDist_le_sqrt_card_mul_norm_sub {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidDist u v ≤ Real.sqrt (Fintype.card ι) * ‖u - v‖ := by
  rw [euclidDist_def, ← Real.sqrt_sq (norm_nonneg (u - v)), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : ι, (u i - v i) ^ 2
      ≤ ∑ _i : ι, ‖u - v‖ ^ 2 := sum_le_sum fun i _ ↦ by
        rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) i
    _ = ↑(Fintype.card ι) * ‖u - v‖ ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]

private lemma euclidNorm_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    euclidNorm u ≤ Real.sqrt (Fintype.card ι) * ‖u‖ := by
  simpa [euclidDist_def, euclidNorm_def] using euclidDist_le_sqrt_card_mul_norm_sub u 0

private lemma abs_sum_mul_le_euclidNorm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |∑ i : ι, u i * v i| ≤ euclidNorm u * euclidNorm v := by
  rw [← Real.sqrt_sq_eq_abs, euclidNorm_def, euclidNorm_def,
    ← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq univ u v)

private lemma euclidNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (u : ι → ℝ) :
    euclidNorm (c • u) = |c| * euclidNorm u := by
  simpa only [← toLp_norm, WithLp.toLp_smul, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 u)

private lemma euclidNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  simpa only [← toLp_norm, WithLp.toLp_add] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private lemma euclidDist_triangle {ι : Type*} [Fintype ι] (u v w : ι → ℝ) :
    euclidDist u w ≤ euclidDist u v + euclidDist v w := by
  simpa only [toLp_dist] using dist_triangle (WithLp.toLp 2 u) (WithLp.toLp 2 v) (WithLp.toLp 2 w)

private lemma abs_euclidNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |euclidNorm u - euclidNorm v| ≤ euclidDist u v := by
  rw [← toLp_norm, ← toLp_norm, ← toLp_dist, dist_eq_norm]; exact abs_norm_sub_norm_le _ _

private lemma continuousOn_sqrt_sum_sq_add {ι : Type*} [Fintype ι] (δ : ℝ)
    {a b : ℝ → ι → ℝ} {s : Set ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun t ↦ Real.sqrt (∑ i : ι, (a t i - b t i) ^ 2 + δ ^ 2)) s := by
  have hc (i : ι) : ContinuousOn (fun t ↦ (a t i - b t i) ^ 2) s :=
    (((continuous_apply i).comp_continuousOn ha).sub
      ((continuous_apply i).comp_continuousOn hb)).pow 2
  fun_prop

private lemma hasDerivAt_sqrt_sum_sq_add {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    {a b a' b' : ℝ → ι → ℝ} {s : ℝ}
    (ha : ∀ i, HasDerivAt (fun τ ↦ a τ i) (a' s i) s)
    (hb : ∀ i, HasDerivAt (fun τ ↦ b τ i) (b' s i) s) :
    HasDerivAt (fun τ ↦ Real.sqrt (∑ i : ι, (a τ i - b τ i) ^ 2 + δ ^ 2))
      ((∑ i : ι, (a s i - b s i) * (a' s i - b' s i)) /
        Real.sqrt (∑ i : ι, (a s i - b s i) ^ 2 + δ ^ 2)) s := by
  have hS : HasDerivAt (fun τ ↦ ∑ i : ι, (a τ i - b τ i) ^ 2)
      (∑ i : ι, 2 * (a s i - b s i) * (a' s i - b' s i)) s :=
    HasDerivAt.fun_sum fun i _ ↦ by
      convert ((ha i).sub (hb i)).pow 2 using 1; dsimp only [Pi.sub_apply]; ring
  convert (hS.add_const (δ ^ 2)).sqrt (by positivity) using 1
  rw [show (∑ i : ι, 2 * (a s i - b s i) * (a' s i - b' s i)) =
    2 * ∑ i : ι, (a s i - b s i) * (a' s i - b' s i) by rw [mul_sum]; congr 1; ext; ring,
    mul_div_mul_left _ _ two_ne_zero]

/-- **Tikhonov fast boundary-layer estimate**: if `y` solves `μ ẏ_j = g_j(t)` and `q` is a `C¹`
moving equilibrium reference satisfying `∑ j, (y_j - q_j) g_j ≤ -κ ∑ j, (y_j - q_j)²` and
`‖q'(t)‖₂ ≤ M_q` on `(t₀, T)`, then
`‖y(t) - q(t)‖₂ ≤ ‖y(t₀) - q(t₀)‖₂ exp(-κ(t - t₀)/μ) + (M_q / κ) μ` for all `t ∈ [t₀, T]`. -/
theorem tikhonov_fast_layer_bound {ι_y : Type*} [Fintype ι_y]
    {t₀ T μ κ M_q : ℝ} (hμ : 0 < μ) (hκ : 0 < κ) (hMq : 0 ≤ M_q)
    {y q g_val q' : ℝ → ι_y → ℝ}
    (hy_cont : ContinuousOn y (Icc t₀ T)) (hq_cont : ContinuousOn q (Icc t₀ T))
    (hy_deriv : ∀ t ∈ Ioo t₀ T, ∀ j, HasDerivAt (fun s ↦ y s j) (g_val t j / μ) t)
    (hq_deriv : ∀ t ∈ Ioo t₀ T, ∀ j, HasDerivAt (fun s ↦ q s j) (q' t j) t)
    (hdiss : ∀ t ∈ Ioo t₀ T,
      ∑ j, (y t j - q t j) * g_val t j ≤ -κ * ∑ j, (y t j - q t j) ^ 2)
    (hq'_bound : ∀ t ∈ Ioo t₀ T, Real.sqrt (∑ j, (q' t j) ^ 2) ≤ M_q) :
    ∀ t ∈ Icc t₀ T, Real.sqrt (∑ j, (y t j - q t j) ^ 2) ≤
      Real.sqrt (∑ j, (y t₀ j - q t₀ j) ^ 2) * Real.exp (-κ * (t - t₀) / μ) +
        (M_q / κ) * μ := by
  intro t ht; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let S : ℝ → ℝ := fun s ↦ ∑ j : ι_y, (y s j - q s j) ^ 2
  let V : ℝ → ℝ := fun s ↦ Real.sqrt (S s + δ ^ 2)
  let C_δ : ℝ := δ + (M_q / κ) * μ; let E : ℝ → ℝ := fun s ↦ Real.exp (κ * (s - t₀) / μ)
  have hV_ge (s : ℝ) : δ ≤ V s := (Real.sqrt_sq hδ.le).symm ▸ Real.sqrt_le_sqrt
    (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hV_pos (s : ℝ) : 0 < V s := hδ.trans_le (hV_ge s)
  have hIcc : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    ((show Continuous E by fun_prop).continuousOn.mul
      ((continuousOn_sqrt_sum_sq_add δ (hy_cont.mono hIcc) (hq_cont.mono hIcc)).sub
        continuousOn_const))
    (f' := fun s ↦ E s * ((κ / μ) * (V s - C_δ) +
      (∑ j : ι_y, (y s j - q s j) * (g_val s j / μ - q' s j)) / V s))
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have hsT : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hE : HasDerivAt E (E s * (κ / μ)) s :=
        (by simpa [mul_div_assoc] using (((hasDerivAt_id s).sub_const t₀).const_mul κ).div_const μ
          : HasDerivAt (fun τ ↦ κ * (τ - t₀) / μ) (κ / μ) s).exp
      convert (hE.mul ((hasDerivAt_sqrt_sum_sq_add hδ (a := y) (b := q)
        (a' := fun τ j ↦ g_val τ j / μ) (b' := q') (fun j ↦ hy_deriv s hsT j)
        (fun j ↦ hq_deriv s hsT j)).sub_const C_δ)).hasDerivWithinAt using 1; ring)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have hsT : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hsp : ∑ j : ι_y, (y s j - q s j) * (g_val s j / μ - q' s j) =
          (∑ j, (y s j - q s j) * g_val s j) / μ - ∑ j, (y s j - q s j) * q' s j := by
        rw [sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      have hVS : V s ^ 2 = S s + δ ^ 2 := Real.sq_sqrt (by positivity)
      have : δ ^ 2 ≤ δ * V s := by nlinarith [hV_ge s]
      have hg : (∑ j, (y s j - q s j) * g_val s j) / μ ≤
          -(κ / μ) * V s ^ 2 + (κ / μ) * δ * V s := by
        have := div_le_div_of_nonneg_right (hdiss s hsT) hμ.le
        have := div_nonneg hκ.le hμ.le; nlinarith [show -κ * S s / μ = -(κ / μ) * S s by ring]
      have hq : -(∑ j, (y s j - q s j) * q' s j) ≤ M_q * V s :=
        ((neg_le_abs _).trans (abs_sum_mul_le_euclidNorm_mul _ _)).trans <|
          (mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ)))
            (hq'_bound s hsT) (Real.sqrt_nonneg _) (hV_pos s).le).trans_eq (mul_comm _ _)
      have hd : (∑ j, (y s j - q s j) * (g_val s j / μ - q' s j)) / V s ≤
          -(κ / μ) * V s + ((κ / μ) * δ + M_q) := by rw [div_le_iff₀ (hV_pos s), hsp]; nlinarith
      have hC : (κ / μ) * C_δ = (κ / μ) * δ + M_q := by dsimp only [C_δ]; field_simp
      linarith)
  have hVt : V t - C_δ ≤ (V t₀ - C_δ) * Real.exp (-κ * (t - t₀) / μ) := by
    have hanti' : E t * (V t - C_δ) ≤ E t₀ * (V t₀ - C_δ) :=
      hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    have hmul := mul_le_mul_of_nonneg_right hanti' (Real.exp_pos (-κ * (t - t₀) / μ)).le
    have h1 : E t * Real.exp (-κ * (t - t₀) / μ) = 1 := by
      dsimp only [E]; rw [← Real.exp_add, show κ * (t - t₀) / μ + -κ * (t - t₀) / μ = 0 by ring,
        Real.exp_zero]
    rw [show E t₀ = 1 by simp [E], one_mul] at hmul; rwa [mul_right_comm, h1, one_mul] at hmul
  have hexp_le : Real.exp (-κ * (t - t₀) / μ) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
      (sub_nonneg.mpr ht.1)) hμ.le)
  have hC_nn : 0 ≤ C_δ := by dsimp only [C_δ]; positivity
  have hVt₀ : V t₀ ≤ Real.sqrt (S t₀) + δ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (S t₀) + δ)]
    exact Real.sqrt_le_sqrt (by
      have := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ S t₀)
      nlinarith [Real.sqrt_nonneg (S t₀)])
  have hSt : Real.sqrt (S t) ≤ V t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  have : 0 < Real.exp (-κ * (t - t₀) / μ) := Real.exp_pos _
  nlinarith [show δ + C_δ = (M_q / κ) * μ + ε by dsimp only [C_δ, δ]; ring]

/-- **Tikhonov slow perturbation estimate**: if `x(t₀) = xStar(t₀)` and the slow velocity mismatch
satisfies `‖x'(t) - xStar'(t)‖₂ ≤ L_x ‖x(t) - xStar(t)‖₂ + L_y (B₀ exp(-κ(t - t₀)/μ) + E_fast)` on
`(t₀, T)`, then `‖x(t) - xStar(t)‖₂ ≤ L_y exp(L_x(T - t₀)) ((B₀ / κ) μ + (T - t₀) E_fast)` on
`[t₀, T]`. -/
theorem tikhonov_slow_perturbation_bound {ι_x : Type*} [Fintype ι_x]
    {t₀ T L_x L_y B₀ κ μ E_fast : ℝ}
    (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hB₀ : 0 ≤ B₀) (hκ : 0 < κ) (hμ : 0 < μ) (hE : 0 ≤ E_fast)
    {x xStar x' xStar' : ℝ → ι_x → ℝ}
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hxStar_cont : ContinuousOn xStar (Icc t₀ T))
    (hinit : x t₀ = xStar t₀)
    (hx_deriv : ∀ t ∈ Ioo t₀ T, ∀ i, HasDerivAt (fun s ↦ x s i) (x' t i) t)
    (hxStar_deriv : ∀ t ∈ Ioo t₀ T, ∀ i, HasDerivAt (fun s ↦ xStar s i) (xStar' t i) t)
    (hbound : ∀ t ∈ Ioo t₀ T, Real.sqrt (∑ i, (x' t i - xStar' t i) ^ 2) ≤
      L_x * Real.sqrt (∑ i, (x t i - xStar t i) ^ 2) +
        L_y * (B₀ * Real.exp (-κ * (t - t₀) / μ) + E_fast)) :
    ∀ t ∈ Icc t₀ T, Real.sqrt (∑ i, (x t i - xStar t i) ^ 2) ≤
      L_y * Real.exp (L_x * (T - t₀)) * ((B₀ / κ) * μ + (T - t₀) * E_fast) := by
  intro t ht; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set K_exp : ℝ := Real.exp (L_x * (T - t₀)); have hK_pos : 0 < K_exp := Real.exp_pos _
  set δ : ℝ := ε / K_exp; have hδ : 0 < δ := div_pos hε hK_pos
  set α : ℝ := L_x + κ / μ; have hκμ : 0 < κ / μ := div_pos hκ hμ
  have hα : 0 < α := add_pos_of_nonneg_of_pos hLx hκμ
  let D : ℝ → ℝ := fun s ↦ ∑ i : ι_x, (x s i - xStar s i) ^ 2
  let U : ℝ → ℝ := fun s ↦ Real.sqrt (D s + δ ^ 2)
  let F : ℝ → ℝ := fun s ↦ Real.exp (-L_x * (s - t₀))
  let P_a : ℝ → ℝ := fun s ↦ -(L_y * B₀ / α) * Real.exp (-α * (s - t₀)) + L_y * E_fast * (s - t₀)
  have hU_pos (s : ℝ) : 0 < U s := hδ.trans_le ((Real.sqrt_sq hδ.le).symm ▸
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hIcc : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc_right ht.2
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    (((show Continuous F by fun_prop).continuousOn.mul
      (continuousOn_sqrt_sum_sq_add δ (hx_cont.mono hIcc) (hxStar_cont.mono hIcc))).sub
      (show Continuous P_a by fun_prop).continuousOn)
    (f' := fun s ↦ F s * ((∑ i, (x s i - xStar s i) * (x' s i - xStar' s i)) / U s -
      L_x * U s) - (L_y * B₀ * Real.exp (-α * (s - t₀)) + L_y * E_fast))
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have hsT : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hFd : HasDerivAt F (F s * (-L_x)) s :=
        (by simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-L_x)
          : HasDerivAt (fun τ ↦ -L_x * (τ - t₀)) (-L_x) s).exp
      have hPd : HasDerivAt P_a (L_y * B₀ * Real.exp (-α * (s - t₀)) + L_y * E_fast) s := by
        have h1 : HasDerivAt (fun τ ↦ -α * (τ - t₀)) (-α) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-α)
        have h2 : HasDerivAt (fun τ ↦ L_y * E_fast * (τ - t₀)) (L_y * E_fast) s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (L_y * E_fast)
        convert (h1.exp.const_mul (-(L_y * B₀ / α))).add h2 using 1; field_simp [hα.ne']
      convert ((hFd.mul (hasDerivAt_sqrt_sum_sq_add hδ (fun i ↦ hx_deriv s hsT i)
        (fun i ↦ hxStar_deriv s hsT i))).sub hPd).hasDerivWithinAt using 1; ring)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; have hsT : s ∈ Ioo t₀ T := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hDU : Real.sqrt (D s) ≤ U s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      have hcs := (le_abs_self _).trans (abs_sum_mul_le_euclidNorm_mul
        (fun i ↦ x s i - xStar s i) (fun i ↦ x' s i - xStar' s i))
      have hU' : (∑ i, (x s i - xStar s i) * (x' s i - xStar' s i)) / U s ≤
          L_x * U s + L_y * (B₀ * Real.exp (-κ * (s - t₀) / μ) + E_fast) :=
        ((div_le_iff₀ (hU_pos s)).mpr (hcs.trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hDU (Real.sqrt_nonneg _)))).trans
          ((hbound s hsT).trans (add_le_add_left (mul_le_mul_of_nonneg_left hDU hLx) _))
      have hFl : F s ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLx) (sub_nonneg.mpr hs.1.le))
      have hFe : F s * Real.exp (-κ * (s - t₀) / μ) = Real.exp (-α * (s - t₀)) := by
        dsimp only [F, α]; rw [← Real.exp_add]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hU')
        (Real.exp_pos (-L_x * (s - t₀))).le
      calc _ ≤ F s * (L_y * (B₀ * Real.exp (-κ * (s - t₀) / μ) + E_fast)) -
              (L_y * B₀ * Real.exp (-α * (s - t₀)) + L_y * E_fast) := sub_le_sub_right h1 _
        _ = L_y * E_fast * (F s - 1) := by
              rw [show F s * (L_y * (B₀ * Real.exp (-κ * (s - t₀) / μ) + E_fast)) =
                L_y * B₀ * (F s * Real.exp (-κ * (s - t₀) / μ)) + L_y * E_fast * F s by ring,
                hFe]; ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hLy hE) (sub_nonpos.mpr hFl))
  have hZt' : F t * U t - P_a t ≤ F t₀ * U t₀ - P_a t₀ := hanti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  have hα_le : L_y * B₀ / α ≤ L_y * (B₀ / κ) * μ :=
    (div_le_div_of_nonneg_left (mul_nonneg hLy hB₀) hκμ (le_add_of_nonneg_left hLx)).trans_eq
      (by field_simp [hκ.ne', hμ.ne'])
  have hFU : F t * U t ≤ δ + L_y * ((B₀ / κ) * μ + (T - t₀) * E_fast) := by
    rw [show U t₀ = δ by simp [U, D, hinit, Real.sqrt_sq hδ.le],
      show F t₀ = 1 by simp [F], one_mul, show P_a t₀ = -(L_y * B₀ / α) by simp [P_a]] at hZt'
    dsimp only [P_a] at hZt'
    have : 0 ≤ (L_y * B₀ / α) * Real.exp (-α * (t - t₀)) := by positivity
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) (mul_nonneg hLy hE); linarith
  have hUt : U t ≤ Real.exp (L_x * (t - t₀)) * (δ + L_y * ((B₀ / κ) * μ + (T - t₀) * E_fast)) := by
    have hmul := mul_le_mul_of_nonneg_left hFU (Real.exp_pos (L_x * (t - t₀))).le
    have hc : Real.exp (L_x * (t - t₀)) * F t = 1 := by
      dsimp only [F]; rw [← Real.exp_add, show L_x * (t - t₀) + -L_x * (t - t₀) = 0 by ring,
        Real.exp_zero]
    rwa [← mul_assoc, hc, one_mul] at hmul
  have hexp_mono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hLx)
  have hrhs : 0 ≤ δ + L_y * ((B₀ / κ) * μ + (T - t₀) * E_fast) := by
    have : 0 ≤ T - t₀ := sub_nonneg.mpr (ht.1.trans ht.2); positivity
  calc Real.sqrt (D t) ≤ U t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    _ ≤ K_exp * (δ + L_y * ((B₀ / κ) * μ + (T - t₀) * E_fast)) :=
        hUt.trans (mul_le_mul_of_nonneg_right hexp_mono hrhs)
    _ = L_y * K_exp * ((B₀ / κ) * μ + (T - t₀) * E_fast) + ε := by
        rw [mul_add, mul_div_cancel₀ ε hK_pos.ne']; ring

end LayerBounds

/-! ## 2. General Tikhonov Singular Perturbation Theorem -/

section TikhonovTheorem

private noncomputable def radCoef {ι : Type*} [Fintype ι] (R : ℝ) (v : ι → ℝ) : ℝ :=
  if euclidNorm v ≤ R then 1 else R / euclidNorm v

private noncomputable def radRetract {ι : Type*} [Fintype ι] (R : ℝ) (v : ι → ℝ) : ι → ℝ :=
  radCoef R v • v

private lemma euclidNorm_radRetract_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    (v : ι → ℝ) : euclidNorm (radRetract R v) ≤ R := by
  by_cases hv : euclidNorm v ≤ R
  · simp [radRetract, radCoef, hv]
  · have hv_pos : 0 < euclidNorm v := hR.trans (not_le.mp hv)
    simp [radRetract, radCoef, hv, euclidNorm_smul, abs_of_nonneg (div_nonneg hR.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']

private lemma euclidDist_radRetract_le {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R)
    (u v : ι → ℝ) : euclidDist (radRetract R u) (radRetract R v) ≤ 2 * euclidDist u v := by
  have hdec : radRetract R u - radRetract R v =
      radCoef R u • (u - v) + (radCoef R u - radCoef R v) • v := by
    ext i; simp only [radRetract, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcle (w : ι → ℝ) : 0 ≤ radCoef R w ∧ radCoef R w ≤ 1 := by
    by_cases hw : euclidNorm w ≤ R
    · simp [radCoef, hw]
    · have hw_p : 0 < euclidNorm w := hR.trans (not_le.mp hw)
      exact ⟨by simp only [radCoef, hw, ↓reduceIte]; exact div_nonneg hR.le hw_p.le, by
        simp only [radCoef, hw, ↓reduceIte]; exact (div_le_one hw_p).mpr (not_le.mp hw).le⟩
  have ht1 : euclidNorm (radCoef R u • (u - v)) ≤ euclidDist u v := by
    rw [euclidNorm_smul, abs_of_nonneg (hcle u).1]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hcle u).2
  have ht2 : euclidNorm ((radCoef R u - radCoef R v) • v) ≤ euclidDist u v := by
    rw [euclidNorm_smul]
    have hnd : |euclidNorm u - euclidNorm v| ≤ euclidDist u v := abs_euclidNorm_sub_le u v
    by_cases hu : euclidNorm u ≤ R <;> by_cases hv : euclidNorm v ≤ R
    · simp only [radCoef, hu, hv, ↓reduceIte, sub_self, abs_zero, zero_mul]
      exact Real.sqrt_nonneg _
    · have hv_p : 0 < euclidNorm v := hR.trans (not_le.mp hv)
      have h1 : |1 - R / euclidNorm v| = 1 - R / euclidNorm v :=
        abs_of_nonneg (sub_nonneg.mpr ((div_le_one hv_p).mpr (not_le.mp hv).le))
      simp only [radCoef, hu, hv, ↓reduceIte, h1]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hv_p.ne']
      linarith [(le_abs_self (euclidNorm v - euclidNorm u)).trans (abs_euclidNorm_sub_le v u),
        euclidDist_comm v u]
    · have hu_p : 0 < euclidNorm u := hR.trans (not_le.mp hu)
      have h1 : |R / euclidNorm u - 1| = 1 - R / euclidNorm u := by
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr ((div_le_one hu_p).mpr (not_le.mp hu).le))
      simp only [radCoef, hu, hv, ↓reduceIte, h1]
      have hmul : (1 - R / euclidNorm u) * euclidNorm v ≤ (1 - R / euclidNorm u) * euclidNorm u :=
        mul_le_mul_of_nonneg_left (hv.trans (not_le.mp hu).le)
          (sub_nonneg.mpr ((div_le_one hu_p).mpr (not_le.mp hu).le))
      rw [sub_mul, sub_mul, one_mul, one_mul, div_mul_cancel₀ _ hu_p.ne'] at hmul
      linarith [(le_abs_self (euclidNorm u - euclidNorm v)).trans hnd]
    · have hu_p : 0 < euclidNorm u := hR.trans (not_le.mp hu)
      have hv_p : 0 < euclidNorm v := hR.trans (not_le.mp hv)
      simp only [radCoef, hu, hv, ↓reduceIte]
      have hv_abs : |euclidNorm v| = euclidNorm v := abs_of_nonneg hv_p.le
      rw [← hv_abs, ← abs_mul, hv_abs, show (R / euclidNorm u - R / euclidNorm v) * euclidNorm v =
        (R / euclidNorm u) * (euclidNorm v - euclidNorm u) by field_simp, abs_mul,
        abs_of_nonneg (div_nonneg hR.le hu_p.le)]
      simpa only [one_mul, euclidDist_comm v u] using mul_le_mul ((div_le_one hu_p).mpr
        (not_le.mp hu).le) (abs_euclidNorm_sub_le v u) (abs_nonneg _) zero_le_one
  rw [show euclidDist (radRetract R u) (radRetract R v) =
    euclidNorm (radRetract R u - radRetract R v) from rfl, hdec]
  exact (euclidNorm_add_le _ _).trans (by linarith)

private lemma continuous_radRetract {ι : Type*} [Fintype ι] {R : ℝ} (hR : 0 < R) :
    Continuous (radRetract (ι := ι) R) := by
  set K : ℝ≥0 := ⟨2 * Real.sqrt (Fintype.card ι), by positivity⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun u v ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖radRetract R u - radRetract R v‖ ≤ euclidDist (radRetract R u) (radRetract R v) :=
        norm_sub_le_euclidDist _ _
    _ ≤ 2 * euclidDist u v := euclidDist_radRetract_le hR u v
    _ ≤ 2 * (Real.sqrt (Fintype.card ι) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (euclidDist_le_sqrt_card_mul_norm_sub u v) zero_le_two
    _ = (K : ℝ) * ‖u - v‖ := by
        change 2 * (Real.sqrt (Fintype.card ι) * _) = (2 * Real.sqrt (Fintype.card ι)) * _; ring

private lemma euclidDist_phi_between {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    {r_x L_φx L_φt : ℝ} {φ : (ι_x → ℝ) → ℝ → (ι_y → ℝ)}
    {φ' : (ι_x → ℝ) → ℝ → ((ι_x → ℝ) × ℝ →L[ℝ] (ι_y → ℝ))}
    {xStar : ι_x → ℝ} {t : ℝ} {x₁ x₂ : ι_x → ℝ}
    (hx₁ : euclidDist x₁ xStar ≤ r_x) (hx₂ : euclidDist x₂ xStar ≤ r_x)
    (hφ_deriv : ∀ z, euclidDist z xStar ≤ r_x →
      HasFDerivAt (fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2) (φ' z t) (z, t) ∧
        ‖(φ' z t).comp (ContinuousLinearMap.inl ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φx ∧
        ‖(φ' z t).comp (ContinuousLinearMap.inr ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φt) :
    euclidDist (φ x₁ t) (φ x₂ t) ≤ Real.sqrt (Fintype.card ι_y) * L_φx * euclidDist x₁ x₂ := by
  have hS_conv : Convex ℝ {z : ι_x → ℝ | euclidDist z xStar ≤ r_x} :=
    fun a ha b hb s t hs ht hst ↦ by
      have hsub : s • a + t • b - xStar = s • (a - xStar) + t • (b - xStar) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination xStar i * hst
      change euclidNorm (s • a + t • b - xStar) ≤ r_x; rw [hsub]
      refine (euclidNorm_add_le _ _).trans ?_
      rw [euclidNorm_smul, euclidNorm_smul, abs_of_nonneg hs, abs_of_nonneg ht]
      have ha' : euclidNorm (a - xStar) ≤ r_x := ha
      have hb' : euclidNorm (b - xStar) ≤ r_x := hb
      have hs' := mul_le_mul_of_nonneg_left ha' hs
      have ht' := mul_le_mul_of_nonneg_left hb' ht
      linarith [show s * r_x + t * r_x = r_x by linear_combination r_x * hst]
  have hnorm_diff : ‖φ x₁ t - φ x₂ t‖ ≤ L_φx * ‖x₁ - x₂‖ :=
    hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z ↦ φ z t)
      (fun z hz ↦ (HasFDerivAt.comp (g := fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2)
        (f := fun e ↦ (e, t)) z (hφ_deriv z hz).1 (hasFDerivAt_prodMk_left z t)).hasFDerivWithinAt)
      (fun z hz ↦ (hφ_deriv z hz).2.1) hx₂ hx₁
  have hL_nn : 0 ≤ L_φx := (norm_nonneg _).trans (hφ_deriv x₁ hx₁).2.1
  calc euclidDist (φ x₁ t) (φ x₂ t)
      ≤ Real.sqrt (Fintype.card ι_y) * ‖φ x₁ t - φ x₂ t‖ := euclidDist_le_sqrt_card_mul_norm_sub _ _
    _ ≤ Real.sqrt (Fintype.card ι_y) * (L_φx * euclidDist x₁ x₂) := mul_le_mul_of_nonneg_left
        (hnorm_diff.trans (mul_le_mul_of_nonneg_left (norm_sub_le_euclidDist x₁ x₂) hL_nn))
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card ι_y) * L_φx * euclidDist x₁ x₂ := by ring

private structure TikhonovSys (ι_x ι_y : Type*) [Fintype ι_x] [Fintype ι_y] where
  (t₀ T r_x R_y κ L_fx L_fy L_φx L_φt M_f μ : ℝ)
  (htT : t₀ < T) (hrx : 0 < r_x) (hRy : 0 < R_y) (hκ : 0 < κ) (hμ : 0 < μ)
  (hLfx : 0 ≤ L_fx) (hLfy : 0 ≤ L_fy) (hLφx : 0 ≤ L_φx) (hLφt : 0 ≤ L_φt) (hMf : 0 ≤ M_f)
  f : (ι_x → ℝ) → (ι_y → ℝ) → ℝ → (ι_x → ℝ)
  g : (ι_x → ℝ) → (ι_y → ℝ) → ℝ → (ι_y → ℝ)
  φ : (ι_x → ℝ) → ℝ → (ι_y → ℝ)
  φ' : (ι_x → ℝ) → ℝ → ((ι_x → ℝ) × ℝ →L[ℝ] (ι_y → ℝ))
  xStar : ℝ → ι_x → ℝ
  (x₀ : ι_x → ℝ) (y₀ : ι_y → ℝ)
  hxStar_init : xStar t₀ = x₀
  hxStar_cont : ContinuousOn xStar (Icc t₀ T)
  hxStar_deriv : ∀ t ∈ Icc t₀ T, ∀ i,
    HasDerivWithinAt (fun s ↦ xStar s i) (f (xStar t) (φ (xStar t) t) t i) (Icc t₀ T) t
  hφ_cont : ContinuousOn (fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2) (univ ×ˢ Icc t₀ T)
  hφ_deriv : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x →
    HasFDerivAt (fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2) (φ' x t) (x, t) ∧
      ‖(φ' x t).comp (ContinuousLinearMap.inl ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φx ∧
      ‖(φ' x t).comp (ContinuousLinearMap.inr ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φt
  hdiss : ∀ t ∈ Icc t₀ T, ∀ x y, euclidDist x (xStar t) ≤ r_x → euclidDist y (φ x t) ≤ R_y →
    ∑ j, (y j - φ x t j) * g x y t j ≤ -κ * ∑ j, (y j - φ x t j) ^ 2
  hf_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂ y₁ y₂,
    euclidDist x₁ (xStar t) ≤ r_x → euclidDist x₂ (xStar t) ≤ r_x →
    euclidDist y₁ (φ x₁ t) ≤ R_y → euclidDist y₂ (φ x₂ t) ≤ R_y →
    euclidDist (f x₁ y₁ t) (f x₂ y₂ t) ≤ L_fx * euclidDist x₁ x₂ + L_fy * euclidDist y₁ y₂
  hf_bound : ∀ t ∈ Icc t₀ T, ∀ x y, euclidDist x (xStar t) ≤ r_x →
    euclidDist y (φ x t) ≤ R_y → euclidNorm (f x y t) ≤ M_f

private noncomputable def TikhonovSys.B₀ {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    (D : TikhonovSys ι_x ι_y) : ℝ := euclidDist D.y₀ (D.φ D.x₀ D.t₀)

private noncomputable def TikhonovSys.M_q {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    (D : TikhonovSys ι_x ι_y) : ℝ := Real.sqrt (Fintype.card ι_y) * (D.L_φx * D.M_f + D.L_φt)

private noncomputable def TikhonovSys.L_tot {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    (D : TikhonovSys ι_x ι_y) : ℝ := D.L_fx + D.L_fy * Real.sqrt (Fintype.card ι_y) * D.L_φx

private noncomputable def TikhonovSys.C_x {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    (D : TikhonovSys ι_x ι_y) : ℝ :=
  D.L_fy * Real.exp (D.L_tot * (D.T - D.t₀)) *
    ((D.B₀ / D.κ) * D.μ + (D.T - D.t₀) * ((D.M_q / D.κ) * D.μ))

private lemma tikhonov_bootstrap {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    (D : TikhonovSys ι_x ι_y) {x : ℝ → ι_x → ℝ} {y : ℝ → ι_y → ℝ}
    (hx_cont : ContinuousOn x (Icc D.t₀ D.T)) (hy_cont : ContinuousOn y (Icc D.t₀ D.T))
    (hx_init : x D.t₀ = D.x₀) (hy_init : y D.t₀ = D.y₀)
    (hx_deriv : ∀ t ∈ Ioo D.t₀ D.T, euclidDist (x t) (D.xStar t) ≤ D.r_x →
      euclidDist (y t) (D.φ (x t) t) ≤ D.R_y →
      ∀ i, HasDerivAt (fun s ↦ x s i) (D.f (x t) (y t) t i) t)
    (hy_deriv : ∀ t ∈ Ioo D.t₀ D.T, euclidDist (x t) (D.xStar t) ≤ D.r_x →
      euclidDist (y t) (D.φ (x t) t) ≤ D.R_y →
      ∀ j, HasDerivAt (fun s ↦ y s j) (D.g (x t) (y t) t j / D.μ) t)
    (hmargin_x : D.C_x < D.r_x) (hmargin_y : D.B₀ + (D.M_q / D.κ) * D.μ < D.R_y) :
    ∀ t ∈ Icc D.t₀ D.T,
      euclidDist (x t) (D.xStar t) < D.r_x ∧ euclidDist (y t) (D.φ (x t) t) < D.R_y ∧
      euclidDist (y t) (D.φ (x t) t) ≤ D.B₀ * Real.exp (-D.κ * (t - D.t₀) / D.μ) +
        (D.M_q / D.κ) * D.μ ∧ euclidDist (x t) (D.xStar t) ≤ D.C_x := by
  have hMq_nn : 0 ≤ D.M_q := by
    have := D.hLφx; have := D.hMf; have := D.hLφt; unfold TikhonovSys.M_q; positivity
  have hLtot_nn : 0 ≤ D.L_tot := by
    have := D.hLfx; have := D.hLfy; have := D.hLφx; unfold TikhonovSys.L_tot; positivity
  let dx : ℝ → ℝ := fun s ↦ euclidDist (x s) (D.xStar s)
  let dy : ℝ → ℝ := fun s ↦ euclidDist (y s) (D.φ (x s) s)
  have hdx_cont : ContinuousOn dx (Icc D.t₀ D.T) := by
    simpa [dx, euclidDist_def] using continuousOn_sqrt_sum_sq_add 0 hx_cont D.hxStar_cont
  have hdy_cont : ContinuousOn dy (Icc D.t₀ D.T) := by
    have hφx := D.hφ_cont.comp (hx_cont.prodMk continuousOn_id) fun s hs ↦ ⟨mem_univ _, hs⟩
    simpa [dy, euclidDist_def] using continuousOn_sqrt_sum_sq_add 0 hy_cont hφx
  have hapriori : ∀ t₁ ∈ Icc D.t₀ D.T,
      (∀ s ∈ Icc D.t₀ t₁, dx s ≤ D.r_x ∧ dy s ≤ D.R_y) →
      ∀ s ∈ Icc D.t₀ t₁,
        dy s ≤ D.B₀ * Real.exp (-D.κ * (s - D.t₀) / D.μ) + (D.M_q / D.κ) * D.μ ∧
        dx s ≤ D.C_x := by
    intro t₁ ht₁ htube s hs
    have hIcc : Icc D.t₀ t₁ ⊆ Icc D.t₀ D.T := Icc_subset_Icc_right ht₁.2
    let q' : ℝ → ι_y → ℝ := fun τ ↦
      if _ : τ ∈ Icc D.t₀ D.T then D.φ' (x τ) τ (D.f (x τ) (y τ) τ, 1) else 0
    have hfast : ∀ τ ∈ Icc D.t₀ t₁,
        dy τ ≤ D.B₀ * Real.exp (-D.κ * (τ - D.t₀) / D.μ) + (D.M_q / D.κ) * D.μ := fun τ hτ ↦ by
      dsimp only [dy]; rw [euclidDist_def, TikhonovSys.B₀, euclidDist_def]
      rw [← hy_init, ← hx_init]
      refine tikhonov_fast_layer_bound D.hμ D.hκ hMq_nn (hy_cont.mono hIcc)
        (D.hφ_cont.comp ((hx_cont.mono hIcc).prodMk continuousOn_id)
          fun r hr ↦ ⟨mem_univ _, hIcc hr⟩)
        (fun r hr j ↦ hy_deriv r ⟨hr.1, hr.2.trans_le ht₁.2⟩
          (htube r (Ioo_subset_Icc_self hr)).1 (htube r (Ioo_subset_Icc_self hr)).2 j)
        (fun r hr j ↦ by
          have hrT := hIcc (Ioo_subset_Icc_self hr); have htb := htube r (Ioo_subset_Icc_self hr)
          have hpair : HasDerivAt (fun τ ↦ (x τ, τ)) (D.f (x r) (y r) r, 1) r :=
            (hasDerivAt_pi.mpr (hx_deriv r ⟨hr.1, hr.2.trans_le ht₁.2⟩ htb.1 htb.2)).prodMk
              (hasDerivAt_id r)
          have hc : HasDerivAt (fun τ ↦ D.φ (x τ) τ) (D.φ' (x r) r (D.f (x r) (y r) r, 1)) r :=
            (D.hφ_deriv r hrT (x r) htb.1).1.comp_hasDerivAt (f := fun τ ↦ (x τ, τ)) r hpair
          simpa [q', hrT] using hasDerivAt_pi.mp hc j)
        (fun r hr ↦ D.hdiss r (hIcc (Ioo_subset_Icc_self hr)) (x r) (y r)
          (htube r (Ioo_subset_Icc_self hr)).1 (htube r (Ioo_subset_Icc_self hr)).2)
        (fun r hr ↦ by
          have hrI := Ioo_subset_Icc_self hr; have htb := htube r hrI
          have hφr := D.hφ_deriv r (hIcc hrI) (x r) htb.1
          have hlin : D.φ' (x r) r (D.f (x r) (y r) r, 1) =
              (D.φ' (x r) r).comp (ContinuousLinearMap.inl ℝ (ι_x → ℝ) ℝ) (D.f (x r) (y r) r) +
              (D.φ' (x r) r).comp (ContinuousLinearMap.inr ℝ (ι_x → ℝ) ℝ) (1 : ℝ) := by
            simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
              ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add,
              Prod.mk_add_mk, add_zero, zero_add]
          have hfn : ‖D.f (x r) (y r) r‖ ≤ D.M_f :=
            (norm_le_euclidNorm _).trans (D.hf_bound r (hIcc hrI) (x r) (y r) htb.1 htb.2)
          have hn : ‖D.φ' (x r) r (D.f (x r) (y r) r, 1)‖ ≤ D.L_φx * D.M_f + D.L_φt := by
            rw [hlin]
            exact (norm_add_le _ _).trans (add_le_add
              ((ContinuousLinearMap.le_of_opNorm_le _ hφr.2.1 _).trans
                (mul_le_mul_of_nonneg_left hfn D.hLφx))
              ((ContinuousLinearMap.le_of_opNorm_le _ hφr.2.2 1).trans_eq
                (by rw [norm_one, mul_one])))
          exact (euclidNorm_le_sqrt_card_mul_norm _).trans
            (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))) τ hτ
    have hslow : dx s ≤ D.L_fy * Real.exp (D.L_tot * (t₁ - D.t₀)) *
        ((D.B₀ / D.κ) * D.μ + (t₁ - D.t₀) * ((D.M_q / D.κ) * D.μ)) := by
      dsimp only [dx]; rw [euclidDist_def]
      refine tikhonov_slow_perturbation_bound hLtot_nn D.hLfy (Real.sqrt_nonneg _) D.hκ D.hμ
        (by have := D.hκ; have := D.hμ; exact mul_nonneg (div_nonneg hMq_nn D.hκ.le) D.hμ.le)
        (hx_cont.mono hIcc) (D.hxStar_cont.mono hIcc) (by rw [hx_init, D.hxStar_init])
        (fun r hr i ↦ hx_deriv r ⟨hr.1, hr.2.trans_le ht₁.2⟩
          (htube r (Ioo_subset_Icc_self hr)).1 (htube r (Ioo_subset_Icc_self hr)).2 i)
        (fun r hr i ↦ (D.hxStar_deriv r (hIcc (Ioo_subset_Icc_self hr)) i).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le ht₁.2)))
        (fun r hr ↦ by
          have hrI := Ioo_subset_Icc_self hr; have hrT := hIcc hrI; have htb := htube r hrI
          have hlip := D.hf_lip r hrT (x r) (D.xStar r) (y r) (D.φ (D.xStar r) r)
            htb.1 (by simp [D.hrx.le]) htb.2 (by simp [D.hRy.le])
          have htri := euclidDist_triangle (y r) (D.φ (x r) r) (D.φ (D.xStar r) r)
          have hφl := euclidDist_phi_between htb.1 (euclidDist_self (D.xStar r) ▸ D.hrx.le)
            (D.hφ_deriv r hrT)
          have hB₀ : Real.sqrt (∑ i, (D.y₀ i - D.φ D.x₀ D.t₀ i) ^ 2) = D.B₀ := by
            rw [← euclidDist_def, TikhonovSys.B₀]
          calc Real.sqrt (∑ i, (D.f (x r) (y r) r i - D.f (D.xStar r) (D.φ (D.xStar r) r) r i) ^ 2)
              = euclidDist (D.f (x r) (y r) r) (D.f (D.xStar r) (D.φ (D.xStar r) r) r) :=
                  (euclidDist_def _ _).symm
            _ ≤ D.L_fx * dx r + D.L_fy * euclidDist (y r) (D.φ (D.xStar r) r) := hlip
            _ ≤ D.L_fx * dx r + D.L_fy * ((D.B₀ * Real.exp (-D.κ * (r - D.t₀) / D.μ) +
                  (D.M_q / D.κ) * D.μ) + Real.sqrt (Fintype.card ι_y) * D.L_φx * dx r) := by
                have := D.hLfy; gcongr; exact htri.trans (add_le_add (hfast r hrI) hφl)
            _ = D.L_tot * Real.sqrt (∑ i, (x r i - D.xStar r i) ^ 2) +
                  D.L_fy * (Real.sqrt (∑ i, (D.y₀ i - D.φ D.x₀ D.t₀ i) ^ 2) *
                    Real.exp (-D.κ * (r - D.t₀) / D.μ) + (D.M_q / D.κ) * D.μ) := by
                rw [hB₀, ← euclidDist_def]; unfold TikhonovSys.L_tot; dsimp only [dx]; ring) s hs
    have hT_mon : D.L_fy * Real.exp (D.L_tot * (t₁ - D.t₀)) *
        ((D.B₀ / D.κ) * D.μ + (t₁ - D.t₀) * ((D.M_q / D.κ) * D.μ)) ≤ D.C_x := by
      have : 0 ≤ t₁ - D.t₀ := sub_nonneg.mpr ht₁.1
      have hB₀_nn : 0 ≤ D.B₀ := Real.sqrt_nonneg _
      have := D.hLfy; have := D.hκ; have := D.hμ; unfold TikhonovSys.C_x; gcongr
      · exact ht₁.2
      · exact ht₁.2
    exact ⟨hfast s hs, hslow.trans hT_mon⟩
  let S : Set ℝ := {t₁ ∈ Icc D.t₀ D.T | ∀ s ∈ Icc D.t₀ t₁, dx s ≤ D.r_x ∧ dy s ≤ D.R_y}
  have ht₀_mem : D.t₀ ∈ S := ⟨⟨le_rfl, D.htT.le⟩, fun s hs ↦ by
    rw [le_antisymm hs.2 hs.1]
    have hdy0 : dy D.t₀ ≤ D.B₀ + (D.M_q / D.κ) * D.μ := by
      dsimp only [dy]; rw [hx_init, hy_init, ← TikhonovSys.B₀]
      have := D.hκ; have := D.hμ; exact le_add_of_nonneg_right (by positivity)
    exact ⟨by simp [dx, hx_init, D.hxStar_init, D.hrx.le], hdy0.trans hmargin_y.le⟩⟩
  have hS_bdd : BddAbove S := ⟨D.T, fun _ h ↦ h.1.2⟩
  set t_star : ℝ := sSup S
  have ht_Icc : t_star ∈ Icc D.t₀ D.T :=
    ⟨le_csSup hS_bdd ht₀_mem, csSup_le ⟨D.t₀, ht₀_mem⟩ fun _ h ↦ h.1.2⟩
  have hsub : ∀ s ∈ Ico D.t₀ t_star, dx s ≤ D.r_x ∧ dy s ≤ D.R_y := fun s hs ↦
    let ⟨_, ht₁S, hst₁⟩ := exists_lt_of_lt_csSup ⟨D.t₀, ht₀_mem⟩ hs.2; ht₁S.2 s ⟨hs.1, hst₁.le⟩
  have htstar_mem : t_star ∈ S := ⟨ht_Icc, fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht_Icc.1 with ht0 | ht0
      · rw [← ht0]; exact ht₀_mem.2 D.t₀ ⟨le_rfl, le_rfl⟩
      · have hI : Icc D.t₀ t_star ⊆ Icc D.t₀ D.T := Icc_subset_Icc_right ht_Icc.2
        have hmx : t_star ∈ Icc D.t₀ t_star := ⟨ht_Icc.1, le_rfl⟩
        exact ⟨le_of_tendsto (((hdx_cont.mono hI).continuousWithinAt hmx).tendsto.mono_left
              (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht0)))
            (Eventually.mono (Ioo_mem_nhdsLT ht0) fun τ hτ ↦ (hsub τ ⟨hτ.1.le, hτ.2⟩).1),
          le_of_tendsto (((hdy_cont.mono hI).continuousWithinAt hmx).tendsto.mono_left
              (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht0)))
            (Eventually.mono (Ioo_mem_nhdsLT ht0) fun τ hτ ↦ (hsub τ ⟨hτ.1.le, hτ.2⟩).2)⟩
    · exact hsub s ⟨hs.1, hlt⟩⟩
  have htight : ∀ s ∈ Icc D.t₀ t_star, dx s < D.r_x ∧ dy s < D.R_y ∧
      dy s ≤ D.B₀ * Real.exp (-D.κ * (s - D.t₀) / D.μ) + (D.M_q / D.κ) * D.μ ∧
      dx s ≤ D.C_x := fun s hs ↦ by
    have hap := hapriori t_star ht_Icc htstar_mem.2 s hs
    have hexp : Real.exp (-D.κ * (s - D.t₀) / D.μ) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr D.hκ.le)
        (sub_nonneg.mpr hs.1)) D.hμ.le)
    have : 0 ≤ D.B₀ := Real.sqrt_nonneg _
    exact ⟨hap.2.trans_lt hmargin_x,
      hap.1.trans_lt ((show D.B₀ * Real.exp (-D.κ * (s - D.t₀) / D.μ) + (D.M_q / D.κ) * D.μ ≤
        D.B₀ + (D.M_q / D.κ) * D.μ by nlinarith).trans_lt hmargin_y), hap.1, hap.2⟩
  have htstar_eq_T : t_star = D.T := by
    by_contra hne; have hltT := lt_of_le_of_ne ht_Icc.2 hne
    have hlt_pt := htight t_star ⟨ht_Icc.1, le_rfl⟩
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (((hdx_cont.continuousWithinAt ht_Icc).eventually_lt continuousWithinAt_const
        hlt_pt.1).and ((hdy_cont.continuousWithinAt ht_Icc).eventually_lt
        continuousWithinAt_const hlt_pt.2.1)))
    set t_next : ℝ := min D.T (t_star + δ / 2)
    have ht_next_gt : t_star < t_next := lt_min hltT (by linarith)
    linarith [le_csSup hS_bdd (⟨⟨ht_Icc.1.trans ht_next_gt.le, min_le_left _ _⟩,
      fun s hs ↦ by
        by_cases hs_le : s ≤ t_star
        · exact htstar_mem.2 s ⟨hs.1, hs_le⟩
        · have hdist : dist s t_star < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp hs_le))]
            linarith [hs.2.trans (min_le_right D.T (t_star + δ / 2))]
          have hsI : s ∈ Icc D.t₀ D.T := ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
          exact ⟨(hδ_prop hdist hsI).1.le, (hδ_prop hdist hsI).2.le⟩⟩ : t_next ∈ S)]
  intro t ht; exact htight t ⟨ht.1, htstar_eq_T ▸ ht.2⟩

/-- **Tikhonov singular perturbation theorem** (Theorem B.1.1 /
): on `[t₀, T]`, if `xStar` solves the reduced ODE
`ẋ = f(x, φ(x, t), t)` with `xStar(t₀) = x₀`, `φ` solves `g(x, φ(x, t), t) = 0` on
`‖x - xStar(t)‖₂ ≤ r_x`, `g` is uniformly dissipative with rate `κ > 0` on the basin tube
`‖x - xStar(t)‖₂ ≤ r_x`, `‖y - φ(x, t)‖₂ ≤ R_y` with `‖y₀ - φ(x₀, t₀)‖₂ < R_y`, `f, g` are
continuous and Lipschitz on the basin tube, and `φ` is `C¹` with bounded derivatives on the slow
tube, then for all sufficiently small `μ ∈ (0, μ₀)` there exists a unique solution `(x_μ, y_μ)` of
`ẋ = f(x, y, t)`, `μ ẏ = g(x, y, t)` on `[t₀, T]` with `(x_μ(t₀), y_μ(t₀)) = (x₀, y₀)`, satisfying
`‖x_μ(t) - xStar(t)‖₂ ≤ C * μ` and
`‖y_μ(t) - φ(xStar(t), t)‖₂ ≤ ‖y₀ - φ(x₀, t₀)‖₂ exp(-κ(t - t₀)/μ) + C * μ`. -/
theorem tikhonov_asymptotic_equivalence {ι_x ι_y : Type*} [Fintype ι_x] [Fintype ι_y]
    {t₀ T r_x R_y κ L_fx L_fy L_gx L_gy L_φx L_φt : ℝ}
    (htT : t₀ < T) (hrx : 0 < r_x) (hκ : 0 < κ)
    (hLfx : 0 ≤ L_fx) (hLfy : 0 ≤ L_fy) (hLgx : 0 ≤ L_gx) (hLgy : 0 ≤ L_gy)
    (hLφx : 0 ≤ L_φx) (hLφt : 0 ≤ L_φt)
    (f : (ι_x → ℝ) → (ι_y → ℝ) → ℝ → (ι_x → ℝ))
    (g : (ι_x → ℝ) → (ι_y → ℝ) → ℝ → (ι_y → ℝ))
    (φ : (ι_x → ℝ) → ℝ → (ι_y → ℝ))
    (φ' : (ι_x → ℝ) → ℝ → ((ι_x → ℝ) × ℝ →L[ℝ] (ι_y → ℝ)))
    (xStar : ℝ → ι_x → ℝ) (x₀ : ι_x → ℝ) (y₀ : ι_y → ℝ)
    (hxStar_init : xStar t₀ = x₀) (hxStar_cont : ContinuousOn xStar (Icc t₀ T))
    (hxStar_deriv : ∀ t ∈ Icc t₀ T, ∀ i,
      HasDerivWithinAt (fun s ↦ xStar s i) (f (xStar t) (φ (xStar t) t) t i) (Icc t₀ T) t)
    (hy₀_basin : euclidDist y₀ (φ x₀ t₀) < R_y)
    (hf_cont : ContinuousOn (fun p : (ι_x → ℝ) × (ι_y → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Icc t₀ T))
    (hg_cont : ContinuousOn (fun p : (ι_x → ℝ) × (ι_y → ℝ) × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Icc t₀ T))
    (hφ_cont : ContinuousOn (fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Icc t₀ T))
    (hφ_deriv : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x →
      HasFDerivAt (fun p : (ι_x → ℝ) × ℝ ↦ φ p.1 p.2) (φ' x t) (x, t) ∧
        ‖(φ' x t).comp (ContinuousLinearMap.inl ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φx ∧
        ‖(φ' x t).comp (ContinuousLinearMap.inr ℝ (ι_x → ℝ) ℝ)‖ ≤ L_φt)
    (hsteady : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x → g x (φ x t) t = 0)
    (hdiss : ∀ t ∈ Icc t₀ T, ∀ x y, euclidDist x (xStar t) ≤ r_x → euclidDist y (φ x t) ≤ R_y →
      ∑ j, (y j - φ x t j) * (g x y t j - g x (φ x t) t j) ≤ -κ * ∑ j, (y j - φ x t j) ^ 2)
    (hf_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂ y₁ y₂,
      euclidDist x₁ (xStar t) ≤ r_x → euclidDist x₂ (xStar t) ≤ r_x →
      euclidDist y₁ (φ x₁ t) ≤ R_y → euclidDist y₂ (φ x₂ t) ≤ R_y →
      euclidDist (f x₁ y₁ t) (f x₂ y₂ t) ≤ L_fx * euclidDist x₁ x₂ + L_fy * euclidDist y₁ y₂)
    (hg_lip : ∀ t ∈ Icc t₀ T, ∀ x₁ x₂ y₁ y₂,
      euclidDist x₁ (xStar t) ≤ r_x → euclidDist x₂ (xStar t) ≤ r_x →
      euclidDist y₁ (φ x₁ t) ≤ R_y → euclidDist y₂ (φ x₂ t) ≤ R_y →
      euclidDist (g x₁ y₁ t) (g x₂ y₂ t) ≤ L_gx * euclidDist x₁ x₂ + L_gy * euclidDist y₁ y₂) :
    ∃ μ₀ > 0, ∃ C > 0,
      ∀ μ ∈ Set.Ioo 0 μ₀, ∃ x_μ : ℝ → ι_x → ℝ, ∃ y_μ : ℝ → ι_y → ℝ,
        ContinuousOn x_μ (Icc t₀ T) ∧ ContinuousOn y_μ (Icc t₀ T) ∧
        x_μ t₀ = x₀ ∧ y_μ t₀ = y₀ ∧
        (∀ t ∈ Icc t₀ T, ∀ i,
          HasDerivWithinAt (fun s ↦ x_μ s i) (f (x_μ t) (y_μ t) t i) (Icc t₀ T) t) ∧
        (∀ t ∈ Icc t₀ T, ∀ j,
          HasDerivWithinAt (fun s ↦ y_μ s j) (g (x_μ t) (y_μ t) t j / μ) (Icc t₀ T) t) ∧
        (∀ (x' : ℝ → ι_x → ℝ) (y' : ℝ → ι_y → ℝ),
          ContinuousOn x' (Icc t₀ T) → ContinuousOn y' (Icc t₀ T) →
          x' t₀ = x₀ → y' t₀ = y₀ →
          (∀ t ∈ Ioo t₀ T, ∀ i, HasDerivAt (fun s ↦ x' s i) (f (x' t) (y' t) t i) t) →
          (∀ t ∈ Ioo t₀ T, ∀ j, HasDerivAt (fun s ↦ y' s j) (g (x' t) (y' t) t j / μ) t) →
          EqOn x' x_μ (Icc t₀ T) ∧ EqOn y' y_μ (Icc t₀ T)) ∧
        (∀ t ∈ Icc t₀ T, euclidDist (x_μ t) (xStar t) ≤ C * μ) ∧
        (∀ t ∈ Icc t₀ T, euclidDist (y_μ t) (φ (xStar t) t) ≤
          euclidDist y₀ (φ x₀ t₀) * Real.exp (-κ * (t - t₀) / μ) + C * μ) := by
  have hRy : 0 < R_y := (Real.sqrt_nonneg _).trans_lt hy₀_basin
  let f₀_norm : ℝ → ℝ := fun t ↦ euclidNorm (f (xStar t) (φ (xStar t) t) t)
  have hf₀_cont : ContinuousOn f₀_norm (Icc t₀ T) := by
    have hφs := hφ_cont.comp (hxStar_cont.prodMk continuousOn_id) fun t ht ↦ ⟨mem_univ _, ht⟩
    have hfs := hf_cont.comp (hxStar_cont.prodMk (hφs.prodMk continuousOn_id))
      fun t ht ↦ ⟨mem_univ _, mem_univ _, ht⟩
    simpa [f₀_norm, euclidNorm_def] using
      continuousOn_sqrt_sum_sq_add 0 hfs (continuousOn_const (c := (0 : ι_x → ℝ)))
  obtain ⟨t_max, -, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, le_rfl, htT.le⟩ hf₀_cont
  let M_f₀ : ℝ := f₀_norm t_max
  let M_f : ℝ := M_f₀ + L_fx * r_x + L_fy * (R_y + Real.sqrt (Fintype.card ι_y) * L_φx * r_x)
  have hMf₀_nn : 0 ≤ M_f₀ := Real.sqrt_nonneg _; have hMf_nn : 0 ≤ M_f := by positivity
  have hf_bound : ∀ t ∈ Icc t₀ T, ∀ x y,
      euclidDist x (xStar t) ≤ r_x → euclidDist y (φ x t) ≤ R_y → euclidNorm (f x y t) ≤ M_f :=
    fun t ht x y hx hy ↦ by
      have hlip := hf_lip t ht x (xStar t) y (φ (xStar t) t)
        hx (by simp [hrx.le]) hy (by simp [hRy.le])
      have htri := euclidDist_triangle y (φ x t) (φ (xStar t) t)
      have hφl := (euclidDist_phi_between hx (by simp [hrx.le]) (hφ_deriv t ht)).trans
        (mul_le_mul_of_nonneg_left hx (mul_nonneg (Real.sqrt_nonneg _) hLφx))
      have hdiff : euclidNorm (f x y t) - f₀_norm t ≤
          euclidDist (f x y t) (f (xStar t) (φ (xStar t) t) t) :=
        (le_abs_self _).trans (abs_euclidNorm_sub_le _ _)
      have h1 : f₀_norm t ≤ M_f₀ := ht_max ht
      have h2 : L_fx * euclidDist x (xStar t) ≤ L_fx * r_x := mul_le_mul_of_nonneg_left hx hLfx
      have h3 : L_fy * euclidDist y (φ (xStar t) t) ≤
          L_fy * (R_y + Real.sqrt (Fintype.card ι_y) * L_φx * r_x) := by
        gcongr; exact htri.trans (add_le_add hy hφl)
      dsimp only [M_f]; linarith
  let B₀ : ℝ := euclidDist y₀ (φ x₀ t₀)
  let M_q : ℝ := Real.sqrt (Fintype.card ι_y) * (L_φx * M_f + L_φt)
  let L_tot : ℝ := L_fx + L_fy * Real.sqrt (Fintype.card ι_y) * L_φx
  let A_x : ℝ := L_fy * Real.exp (L_tot * (T - t₀)) * ((B₀ / κ) + (T - t₀) * (M_q / κ))
  let C : ℝ := max (A_x + (M_q / κ) + Real.sqrt (Fintype.card ι_y) * L_φx * A_x) 1
  have hB₀_nn : 0 ≤ B₀ := Real.sqrt_nonneg _; have hMq_nn : 0 ≤ M_q := by positivity
  have hAx_nn : 0 ≤ A_x := by have := sub_nonneg.mpr htT.le; positivity
  set denom_x : ℝ := A_x + 1; set denom_y : ℝ := (M_q / κ) + 1
  have hdx_pos : 0 < denom_x := by positivity
  have hdy_pos : 0 < denom_y := by positivity
  refine ⟨min (r_x / denom_x) ((R_y - B₀) / denom_y),
    lt_min (div_pos hrx hdx_pos) (div_pos (sub_pos.mpr hy₀_basin) hdy_pos),
    C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := hμ.1
  let sys : TikhonovSys ι_x ι_y :=
    { t₀, T, r_x, R_y, κ, L_fx, L_fy, L_φx, L_φt, M_f, μ
      htT, hrx, hRy, hκ, hμ := hμ_pos, hLfx, hLfy, hLφx, hLφt, hMf := hMf_nn
      f, g, φ, φ', xStar, x₀, y₀, hxStar_init, hxStar_cont, hxStar_deriv
      hφ_cont, hφ_deriv
      hdiss := fun t ht x y hx hy ↦ by
        have hs := hsteady t ht x hx
        have hd := hdiss t ht x y hx hy
        simpa [hs] using hd
      hf_lip, hf_bound }
  have hAx_eq : sys.C_x = A_x * μ := by
    unfold TikhonovSys.C_x TikhonovSys.B₀ TikhonovSys.M_q TikhonovSys.L_tot
    dsimp only [A_x, B₀, M_q, L_tot]; ring
  have hmargin_x : sys.C_x < r_x := by
    rw [hAx_eq]
    have hlt := (lt_div_iff₀ hdx_pos).mp (hμ.2.trans_le (min_le_left _ _))
    have hle : A_x * μ ≤ μ * denom_x := by dsimp only [denom_x]; nlinarith
    exact hle.trans_lt hlt
  have hmargin_y : sys.B₀ + (sys.M_q / κ) * μ < R_y := by
    have hlt := (lt_div_iff₀ hdy_pos).mp (hμ.2.trans_le (min_le_right _ _))
    change B₀ + (M_q / κ) * μ < R_y
    have : (M_q / κ) * μ ≤ μ * denom_y := by dsimp only [denom_y]; nlinarith
    linarith
  let clampX : ℝ → (ι_x → ℝ) → (ι_x → ℝ) := fun t x ↦
    xStar (projIcc t₀ T htT.le t) + radRetract r_x (x - xStar (projIcc t₀ T htT.le t))
  let clampY : ℝ → (ι_x → ℝ) → (ι_y → ℝ) → (ι_y → ℝ) := fun t x y ↦
    φ x (projIcc t₀ T htT.le t) + radRetract R_y (y - φ x (projIcc t₀ T htT.le t))
  let F_cl : ℝ → ((ι_x → ℝ) × (ι_y → ℝ)) → ((ι_x → ℝ) × (ι_y → ℝ)) := fun t z ↦
    let x_cl := clampX t z.1
    (f x_cl (clampY t x_cl z.2) (projIcc t₀ T htT.le t),
      (1 / μ) • g x_cl (clampY t x_cl z.2) (projIcc t₀ T htT.le t))
  have hF_cont : ContinuousOn (uncurry F_cl) (Icc t₀ T ×ˢ Set.univ) := by
    have hproj : Continuous (fun t : ℝ ↦ (projIcc t₀ T htT.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := htT.le))
    have hxS : Continuous (fun t : ℝ ↦ xStar (projIcc t₀ T htT.le t)) :=
      hxStar_cont.comp_continuous hproj fun t ↦ (projIcc t₀ T htT.le t).2
    have hclX : Continuous (fun p : ℝ × ((ι_x → ℝ) × (ι_y → ℝ)) ↦ clampX p.1 p.2.1) :=
      (hxS.comp continuous_fst).add ((continuous_radRetract hrx).comp
        ((continuous_fst.comp continuous_snd).sub (hxS.comp continuous_fst)))
    have hφp : Continuous (fun p : ℝ × ((ι_x → ℝ) × (ι_y → ℝ)) ↦
        φ (clampX p.1 p.2.1) (projIcc t₀ T htT.le p.1)) :=
      hφ_cont.comp_continuous (hclX.prodMk (hproj.comp continuous_fst))
        fun p ↦ ⟨mem_univ _, (projIcc t₀ T htT.le p.1).2⟩
    have hclY :=
      hφp.add ((continuous_radRetract hRy).comp ((continuous_snd.comp continuous_snd).sub hφp))
    have hf_c := hf_cont.comp_continuous (hclX.prodMk (hclY.prodMk (hproj.comp continuous_fst)))
      fun p ↦ ⟨mem_univ _, mem_univ _, (projIcc t₀ T htT.le p.1).2⟩
    have hg_c := hg_cont.comp_continuous (hclX.prodMk (hclY.prodMk (hproj.comp continuous_fst)))
      fun p ↦ ⟨mem_univ _, mem_univ _, (projIcc t₀ T htT.le p.1).2⟩
    exact (hf_c.prodMk ((continuous_const (y := (1 / μ : ℝ))).smul hg_c)).continuousOn
  set L_φ_e : ℝ := Real.sqrt (Fintype.card ι_y) * L_φx
  set L_X : ℝ := 2 * Real.sqrt (Fintype.card ι_x)
  set L_Y : ℝ := 2 * (Real.sqrt (Fintype.card ι_y) + L_φ_e * L_X) + L_φ_e * L_X
  set K_cl : ℝ := max (L_fx * L_X + L_fy * L_Y) ((1 / μ) * (L_gx * L_X + L_gy * L_Y))
  have hF_lip : ∀ t ∈ Icc t₀ T, ∀ z₁ z₂, ‖F_cl t z₁ - F_cl t z₂‖ ≤ K_cl * ‖z₁ - z₂‖ := by
    intro t ht z₁ z₂
    let x₁ := clampX t z₁.1; let x₂ := clampX t z₂.1
    let y₁ := clampY t x₁ z₁.2; let y₂ := clampY t x₂ z₂.2
    have hcx (u : ι_x → ℝ) : clampX t u - xStar t = radRetract r_x (u - xStar t) := by
      dsimp only [clampX]; rw [projIcc_of_mem htT.le ht, add_sub_cancel_left]
    have hcy (u : ι_x → ℝ) (v : ι_y → ℝ) : clampY t u v - φ u t = radRetract R_y (v - φ u t) := by
      dsimp only [clampY]; rw [projIcc_of_mem htT.le ht, add_sub_cancel_left]
    have hx₁m : euclidDist x₁ (xStar t) ≤ r_x := by
      change euclidNorm (x₁ - xStar t) ≤ r_x; rw [hcx z₁.1]; exact euclidNorm_radRetract_le hrx _
    have hx₂m : euclidDist x₂ (xStar t) ≤ r_x := by
      change euclidNorm (x₂ - xStar t) ≤ r_x; rw [hcx z₂.1]; exact euclidNorm_radRetract_le hrx _
    have hy₁m : euclidDist y₁ (φ x₁ t) ≤ R_y := by
      change euclidNorm (y₁ - φ x₁ t) ≤ R_y; rw [hcy x₁ z₁.2]; exact euclidNorm_radRetract_le hRy _
    have hy₂m : euclidDist y₂ (φ x₂ t) ≤ R_y := by
      change euclidNorm (y₂ - φ x₂ t) ≤ R_y; rw [hcy x₂ z₂.2]; exact euclidNorm_radRetract_le hRy _
    have hdx_le : euclidDist x₁ x₂ ≤ L_X * ‖z₁ - z₂‖ := by
      have h1 : x₁ - x₂ = radRetract r_x (z₁.1 - xStar t) - radRetract r_x (z₂.1 - xStar t) := by
        dsimp only [x₁, x₂, clampX]; rw [projIcc_of_mem htT.le ht]; abel
      have h2 : euclidDist (z₁.1 - xStar t) (z₂.1 - xStar t) = euclidDist z₁.1 z₂.1 := by
        simp only [euclidDist]; congr 1; exact sum_congr rfl fun _ _ ↦ by
          simp only [Pi.sub_apply]; ring
      calc euclidDist x₁ x₂ ≤ 2 * euclidDist (z₁.1 - xStar t) (z₂.1 - xStar t) := by
            change euclidNorm (x₁ - x₂) ≤ _; rw [h1]; exact euclidDist_radRetract_le hrx _ _
        _ ≤ L_X * ‖z₁ - z₂‖ := by
            rw [h2]; dsimp only [L_X]
            exact (mul_le_mul_of_nonneg_left (euclidDist_le_sqrt_card_mul_norm_sub _ _)
              zero_le_two).trans (by rw [mul_assoc]; gcongr; exact norm_fst_le (z₁ - z₂))
    have hφ_12 := euclidDist_phi_between hx₁m hx₂m (hφ_deriv t ht)
    have hdy_le : euclidDist y₁ y₂ ≤ L_Y * ‖z₁ - z₂‖ := by
      have htri : euclidDist y₁ y₂ ≤
          euclidDist (y₁ - φ x₁ t) (y₂ - φ x₂ t) + euclidDist (φ x₁ t) (φ x₂ t) := by
        have hadd := euclidNorm_add_le (y₁ - φ x₁ t - (y₂ - φ x₂ t)) (φ x₁ t - φ x₂ t)
        have hsub : y₁ - φ x₁ t - (y₂ - φ x₂ t) + (φ x₁ t - φ x₂ t) = y₁ - y₂ := by abel
        rwa [hsub] at hadd
      have hret : euclidDist (y₁ - φ x₁ t) (y₂ - φ x₂ t) ≤
          2 * euclidDist (z₁.2 - φ x₁ t) (z₂.2 - φ x₂ t) := by
        rw [hcy x₁ z₁.2, hcy x₂ z₂.2]; exact euclidDist_radRetract_le hRy _ _
      have harg : euclidDist (z₁.2 - φ x₁ t) (z₂.2 - φ x₂ t) ≤
          euclidDist z₁.2 z₂.2 + euclidDist (φ x₁ t) (φ x₂ t) := by
        have hadd := euclidNorm_add_le (z₁.2 - z₂.2) (φ x₂ t - φ x₁ t)
        have hsub : z₁.2 - z₂.2 + (φ x₂ t - φ x₁ t) = z₁.2 - φ x₁ t - (z₂.2 - φ x₂ t) := by abel
        have hcomm : euclidNorm (φ x₂ t - φ x₁ t) = euclidDist (φ x₁ t) (φ x₂ t) :=
          euclidDist_comm (φ x₂ t) (φ x₁ t)
        rwa [hsub, hcomm] at hadd
      have hz2 : euclidDist z₁.2 z₂.2 ≤ Real.sqrt (Fintype.card ι_y) * ‖z₁ - z₂‖ :=
        (euclidDist_le_sqrt_card_mul_norm_sub _ _).trans
          (mul_le_mul_of_nonneg_left (norm_snd_le (z₁ - z₂)) (Real.sqrt_nonneg _))
      have hφn := hφ_12.trans (mul_le_mul_of_nonneg_left hdx_le (by positivity))
      dsimp only [L_Y, L_φ_e] at *; linarith
    have hnf : ‖(F_cl t z₁ - F_cl t z₂).1‖ ≤ K_cl * ‖z₁ - z₂‖ := by
      have : (F_cl t z₁ - F_cl t z₂).1 = f x₁ y₁ t - f x₂ y₂ t := by
        simp only [F_cl, Prod.fst_sub, projIcc_of_mem htT.le ht]; rfl
      rw [this]; refine (norm_sub_le_euclidDist _ _).trans
        ((hf_lip t ht x₁ x₂ y₁ y₂ hx₁m hx₂m hy₁m hy₂m).trans ?_)
      have := mul_le_mul_of_nonneg_left hdx_le hLfx; have := mul_le_mul_of_nonneg_left hdy_le hLfy
      exact (show L_fx * euclidDist x₁ x₂ + L_fy * euclidDist y₁ y₂ ≤
        (L_fx * L_X + L_fy * L_Y) * ‖z₁ - z₂‖ by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hng : ‖(F_cl t z₁ - F_cl t z₂).2‖ ≤ K_cl * ‖z₁ - z₂‖ := by
      have : (F_cl t z₁ - F_cl t z₂).2 = (1 / μ) • (g x₁ y₁ t - g x₂ y₂ t) := by
        simp only [F_cl, Prod.snd_sub, projIcc_of_mem htT.le ht, smul_sub]; rfl
      rw [this, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hμ_pos.le)]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le_euclidDist _ _).trans
        (hg_lip t ht x₁ x₂ y₁ y₂ hx₁m hx₂m hy₁m hy₂m)) (one_div_nonneg.mpr hμ_pos.le)).trans ?_
      have := mul_le_mul_of_nonneg_left hdx_le hLgx; have := mul_le_mul_of_nonneg_left hdy_le hLgy
      exact (mul_le_mul_of_nonneg_left (show L_gx * euclidDist x₁ x₂ + L_gy * euclidDist y₁ y₂ ≤
        (L_gx * L_X + L_gy * L_Y) * ‖z₁ - z₂‖ by linarith) (one_div_nonneg.mpr hμ_pos.le)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [Prod.norm_def]; exact max_le hnf hng
  have ht₀_Icc : t₀ ∈ Icc t₀ T := ⟨le_rfl, htT.le⟩
  let z_μ : ℝ → (ι_x → ℝ) × (ι_y → ℝ) := ODE.nonautFlow F_cl t₀ T t₀ (x₀, y₀)
  let x_μ : ℝ → ι_x → ℝ := fun t ↦ (z_μ t).1; let y_μ : ℝ → ι_y → ℝ := fun t ↦ (z_μ t).2
  have hz_cont := ODE.continuousOn_nonautFlow ht₀_Icc hF_cont hF_lip (x₀, y₀)
  have hx_cont : ContinuousOn x_μ (Icc t₀ T) := continuousOn_fst.comp hz_cont fun _ _ ↦ mem_univ _
  have hy_cont : ContinuousOn y_μ (Icc t₀ T) := continuousOn_snd.comp hz_cont fun _ _ ↦ mem_univ _
  have hz_init := ODE.nonautFlow_init F_cl ht₀_Icc (x₀, y₀)
  have hx_init : x_μ t₀ = x₀ := congrArg Prod.fst hz_init
  have hy_init : y_μ t₀ = y₀ := congrArg Prod.snd hz_init
  have hz_dW : ∀ t ∈ Icc t₀ T, HasDerivWithinAt z_μ (F_cl t (z_μ t)) (Icc t₀ T) t :=
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀_Icc hF_cont hF_lip (x₀, y₀) ht
  have hF_eq_of : ∀ t ∈ Icc t₀ T, ∀ x y, euclidDist x (xStar t) ≤ r_x →
      euclidDist y (φ x t) ≤ R_y → F_cl t (x, y) = (f x y t, (1 / μ) • g x y t) := by
    intro t ht x y hx hy
    have hcx : clampX t x = x := by
      dsimp only [clampX]; rw [projIcc_of_mem htT.le ht]
      change _ + radRetract r_x (x - xStar t) = x
      have hx' : euclidNorm (x - xStar t) ≤ r_x := hx
      simp only [radRetract, radCoef, hx', ↓reduceIte, one_smul]; abel
    have hcy : clampY t x y = y := by
      dsimp only [clampY]; rw [projIcc_of_mem htT.le ht]; change _ + radRetract R_y (y - φ x t) = y
      have hy' : euclidNorm (y - φ x t) ≤ R_y := hy
      simp only [radRetract, radCoef, hy', ↓reduceIte, one_smul]; abel
    change (f (clampX t x) (clampY t (clampX t x) y) (projIcc t₀ T htT.le t),
      (1 / μ) • g (clampX t x) (clampY t (clampX t x) y) (projIcc t₀ T htT.le t)) = _
    rw [projIcc_of_mem htT.le ht, hcx, hcy]
  have hz_comp : ∀ t ∈ Icc t₀ T, euclidDist (x_μ t) (xStar t) ≤ r_x →
      euclidDist (y_μ t) (φ (x_μ t) t) ≤ R_y →
      (∀ i, HasDerivWithinAt (fun s ↦ x_μ s i) (f (x_μ t) (y_μ t) t i) (Icc t₀ T) t) ∧
      (∀ j, HasDerivWithinAt (fun s ↦ y_μ s j) (g (x_μ t) (y_μ t) t j / μ) (Icc t₀ T) t) := by
    intro t ht hx hy; have hF := hF_eq_of t ht (x_μ t) (y_μ t) hx hy
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · convert hasDerivWithinAt_pi.mp ((hz_dW t ht).fst) i using 1
      exact (congrArg (fun p : (ι_x → ℝ) × (ι_y → ℝ) ↦ p.1 i) hF).symm
    · convert hasDerivWithinAt_pi.mp ((hz_dW t ht).snd) j using 1
      exact ((congrArg (fun p : (ι_x → ℝ) × (ι_y → ℝ) ↦ p.2 j) hF).trans
        (by simp [smul_eq_mul, div_eq_inv_mul])).symm
  have h_in_tube := tikhonov_bootstrap sys hx_cont hy_cont hx_init hy_init
    (fun t ht hx hy i ↦ ((hz_comp t (Ioo_subset_Icc_self ht) hx hy).1 i).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2))
    (fun t ht hx hy j ↦ ((hz_comp t (Ioo_subset_Icc_self ht) hx hy).2 j).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) hmargin_x hmargin_y
  refine ⟨x_μ, y_μ, hx_cont, hy_cont, hx_init, hy_init,
    fun t ht ↦ (hz_comp t ht (h_in_tube t ht).1.le (h_in_tube t ht).2.1.le).1,
    fun t ht ↦ (hz_comp t ht (h_in_tube t ht).1.le (h_in_tube t ht).2.1.le).2, ?_, ?_, ?_⟩
  · intro x' y' hx'_c hy'_c hx'_i hy'_i hx'_d hy'_d
    have h'_tube := tikhonov_bootstrap sys hx'_c hy'_c hx'_i hy'_i
      (fun t ht _ _ ↦ hx'_d t ht) (fun t ht _ _ ↦ hy'_d t ht) hmargin_x hmargin_y
    have hz'_eq := ODE.eq_nonautFlow_of_hasDerivAt ht₀_Icc hF_cont hF_lip (hx'_c.prodMk hy'_c)
      (Prod.ext hx'_i hy'_i : (x' t₀, y' t₀) = (x₀, y₀)) fun t ht ↦ by
        have htI := Ioo_subset_Icc_self ht; have hxy := h'_tube t htI
        rw [hF_eq_of t htI (x' t) (y' t) hxy.1.le hxy.2.1.le]
        exact (hasDerivAt_pi.mpr (hx'_d t ht)).prodMk (hasDerivAt_pi.mpr fun j ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div] using hy'_d t ht j)
    exact ⟨fun t ht ↦ congrArg Prod.fst (hz'_eq ht), fun t ht ↦ congrArg Prod.snd (hz'_eq ht)⟩
  · intro t ht
    refine (h_in_tube t ht).2.2.2.trans ?_; rw [hAx_eq]
    have hnon : 0 ≤ M_q / κ + Real.sqrt (Fintype.card ι_y) * L_φx * A_x := by positivity
    exact mul_le_mul_of_nonneg_right ((by linarith : A_x ≤ _).trans (le_max_left _ _)) hμ_pos.le
  · intro t ht
    have hslow_t : euclidDist (x_μ t) (xStar t) ≤ A_x * μ := (h_in_tube t ht).2.2.2.trans hAx_eq.le
    have hφ_t := (euclidDist_phi_between (h_in_tube t ht).1.le
      (euclidDist_self (xStar t) ▸ hrx.le) (hφ_deriv t ht)).trans
      (mul_le_mul_of_nonneg_left hslow_t (by positivity))
    have hC_ge : M_q / κ + Real.sqrt (Fintype.card ι_y) * L_φx * A_x ≤ C :=
      (by linarith : _ ≤ A_x + M_q / κ + Real.sqrt (Fintype.card ι_y) * L_φx * A_x).trans
        (le_max_left _ _)
    have h1 := add_le_add (h_in_tube t ht).2.2.1 hφ_t
    change euclidDist (y_μ t) (φ (x_μ t) t) + euclidDist (φ (x_μ t) t) (φ (xStar t) t) ≤
      B₀ * Real.exp (-κ * (t - t₀) / μ) + (M_q / κ) * μ +
        Real.sqrt (Fintype.card ι_y) * L_φx * (A_x * μ) at h1
    calc euclidDist (y_μ t) (φ (xStar t) t)
        ≤ euclidDist (y_μ t) (φ (x_μ t) t) + euclidDist (φ (x_μ t) t) (φ (xStar t) t) :=
            euclidDist_triangle _ _ _
      _ ≤ B₀ * Real.exp (-κ * (t - t₀) / μ) +
            (M_q / κ + Real.sqrt (Fintype.card ι_y) * L_φx * A_x) * μ := by linarith
      _ ≤ euclidDist y₀ (φ x₀ t₀) * Real.exp (-κ * (t - t₀) / μ) + C * μ := by gcongr

end TikhonovTheorem

/-! ## 3. Unconditional Callback-Free QSST Asymptotic Equivalence -/

section QSSTAsymptotics

private lemma contDiff_mvPolynomial_eval {ι : Type*} [Fintype ι] (q : MvPolynomial ι ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ι → ℝ ↦ MvPolynomial.eval x q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
      simpa only [show (fun x : ι → ℝ ↦ MvPolynomial.eval x (p + q)) =
        fun x ↦ MvPolynomial.eval x p + MvPolynomial.eval x q from funext fun _ ↦ eval_add] using
        hp.add hq
  | mul_X p i hp =>
      simpa only [show (fun x : ι → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i from funext fun _ ↦ by simp] using
        hp.mul (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- Forward invariance of the nonnegative orthant for the fast QSST variables: along any solution
`z` of `qsstPolyField P S₂ μ ω p` on `[t₀, T]` with `0 ≤ z t₀ (Sum.inr r)`, `μ > 0`, and
`ω r > 0`, one has `0 ≤ z t (Sum.inr r)` for all `t ∈ [t₀, T]`. -/
theorem qsst_fast_nonneg_along_solution {σ : Type*}
    (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {μ t₀ T : ℝ} (hμ : 0 < μ) {ω : S₂ → ℝ} (hω : ∀ r, 0 < ω r)
    (p : S₂ → MvPolynomial σ ℝ) {z : ℝ → (σ ⊕ S₂) → ℝ} (r : S₂)
    (hz_cont : ContinuousOn (fun t ↦ z t (Sum.inr r)) (Icc t₀ T))
    (hz_sol : ∀ t ∈ Icc t₀ T, HasDerivWithinAt (fun τ ↦ z τ (Sum.inr r))
      (MvPolynomial.eval (z t) (qsstPolyField P S₂ μ ω p (Sum.inr r))) (Icc t₀ T) t)
    (hz₀ : 0 ≤ z t₀ (Sum.inr r)) :
    ∀ t ∈ Icc t₀ T, 0 ≤ z t (Sum.inr r) := by
  let x : ℝ → σ → ℝ := fun t s ↦ z t (Sum.inl s)
  let y : ℝ → S₂ → ℝ := fun t q ↦ z t (Sum.inr q)
  have hz_eq (t : ℝ) : z t = Sum.elim (x t) (y t) := by ext u; cases u <;> rfl
  by_contra hneg; push Not at hneg; obtain ⟨t₁, ht₁, _⟩ := hneg
  let S_zero : Set ℝ := Icc t₀ t₁ ∩ (fun τ ↦ y τ r) ⁻¹' Ici 0
  have hS_closed : IsClosed S_zero :=
    (hz_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  have ht₀_mem : t₀ ∈ S_zero := ⟨⟨le_rfl, ht₁.1⟩, hz₀⟩
  have hS_bdd : BddAbove S_zero := ⟨t₁, fun _ h ↦ h.1.2⟩
  set t_star : ℝ := sSup S_zero
  have ht_star_mem : t_star ∈ S_zero := hS_closed.csSup_mem ⟨t₀, ht₀_mem⟩ hS_bdd
  have ht_star_lt : t_star < t₁ := lt_of_le_of_ne ht_star_mem.1.2 fun h ↦ by
    have := ht_star_mem.2; rw [Set.mem_preimage, Set.mem_Ici, h] at this; linarith
  have ht_star_IccT : t_star ∈ Icc t₀ T := ⟨ht_star_mem.1.1, ht_star_lt.le.trans ht₁.2⟩
  have hy_star_zero : y t_star r = 0 := by
    refine le_antisymm ?_ ht_star_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp
      ((hz_cont.continuousWithinAt ht_star_IccT).eventually_const_lt hgt)
    set t_next : ℝ := min t₁ (t_star + δ / 2)
    have ht_next_gt : t_star < t_next := lt_min ht_star_lt (by linarith)
    have hdist : dist t_next t_star < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_next_gt)]
      linarith [min_le_right t₁ (t_star + δ / 2)]
    linarith [le_csSup hS_bdd (⟨⟨ht_star_mem.1.1.trans ht_next_gt.le, min_le_left _ _⟩,
      (hδ_prop hdist ⟨ht_star_mem.1.1.trans ht_next_gt.le, (min_le_left _ _).trans ht₁.2⟩).le⟩ :
      t_next ∈ S_zero)]
  have hderiv_star : HasDerivWithinAt (fun τ ↦ y τ r) (μ⁻¹ * ω r) (Icc t₀ T) t_star := by
    have heval :
        MvPolynomial.eval (z t_star) (qsstPolyField P S₂ μ ω p (Sum.inr r)) = μ⁻¹ * ω r := by
      rw [hz_eq t_star, eval_qsstPolyField_inr]; simp [hy_star_zero]
    simpa only [heval] using hz_sol t_star ht_star_IccT
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp
    ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv_star)
      (Ioi_mem_nhds (mul_pos (inv_pos.mpr hμ) (hω r))))
  set τ : ℝ := min t₁ (t_star + δ / 2); have hτ_gt : t_star < τ := lt_min ht_star_lt (by linarith)
  have hdist : dist τ t_star < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_gt)]; linarith [min_le_right t₁ (t_star + δ / 2)]
  have hpos_slope : 0 < slope (fun s ↦ y s r) t_star τ :=
    hδ_prop hdist ⟨⟨ht_star_mem.1.1.trans hτ_gt.le, (min_le_left _ _).trans ht₁.2⟩, ne_of_gt hτ_gt⟩
  rw [slope_def_field, hy_star_zero, sub_zero] at hpos_slope
  have hyτ_pos : 0 < y τ r := by
    have := mul_pos hpos_slope (sub_pos.mpr hτ_gt)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hτ_gt))] at this
  linarith [le_csSup hS_bdd (⟨⟨ht_star_mem.1.1.trans hτ_gt.le, min_le_left _ _⟩, hyτ_pos.le⟩ :
    τ ∈ S_zero)]

/-- **Unconditional callback-free QSST asymptotic equivalence** (`chapter2.tex`
, `appendix2.tex` ): given any reduced polynomial
solution `xStar` of `ẋ = P(x)` on `[t₀, T]` with `xStar t s ≥ 0` for all `s`, `xStar t r > 0`
for all `r ∈ S₂`, positive `ω : S₂ → ℝ`, polynomials `p` positive on the nonnegative orthant, and
arbitrary nonnegative fast initial values `y₀ : S₂ → ℝ`, for all sufficiently small `μ ∈ (0, μ₀)`
there exists a unique solution `z_μ` of `qsstPolyField P S₂ μ ω p` on `[t₀, T]` initialized at
`Sum.elim (xStar t₀) y₀`, satisfying `0 ≤ z_μ t (Sum.inr r)`, uniform `O(μ)` slow accuracy
`|z_μ t (Sum.inl s) - xStar t s| ≤ C * μ`, and fast boundary-layer convergence
`|z_μ t (Sum.inr r) - qsstEquilibrium ω p (xStar t) r| ≤ C * (exp(-(t - t₀)/(C * μ)) + μ)`. -/
theorem qsst_asymptotic_equivalence {σ : Type*} [Finite σ]
    (P : PolyVectorField σ ℝ) (S₂ : Finset σ)
    {ω : S₂ → ℝ} (hω : ∀ r, 0 < ω r)
    {p : S₂ → MvPolynomial σ ℝ}
    (hp : ∀ x : σ → ℝ, (∀ s, 0 ≤ x s) → ∀ r : S₂, 0 < MvPolynomial.eval x (p r))
    {t₀ T : ℝ} (htT : t₀ < T)
    {xStar : ℝ → σ → ℝ}
    (hxStar_sol : ∀ t ∈ Icc t₀ T, ∀ s : σ,
      HasDerivWithinAt (fun τ ↦ xStar τ s) (MvPolynomial.eval (xStar t) (P s)) (Icc t₀ T) t)
    (hx_nonneg : ∀ t ∈ Icc t₀ T, ∀ s : σ, 0 ≤ xStar t s)
    (hx_pos : ∀ t ∈ Icc t₀ T, ∀ r : S₂, 0 < xStar t r.1)
    {y₀ : S₂ → ℝ} (hy₀ : ∀ r : S₂, 0 ≤ y₀ r) :
    ∃ μ₀ > 0, ∃ C > 0,
      ∀ μ ∈ Set.Ioo 0 μ₀, ∃ z_μ : ℝ → (σ ⊕ S₂) → ℝ,
        ContinuousOn z_μ (Icc t₀ T) ∧
        z_μ t₀ = Sum.elim (xStar t₀) y₀ ∧
        (∀ t ∈ Icc t₀ T, ∀ u : σ ⊕ S₂,
          HasDerivWithinAt (fun τ ↦ z_μ τ u)
            (MvPolynomial.eval (z_μ t) (qsstPolyField P S₂ μ ω p u)) (Icc t₀ T) t) ∧
        (∀ z' : ℝ → (σ ⊕ S₂) → ℝ,
          ContinuousOn z' (Icc t₀ T) → z' t₀ = Sum.elim (xStar t₀) y₀ →
          (∀ t ∈ Ioo t₀ T, ∀ u : σ ⊕ S₂,
            HasDerivAt (fun τ ↦ z' τ u)
              (MvPolynomial.eval (z' t) (qsstPolyField P S₂ μ ω p u)) t) →
          EqOn z' z_μ (Icc t₀ T)) ∧
        (∀ t ∈ Icc t₀ T, ∀ r : S₂, 0 ≤ z_μ t (Sum.inr r)) ∧
        (∀ t ∈ Icc t₀ T, ∀ s : σ, |z_μ t (Sum.inl s) - xStar t s| ≤ C * μ) ∧
        (∀ t ∈ Icc t₀ T, ∀ r : S₂,
          |z_μ t (Sum.inr r) - qsstEquilibrium ω p (xStar t) r| ≤
            C * (Real.exp (-(t - t₀) / (C * μ)) + μ)) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hxStar_cont : ContinuousOn xStar (Icc t₀ T) :=
    continuousOn_pi.mpr fun s t ht ↦ (hxStar_sol t ht s).continuousWithinAt
  let K_path : Set (σ → ℝ) := xStar '' Icc t₀ T
  have hK_cpt : IsCompact K_path := isCompact_Icc.image_of_continuousOn hxStar_cont
  let U_pos : Set (σ → ℝ) := {x : σ → ℝ | ∀ r : S₂, 0 < x r.1 * MvPolynomial.eval x (p r)}
  have hU_open : IsOpen U_pos := by
    rw [show U_pos = ⋂ r : S₂, {x : σ → ℝ | 0 < x r.1 * MvPolynomial.eval x (p r)} by
      ext x; simp [U_pos]]
    exact isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const
      ((continuous_apply r.1).mul (contDiff_mvPolynomial_eval (p r)).continuous)
  obtain ⟨δ_th, hδ_th, hthick⟩ := hK_cpt.exists_cthickening_subset_open hU_open <| by
    rintro x ⟨t, ht, rfl⟩ r; exact mul_pos (hx_pos t ht r) (hp (xStar t) (hx_nonneg t ht) r)
  set r_x : ℝ := δ_th / 2; have hrx_pos : 0 < r_x := half_pos hδ_th
  let K_x : Set (σ → ℝ) := Metric.cthickening δ_th K_path
  have hKx_cpt : IsCompact K_x := hK_cpt.cthickening
  have hKx_ball : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x →
      Metric.ball x r_x ⊆ K_x := fun t ht x hx y hy ↦
    Metric.mem_cthickening_of_dist_le y (xStar t) δ_th K_path ⟨t, ht, rfl⟩ <|
      (dist_triangle y x (xStar t)).trans (by
        have h1 : dist x (xStar t) ≤ r_x :=
          (dist_eq_norm _ _).le.trans ((norm_sub_le_euclidDist x (xStar t)).trans hx)
        have h2 : dist y x < r_x := Metric.mem_ball.mp hy
        dsimp only [r_x] at h1 h2 ⊢; linarith)
  have hKx_conv : ∀ t ∈ Icc t₀ T, {x : σ → ℝ | euclidDist x (xStar t) ≤ r_x} ⊆ K_x :=
    fun t ht x hx ↦ hKx_ball t ht x hx (Metric.mem_ball_self hrx_pos)
  let f : (σ → ℝ) → (S₂ → ℝ) → ℝ → (σ → ℝ) := fun x y _ s ↦
    MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ 1 ω p (Sum.inl s))
  let g : (σ → ℝ) → (S₂ → ℝ) → ℝ → (S₂ → ℝ) := fun x y _ r ↦
    ω r - x r.1 * y r * MvPolynomial.eval x (p r)
  have hf_eq (μ : ℝ) (x : σ → ℝ) (y : S₂ → ℝ) (t : ℝ) (s : σ) :
      MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inl s)) = f x y t s := by
    by_cases hs : s ∈ S₂ <;> simp [f, hs, eval_qsstPolyField_inl_of_mem,
      eval_qsstPolyField_inl_of_notMem]
  have hKx_ne : K_x.Nonempty := ⟨xStar t₀, hKx_conv t₀ ⟨le_rfl, htT.le⟩ (by simp [hrx_pos.le])⟩
  have hκ_ex : ∃ κ > 0, ∀ x ∈ K_x, ∀ r : S₂, κ ≤ x r.1 * MvPolynomial.eval x (p r) := by
    by_cases hne : Nonempty S₂
    · have hex (r : S₂) := hKx_cpt.exists_isMinOn hKx_ne
        ((continuous_apply r.1).mul (contDiff_mvPolynomial_eval (p r)).continuous).continuousOn
      choose x_min hx_min_mem hx_min_is using hex
      exact ⟨univ.inf' univ_nonempty (fun r : S₂ ↦ x_min r r.1 * MvPolynomial.eval (x_min r) (p r)),
        (lt_inf'_iff _).mpr fun r _ ↦ hthick (hx_min_mem r) r,
        fun x hx r ↦ (inf'_le _ (mem_univ r)).trans (hx_min_is r hx)⟩
    · exact ⟨1, zero_lt_one, fun _ _ r ↦ (hne ⟨r⟩).elim⟩
  obtain ⟨κ, hκ_pos, hκ_lb⟩ := hκ_ex
  let φ : (σ → ℝ) → ℝ → (S₂ → ℝ) := fun x _ r ↦ ω r / max (x r.1 * MvPolynomial.eval x (p r)) κ
  have hφ_eq_on : ∀ x ∈ K_x, φ x 0 = qsstEquilibrium ω p x := fun x hx ↦ by
    ext r; simp only [φ, qsstEquilibrium_apply, max_eq_left (hκ_lb x hx r)]
  let R_y : ℝ := euclidDist y₀ (φ (xStar t₀) t₀) + 1
  have hφ_U_smooth :
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (fun x : σ → ℝ ↦ qsstEquilibrium ω p x) U_pos := by
    rw [contDiffOn_pi]; intro r
    rw [show (fun x : σ → ℝ ↦ qsstEquilibrium ω p x r) =
      fun x : σ → ℝ ↦ ω r / (x r.1 * MvPolynomial.eval x (p r)) from
      funext fun x ↦ qsstEquilibrium_apply ω p x r]
    exact contDiffOn_const.div ((contDiff_apply ℝ (fun _ : σ ↦ ℝ) r.1).contDiffOn.mul
      (contDiff_mvPolynomial_eval (p r)).contDiffOn) fun x hx ↦ (hx r).ne'
  obtain ⟨M_x, hMx_sub⟩ := hKx_cpt.isBounded.subset_closedBall (0 : σ → ℝ)
  obtain ⟨M_φ, hMφ_bound⟩ := hKx_cpt.exists_bound_of_continuousOn
    (hφ_U_smooth.continuousOn.mono hthick)
  set M_x' : ℝ := max M_x 0; set M_y' : ℝ := max M_φ 0 + R_y
  have hBy_sub (x : σ → ℝ) (hx : x ∈ K_x) (y : S₂ → ℝ) (hy : euclidDist y (φ x 0) ≤ R_y) :
      y ∈ Metric.closedBall (0 : S₂ → ℝ) M_y' := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_add_le (y - qsstEquilibrium ω p x) (qsstEquilibrium ω p x)
    rw [sub_add_cancel] at h1
    have h2 :
        ‖y - qsstEquilibrium ω p x‖ + ‖qsstEquilibrium ω p x‖ ≤ euclidDist y (φ x 0) + M_φ := by
      rw [hφ_eq_on x hx]; exact add_le_add (norm_sub_le_euclidDist _ _) (hMφ_bound x hx)
    have : M_φ ≤ max M_φ 0 := le_max_left M_φ 0; dsimp only [M_y']; linarith
  let B_xy : Set ((σ → ℝ) × (S₂ → ℝ)) :=
    Metric.closedBall (0 : σ → ℝ) M_x' ×ˢ Metric.closedBall (0 : S₂ → ℝ) M_y'
  let toSum : ((σ → ℝ) × (S₂ → ℝ)) → ((σ ⊕ S₂) → ℝ) := fun q ↦ Sum.elim q.1 q.2
  have htoSum_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) toSum := by
    rw [contDiff_pi]; intro u; cases u with
    | inl s' => exact (contDiff_apply ℝ (fun _ : σ ↦ ℝ) s').comp contDiff_fst
    | inr r' => exact (contDiff_apply ℝ (fun _ : S₂ ↦ ℝ) r').comp contDiff_snd
  have hf_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : (σ → ℝ) × (S₂ → ℝ) ↦ f q.1 q.2 0) :=
    contDiff_pi.mpr fun s ↦
      (contDiff_mvPolynomial_eval (qsstPolyField P S₂ 1 ω p (Sum.inl s))).comp htoSum_sm
  have hg_sm : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun q : (σ → ℝ) × (S₂ → ℝ) ↦ g q.1 q.2 0) :=
    contDiff_pi.mpr fun r ↦
      contDiff_const.sub (((((contDiff_apply ℝ (fun _ : σ ↦ ℝ) r.1).comp contDiff_fst).mul
        ((contDiff_apply ℝ (fun _ : S₂ ↦ ℝ) r).comp contDiff_snd))).mul
        ((contDiff_mvPolynomial_eval (p r)).comp contDiff_fst))
  have hB_conv : Convex ℝ B_xy := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hB_cpt : IsCompact B_xy := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K_f, hKf_lip⟩ := hf_sm.contDiffOn.exists_lipschitzOnWith (by simp) hB_conv hB_cpt
  obtain ⟨K_g, hKg_lip⟩ := hg_sm.contDiffOn.exists_lipschitzOnWith (by simp) hB_conv hB_cpt
  have hlip_of {ι' : Type _} [Fintype ι'] (F : (σ → ℝ) → (S₂ → ℝ) → ℝ → ι' → ℝ) (K : ℝ≥0)
      (hF_indep : ∀ x y t, F x y t = F x y 0)
      (hK : LipschitzOnWith K (fun q : (σ → ℝ) × (S₂ → ℝ) ↦ F q.1 q.2 0) B_xy) :
      ∀ t ∈ Icc t₀ T, ∀ x₁ x₂ y₁ y₂,
        euclidDist x₁ (xStar t) ≤ r_x → euclidDist x₂ (xStar t) ≤ r_x →
        euclidDist y₁ (φ x₁ t) ≤ R_y → euclidDist y₂ (φ x₂ t) ≤ R_y →
        euclidDist (F x₁ y₁ t) (F x₂ y₂ t) ≤
          (Real.sqrt (Fintype.card ι') * (K : ℝ)) * euclidDist x₁ x₂ +
            (Real.sqrt (Fintype.card ι') * (K : ℝ)) * euclidDist y₁ y₂ := by
    intro t ht x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
    have hl := hK.norm_sub_le (x := (x₁, y₁)) (y := (x₂, y₂))
      ⟨Metric.closedBall_subset_closedBall (le_max_left _ _) (hMx_sub (hKx_conv t ht hx₁)),
        hBy_sub x₁ (hKx_conv t ht hx₁) y₁ hy₁⟩
      ⟨Metric.closedBall_subset_closedBall (le_max_left _ _) (hMx_sub (hKx_conv t ht hx₂)),
        hBy_sub x₂ (hKx_conv t ht hx₂) y₂ hy₂⟩
    have hnorm_p : ‖(x₁, y₁) - (x₂, y₂)‖ ≤ euclidDist x₁ x₂ + euclidDist y₁ y₂ := by
      rw [Prod.norm_def]
      exact max_le
        ((norm_sub_le_euclidDist x₁ x₂).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
        ((norm_sub_le_euclidDist y₁ y₂).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
    calc euclidDist (F x₁ y₁ t) (F x₂ y₂ t) = euclidDist (F x₁ y₁ 0) (F x₂ y₂ 0) := by
          rw [hF_indep x₁ y₁ t, hF_indep x₂ y₂ t]
      _ ≤ Real.sqrt (Fintype.card ι') * ‖F x₁ y₁ 0 - F x₂ y₂ 0‖ :=
          euclidDist_le_sqrt_card_mul_norm_sub _ _
      _ ≤ Real.sqrt (Fintype.card ι') * ((K : ℝ) * (euclidDist x₁ x₂ + euclidDist y₁ y₂)) := by
          gcongr; exact hl.trans (mul_le_mul_of_nonneg_left hnorm_p K.2)
      _ = _ := by ring
  obtain ⟨L_φx, hLφx_bound⟩ := hKx_cpt.exists_bound_of_continuousOn
    ((hφ_U_smooth.continuousOn_fderiv_of_isOpen hU_open le_top).mono hthick)
  let φ' : (σ → ℝ) → ℝ → ((σ → ℝ) × ℝ →L[ℝ] (S₂ → ℝ)) := fun x _ ↦
    (fderiv ℝ (qsstEquilibrium ω p) x).comp (ContinuousLinearMap.fst ℝ (σ → ℝ) ℝ)
  have hφ_deriv : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x →
      HasFDerivAt (fun p : (σ → ℝ) × ℝ ↦ φ p.1 p.2) (φ' x t) (x, t) ∧
        ‖(φ' x t).comp (ContinuousLinearMap.inl ℝ (σ → ℝ) ℝ)‖ ≤ max L_φx 0 ∧
        ‖(φ' x t).comp (ContinuousLinearMap.inr ℝ (σ → ℝ) ℝ)‖ ≤ 0 := fun t ht x hx ↦ by
    have hdiff := (hφ_U_smooth.contDiffAt (hU_open.mem_nhds
      (hthick (hKx_conv t ht hx)))).differentiableAt (by simp)
    have h_ev : (fun q : (σ → ℝ) × ℝ ↦ φ q.1 q.2) =ᶠ[𝓝 (x, t)]
        (fun q : (σ → ℝ) × ℝ ↦ qsstEquilibrium ω p q.1) := by
      filter_upwards [((Metric.isOpen_ball).prod isOpen_univ).mem_nhds
        ⟨Metric.mem_ball_self hrx_pos, mem_univ t⟩] with q hq
      exact hφ_eq_on q.1 (hKx_ball t ht x hx hq.1)
    refine ⟨(hdiff.hasFDerivAt.comp (x, t) hasFDerivAt_fst).congr_of_eventuallyEq h_ev, ?_, ?_⟩
    · rw [show (φ' x t).comp (ContinuousLinearMap.inl ℝ (σ → ℝ) ℝ) =
        fderiv ℝ (qsstEquilibrium ω p) x by ext v; simp [φ']]
      exact (hLφx_bound x (hKx_conv t ht hx)).trans (le_max_left _ _)
    · rw [show (φ' x t).comp (ContinuousLinearMap.inr ℝ (σ → ℝ) ℝ) = 0 by ext v; simp [φ'],
        norm_zero]
  have hφ_glob : ContinuousOn (fun p : (σ → ℝ) × ℝ ↦ φ p.1 p.2) (Set.univ ×ˢ Icc t₀ T) := by
    rw [continuousOn_pi]; intro r
    exact continuousOn_const.div (((((continuous_apply r.1).comp continuous_fst).mul
      ((contDiff_mvPolynomial_eval (p r)).continuous.comp continuous_fst)).max
      continuous_const).continuousOn) fun p _ ↦ (hκ_pos.trans_le (le_max_right _ _)).ne'
  have hxStar_deriv' : ∀ t ∈ Icc t₀ T, ∀ s : σ,
      HasDerivWithinAt (fun τ ↦ xStar τ s) (f (xStar t) (φ (xStar t) t) t s) (Icc t₀ T) t :=
    fun t ht s ↦ by
      have heq : f (xStar t) (φ (xStar t) t) t s = MvPolynomial.eval (xStar t) (P s) := by
        rw [← hf_eq 1 (xStar t) (φ (xStar t) t) t s]
        change MvPolynomial.eval (Sum.elim (xStar t) (φ (xStar t) 0)) _ = _
        rw [hφ_eq_on (xStar t) (hKx_conv t ht (by simp [hrx_pos.le]))]
        exact qsstSlowDrift_eval_equilibrium P S₂ ω p 1 (fun r ↦ (hx_pos t ht r).ne')
          (fun r ↦ (hp (xStar t) (hx_nonneg t ht) r).ne') (fun r ↦ (hω r).ne') s
      simpa only [heq] using hxStar_sol t ht s
  have hsteady : ∀ t ∈ Icc t₀ T, ∀ x, euclidDist x (xStar t) ≤ r_x → g x (φ x t) t = 0 :=
    fun t ht x hx ↦ by
      ext r; have hlb := hκ_lb x (hKx_conv t ht hx) r
      simp only [g, φ, max_eq_left hlb, Pi.zero_apply]
      rw [mul_assoc, mul_comm (ω r / _), ← mul_assoc, mul_div_cancel₀ _ (hκ_pos.trans_le hlb).ne',
        sub_self]
  have hdiss : ∀ t ∈ Icc t₀ T, ∀ x y, euclidDist x (xStar t) ≤ r_x → euclidDist y (φ x t) ≤ R_y →
      ∑ r, (y r - φ x t r) * (g x y t r - g x (φ x t) t r) ≤ -κ * ∑ r, (y r - φ x t r) ^ 2 :=
    fun t ht x y hx _ ↦ by
      simp only [hsteady t ht x hx, Pi.zero_apply, sub_zero]
      calc ∑ r : S₂, (y r - φ x t r) * g x y t r
          = ∑ r : S₂, (-(x r.1 * MvPolynomial.eval x (p r))) * (y r - φ x t r) ^ 2 :=
              sum_congr rfl fun r _ ↦ by
                have hlb := hκ_lb x (hKx_conv t ht hx) r; simp only [g, φ, max_eq_left hlb]
                set a := x r.1 * MvPolynomial.eval x (p r)
                have h2 : a * (ω r / a) = ω r := mul_div_cancel₀ _ (hκ_pos.trans_le hlb).ne'
                rw [show x r.1 * y r * MvPolynomial.eval x (p r) = a * y r by dsimp only [a]; ring]
                linear_combination -(y r - ω r / a) * h2
        _ ≤ ∑ r : S₂, (-κ) * (y r - φ x t r) ^ 2 := sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
            (neg_le_neg (hκ_lb x (hKx_conv t ht hx) r)) (sq_nonneg _)
        _ = -κ * ∑ r : S₂, (y r - φ x t r) ^ 2 := by rw [mul_sum]
  have hf_glob : ContinuousOn (fun p : (σ → ℝ) × (S₂ → ℝ) × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Icc t₀ T) :=
    (hf_sm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
  have hg_glob : ContinuousOn (fun p : (σ → ℝ) × (S₂ → ℝ) × ℝ ↦ g p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Icc t₀ T) :=
    (hg_sm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
  obtain ⟨μ₀, hμ₀_pos, C, hC_pos, htikh⟩ := tikhonov_asymptotic_equivalence htT hrx_pos hκ_pos
    (by positivity) (by positivity) (by positivity) (by positivity) (le_max_right _ _) le_rfl
    f g φ φ' xStar (xStar t₀) y₀ rfl hxStar_cont hxStar_deriv' (lt_add_one _)
    hf_glob hg_glob hφ_glob hφ_deriv hsteady hdiss
    (hlip_of (ι' := σ) f K_f (fun _ _ _ ↦ rfl) hKf_lip)
    (hlip_of (ι' := S₂) g K_g (fun _ _ _ ↦ rfl) hKg_lip)
  let B₀ : ℝ := euclidDist y₀ (φ (xStar t₀) t₀)
  let C_out : ℝ := max (max C B₀) (1 / κ)
  have hC_out_pos : 0 < C_out := lt_of_lt_of_le hC_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨μ₀, hμ₀_pos, C_out, hC_out_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨x_μ, y_μ, hx_c, hy_c, hx_i, hy_i, hx_dW, hy_dW, huniq, hxslow, hyfast⟩ := htikh μ hμ
  let z_μ : ℝ → (σ ⊕ S₂) → ℝ := fun t ↦ Sum.elim (x_μ t) (y_μ t)
  have h_inr (x : σ → ℝ) (y : S₂ → ℝ) (t : ℝ) (r : S₂) :
      MvPolynomial.eval (Sum.elim x y) (qsstPolyField P S₂ μ ω p (Sum.inr r)) = g x y t r / μ := by
    rw [eval_qsstPolyField_inr]; dsimp only [g]; ring
  have hz_dW : ∀ t ∈ Icc t₀ T, ∀ u : σ ⊕ S₂, HasDerivWithinAt (fun τ ↦ z_μ τ u)
      (MvPolynomial.eval (z_μ t) (qsstPolyField P S₂ μ ω p u)) (Icc t₀ T) t := fun t ht u ↦ by
    cases u with
    | inl s => rw [hf_eq μ (x_μ t) (y_μ t) t s]; exact hx_dW t ht s
    | inr r => change HasDerivWithinAt _ (MvPolynomial.eval (Sum.elim (x_μ t) (y_μ t)) _) _ _
               rw [h_inr (x_μ t) (y_μ t) t r]; exact hy_dW t ht r
  refine ⟨z_μ, continuousOn_pi.mpr fun u ↦ by cases u with
      | inl s => exact (continuous_apply s).comp_continuousOn hx_c
      | inr r => exact (continuous_apply r).comp_continuousOn hy_c,
    by simp [z_μ, hx_i, hy_i], hz_dW, ?_, ?_, ?_, ?_⟩
  · intro z' hz'_c hz'_i hz'_d t ht
    let x' : ℝ → σ → ℝ := fun τ s ↦ z' τ (Sum.inl s)
    let y' : ℝ → S₂ → ℝ := fun τ r ↦ z' τ (Sum.inr r)
    have hz'_eq (τ : ℝ) : z' τ = Sum.elim (x' τ) (y' τ) := by ext u; cases u <;> rfl
    have hxy := huniq x' y'
      (continuousOn_pi.mpr fun s ↦ (continuous_apply (Sum.inl s)).comp_continuousOn hz'_c)
      (continuousOn_pi.mpr fun r ↦ (continuous_apply (Sum.inr r)).comp_continuousOn hz'_c)
      (funext fun s ↦ congrFun hz'_i (Sum.inl s)) (funext fun r ↦ congrFun hz'_i (Sum.inr r))
      (fun τ hτ s ↦ by have h1 := hz'_d τ hτ (Sum.inl s); rwa [hz'_eq τ, hf_eq] at h1)
      (fun τ hτ r ↦ by have h1 := hz'_d τ hτ (Sum.inr r); rwa [hz'_eq τ, h_inr _ _ τ] at h1)
    rw [hz'_eq t]; ext u; cases u with
    | inl s => exact congrFun (hxy.1 ht) s
    | inr r => exact congrFun (hxy.2 ht) r
  · exact fun t ht r ↦ qsst_fast_nonneg_along_solution P S₂ hμ.1 hω p r
      ((continuous_apply r).comp_continuousOn hy_c) (fun τ hτ ↦ hz_dW τ hτ (Sum.inr r))
      (by simpa [z_μ, hy_i] using hy₀ r) t ht
  · intro t ht s
    exact (abs_sub_le_euclidDist _ _ s).trans ((hxslow t ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hμ.1.le))
  · intro t ht r
    have h1 := (abs_sub_le_euclidDist (y_μ t) (φ (xStar t) t) r).trans (hyfast t ht)
    rw [congrFun (hφ_eq_on (xStar t) (hKx_conv t ht (by simp [hrx_pos.le]))) r] at h1
    have hC_ge : C ≤ C_out := (le_max_left _ _).trans (le_max_left _ _)
    have hB_ge : B₀ ≤ C_out := (le_max_right _ _).trans (le_max_left _ _)
    have hexp_le : Real.exp (-κ * (t - t₀) / μ) ≤ Real.exp (-(t - t₀) / (C_out * μ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hκ_le : 1 / C_out ≤ κ := by
        have := le_max_right (max C B₀) (1 / κ); rwa [one_div_le hC_out_pos hκ_pos]
      have hdiv : (t - t₀) / (C_out * μ) ≤ κ * (t - t₀) / μ := by
        rw [show (t - t₀) / (C_out * μ) = (1 / C_out) * ((t - t₀) / μ) by ring,
          show κ * (t - t₀) / μ = κ * ((t - t₀) / μ) by ring]
        exact mul_le_mul_of_nonneg_right hκ_le (div_nonneg (sub_nonneg.mpr ht.1) hμ.1.le)
      linarith [show -κ * (t - t₀) / μ = -(κ * (t - t₀) / μ) by ring,
        show -(t - t₀) / (C_out * μ) = -((t - t₀) / (C_out * μ)) by ring]
    calc |z_μ t (Sum.inr r) - qsstEquilibrium ω p (xStar t) r|
        ≤ B₀ * Real.exp (-κ * (t - t₀) / μ) + C * μ := h1
      _ ≤ C_out * Real.exp (-(t - t₀) / (C_out * μ)) + C_out * μ :=
          add_le_add (mul_le_mul hB_ge hexp_le (Real.exp_pos _).le hC_out_pos.le)
            (mul_le_mul_of_nonneg_right hC_ge hμ.1.le)
      _ = C_out * (Real.exp (-(t - t₀) / (C_out * μ)) + μ) := by ring

/-- Concrete 1D non-kinetic polynomial ODE `ẋ₀ = -1`. -/
noncomputable def qsstLinearDecayPoly : PolyVectorField (Fin 1) ℝ := ![-1]

/-- `qsstLinearDecayPoly` has a cross-negative constant term `-1` and is therefore not kinetic. -/
theorem not_isKineticPolyField_qsstLinearDecayPoly :
    ¬ IsKineticPolyField qsstLinearDecayPoly := by
  intro hkin; rw [isKineticPolyField_def] at hkin
  have h0 := hkin 0 0 rfl
  have hc : (qsstLinearDecayPoly 0).coeff 0 = -1 := by
    change (-1 : MvPolynomial (Fin 1) ℝ).coeff 0 = -1; simp
  linarith

/-- Non-vacuity witness for `qsst_asymptotic_equivalence`: all hypotheses hold jointly on the
1D linear decay `ẋ₀ = -1` (`xStar(t) = 1 - t` on `[0, 1/2]`) with `S₂ = {0}`, `ω ≡ 1`, `p ≡ 1`,
and `y₀ ≡ 0`. -/
theorem qsst_linearDecay_asymptotic_witness :
    let S₂ : Finset (Fin 1) := {0}
    let ω : S₂ → ℝ := fun _ ↦ 1
    let p : S₂ → MvPolynomial (Fin 1) ℝ := fun _ ↦ 1
    let xStar : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
    let y₀ : S₂ → ℝ := fun _ ↦ 0
    ∃ μ₀ > 0, ∃ C > 0,
      ∀ μ ∈ Set.Ioo 0 μ₀, ∃ z_μ : ℝ → (Fin 1 ⊕ S₂) → ℝ,
        ContinuousOn z_μ (Set.Icc 0 (1 / 2)) ∧
        z_μ 0 = Sum.elim (xStar 0) y₀ ∧
        (∀ t ∈ Set.Icc 0 (1 / 2), ∀ u,
          HasDerivWithinAt (fun τ ↦ z_μ τ u)
            (MvPolynomial.eval (z_μ t) (qsstPolyField qsstLinearDecayPoly S₂ μ ω p u))
            (Set.Icc 0 (1 / 2)) t) ∧
        (∀ t ∈ Set.Icc 0 (1 / 2), ∀ r : S₂, 0 ≤ z_μ t (Sum.inr r)) ∧
        (∀ t ∈ Set.Icc 0 (1 / 2), ∀ s : Fin 1, |z_μ t (Sum.inl s) - xStar t s| ≤ C * μ) ∧
        (∀ t ∈ Set.Icc 0 (1 / 2), ∀ r : S₂,
          |z_μ t (Sum.inr r) - qsstEquilibrium ω p (xStar t) r| ≤
            C * (Real.exp (-t / (C * μ)) + μ)) := by
  intro S₂ ω p xStar y₀
  obtain ⟨μ₀, hμ₀, C, hC, hmain⟩ := qsst_asymptotic_equivalence qsstLinearDecayPoly S₂
    (ω := ω) (fun _ ↦ zero_lt_one) (p := p) (fun _ _ _ ↦ by simp [p])
    (t₀ := 0) (T := 1 / 2) (by norm_num) (xStar := xStar)
    (fun t _ s ↦ by
      fin_cases s
      have heval : MvPolynomial.eval (xStar t) (qsstLinearDecayPoly (0 : Fin 1)) = -1 := by
        simp [qsstLinearDecayPoly]
      change HasDerivWithinAt (fun τ ↦ 1 - τ)
        (MvPolynomial.eval (xStar t) (qsstLinearDecayPoly (0 : Fin 1))) (Set.Icc 0 (1 / 2)) t
      rw [heval]
      have hd := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rw [zero_sub] at hd; exact hd.hasDerivWithinAt)
    (fun t ht _ ↦ by dsimp only [xStar]; linarith [ht.2])
    (fun t ht _ ↦ by dsimp only [xStar]; linarith [ht.2]) (y₀ := y₀) (fun _ ↦ le_rfl)
  refine ⟨μ₀, hμ₀, C, hC, fun μ hμ ↦ ?_⟩
  obtain ⟨z_μ, hc, hi, hd, _, hnn, hslow, hfast⟩ := hmain μ hμ
  exact ⟨z_μ, hc, hi, hd, hnn, hslow, fun t ht r ↦ by simpa only [sub_zero] using hfast t ht r⟩

end QSSTAsymptotics

end Papers.arxiv_2301_09987
