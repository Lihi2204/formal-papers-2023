module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Shasha Xu, "Monotonicity of
   positive solutions for an indefinite logarithmic Laplacian equation", arXiv:2310.10440,
   https://arxiv.org/abs/2310.10440. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10440.AntisymmetricSMP

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary Estimates for Antisymmetric Functions

This module proves the logarithmic blow-up estimate for the reflected singular kernel near the
reflection hyperplane (`exists_const_reflected_kernel_log_bound`) and the moving-planes boundary
estimate for negative interior minima of antisymmetric functions converging to the reflection
hyperplane (`eventually_le_neg_logLaplacianPV_div`, `boundary_estimate_logLaplacianPV_ereal`,
`boundary_estimate_logLaplacianPV`, `eventually_le_neg_logLaplacian_div`,
`boundary_estimate_logLaplacian_ereal`, `boundary_estimate_logLaplacian`, and
`boundary_estimate_logLaplacian_of_two_le`).

## Main declarations

- `Papers.arxiv_2310_10440.exists_const_reflected_kernel_log_bound`: uniform logarithmic lower
  bound $\int_{\Sigma_\lambda \cap B_1(x)} |x - y^\lambda|^{-n}\,dy \ge c \log(1/(2h))$ when
  $0 < \lambda - x_n \le h/4$.
- `Papers.arxiv_2310_10440.eventually_le_neg_logLaplacianPV_div`,
  `Papers.arxiv_2310_10440.boundary_estimate_logLaplacianPV_ereal`,
  `Papers.arxiv_2310_10440.boundary_estimate_logLaplacianPV`: strict negative asymptotic upper
  bound on $(-\Delta)^L w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$ as $\lambda_k \downarrow
  \lambda_0$ and $x^k \to x^0 \in T_{\lambda_0}$ for all $n \ge 1$.
- `Papers.arxiv_2310_10440.eventually_le_neg_logLaplacian_div`,
  `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian_ereal`,
  `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian`,
  `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian_of_two_le`: strict negative asymptotic
  upper bound on $L_\Delta w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$ (for all $n \ge 1$ when
  $w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$, and unconditionally for $n \ge 2$).

## Source correspondence

- Source preprint: `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`):
  - Equation (23): `Papers.arxiv_2310_10440.exists_const_reflected_kernel_log_bound`.
  - Lemma 2.2 (Equations (17)–(25)):
    `Papers.arxiv_2310_10440.eventually_le_neg_logLaplacianPV_div`,
    `Papers.arxiv_2310_10440.boundary_estimate_logLaplacianPV_ereal`,
    `Papers.arxiv_2310_10440.boundary_estimate_logLaplacianPV`,
    `Papers.arxiv_2310_10440.eventually_le_neg_logLaplacian_div`,
    `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian_ereal`,
    `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian`,
    `Papers.arxiv_2310_10440.boundary_estimate_logLaplacian_of_two_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10440

open Filter MeasureTheory Metric Set Topology PaperLib.PDE
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

section Helpers

variable {n : ℕ}

/-- Symmetry of Euclidean distance under hyperplane reflection. -/
private lemma dist_hyperplaneReflect_comm (hn : 1 ≤ n) (lam : ℝ) (x y : ℝ^[n]) :
    dist (hyperplaneReflect hn lam y) x = dist y (hyperplaneReflect hn lam x) := by
  have h := (hyperplaneReflect hn lam).dist_map y (hyperplaneReflect hn lam x)
  rwa [hyperplaneReflect_hyperplaneReflect] at h

/-- Strict negativity of $\|x_0 - y^\lambda\|^{-n} - \|x_0 - y\|^{-n} < 0$ for distinct
$x_0, y \in \Sigma_\lambda$. -/
private lemma reflection_kernel_diff_neg (hn : 1 ≤ n) {lam : ℝ} {x₀ y : ℝ^[n]}
    (hx₀ : x₀ ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam) (hne : x₀ ≠ y) :
    1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n - 1 / ‖x₀ - y‖ ^ n < 0 := by
  have hdist : ‖x₀ - y‖ < ‖x₀ - hyperplaneReflect hn lam y‖ := by
    have h := dist_lt_dist_hyperplaneReflect hn hx₀ hy
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hpow := pow_lt_pow_left₀ hdist (norm_nonneg _) (Nat.ne_of_gt hn)
  linarith [one_div_lt_one_div_of_lt (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) n) hpow]

/-- Scaling of ball Lebesgue volume in $\mathbb{R}^{n-1}$ for all $n \ge 1$. -/
private lemma volume_real_ball_initCoords (hn : 1 ≤ n) (x' : ℝ^[n - 1]) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x' r) = r ^ (n - 1) * volume.real (ball (0 : ℝ^[n - 1]) 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsub : Subsingleton (ℝ^[1 - 1]) := ⟨fun a b ↦ by ext i; exact Fin.elim0 i⟩
    have hb1 : ball x' r = Set.univ := by ext y'; simp [Subsingleton.elim y' x', hr]
    have hb2 : ball (0 : ℝ^[1 - 1]) 1 = Set.univ := by ext y'; simp [Subsingleton.elim y' 0]
    simp [hb1, hb2]
  · have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (ℝ^[n - 1]) :=
      ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
        have := congrArg (fun v : ℝ^[n - 1] ↦ v ⟨0, by omega⟩) h
        simp at this⟩⟩
    rw [MeasureTheory.measureReal_def, Measure.addHaar_ball volume x' hr.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), MeasureTheory.measureReal_def]

/-- Algebraic upper bound on $\|x - y\|^{-n} - \|x - y^\lambda\|^{-n}$ when $\|x - y\| \ge 1$
and $x, y \in \Sigma_\lambda$. -/
private lemma one_div_norm_pow_sub_reflect_le_of_one_le (hn : 1 ≤ n) {lam : ℝ} {x y : ℝ^[n]}
    (hx : x ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam)
    (h1 : 1 ≤ ‖x - y‖) :
    1 / ‖x - y‖ ^ n - 1 / ‖x - hyperplaneReflect hn lam y‖ ^ n ≤
      2 * (n : ℝ) * (lam - lastCoord hn x) * (lam - lastCoord hn y) := by
  let a : ℝ := ‖x - y‖
  let b : ℝ := ‖x - hyperplaneReflect hn lam y‖
  have hab : a < b := by
    have h := dist_lt_dist_hyperplaneReflect hn hx hy
    rwa [dist_eq_norm, dist_eq_norm] at h
  have ha1 : 1 ≤ a := h1
  have hb1 : 1 ≤ b := le_trans ha1 hab.le
  have hsq : b ^ 2 - a ^ 2 = 4 * (lam - lastCoord hn x) * (lam - lastCoord hn y) :=
    norm_sub_hyperplaneReflect_sq_sub_norm_sub_sq hn lam x y
  have hba_le : b - a ≤ 2 * (lam - lastCoord hn x) * (lam - lastCoord hn y) := by
    have hpos : 0 < b + a := by linarith
    have h2 : (2 : ℝ) ≤ b + a := by linarith
    have hdiff : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    nlinarith
  have hnum_le : b ^ n - a ^ n ≤ (b - a) * ((n : ℝ) * b ^ n) := by
    have haux : ∀ m : ℕ, b ^ m - a ^ m ≤ (b - a) * ((m : ℝ) * b ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hbm_le : b ^ m ≤ b ^ (m + 1) := pow_le_pow_right₀ hb1 (Nat.le_succ m)
        have hstep : b ^ (m + 1) - a ^ (m + 1) =
            (b - a) * b ^ m + a * (b ^ m - a ^ m) := by ring
        have ha_le : a * (b ^ m - a ^ m) ≤ b * ((b - a) * ((m : ℝ) * b ^ m)) :=
          mul_le_mul hab.le ih (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hab.le m))
            (by positivity)
        have hb_mul : b * ((b - a) * ((m : ℝ) * b ^ m)) = (b - a) * ((m : ℝ) * b ^ (m + 1)) := by
          ring
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
        calc b ^ (m + 1) - a ^ (m + 1)
          = (b - a) * b ^ m + a * (b ^ m - a ^ m) := hstep
          _ ≤ (b - a) * b ^ (m + 1) + (b - a) * ((m : ℝ) * b ^ (m + 1)) := by
            nlinarith [sub_pos.mpr hab]
          _ = (b - a) * (((m + 1 : ℕ) : ℝ) * b ^ (m + 1)) := by
            rw [hcast]
            ring
    exact haux n
  have hden_ge : b ^ n ≤ a ^ n * b ^ n := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ ha1 (n := n)) (by positivity : (0 : ℝ) ≤ b ^ n)
    simpa using this
  have hbn_pos : 0 < b ^ n := by positivity
  have hrew : 1 / a ^ n - 1 / b ^ n = (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    field_simp [(by positivity : a ^ n ≠ 0), hbn_pos.ne']
  rw [hrew]
  have hdiv1 : (b ^ n - a ^ n) / (a ^ n * b ^ n) ≤ ((b - a) * ((n : ℝ) * b ^ n)) / b ^ n := by
    rw [div_le_div_iff₀ (by positivity) hbn_pos]
    exact le_trans (mul_le_mul_of_nonneg_right hnum_le hbn_pos.le)
      (mul_le_mul_of_nonneg_left hden_ge (by positivity))
  have hdiv2 : ((b - a) * ((n : ℝ) * b ^ n)) / b ^ n = (n : ℝ) * (b - a) := by
    field_simp [hbn_pos.ne']
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-- Algebraic lower bound on $\|x - y\|^{-n} - \|x - y^\lambda\|^{-n}$ for $x, y \in
\Sigma_\lambda$ with $x \ne y$ and $\|x - y^\lambda\| \le B$ ($B \ge 1$). -/
private lemma le_one_div_norm_pow_sub_reflect (hn : 1 ≤ n) {lam B : ℝ} (hB : 1 ≤ B)
    {x y : ℝ^[n]} (hx : x ∈ lowerHalfSpace hn lam) (hy : y ∈ lowerHalfSpace hn lam)
    (hne : x ≠ y) (hbB : ‖x - hyperplaneReflect hn lam y‖ ≤ B) :
    (2 * (lam - lastCoord hn x) * (lam - lastCoord hn y)) / B ^ (n + 2) ≤
      1 / ‖x - y‖ ^ n - 1 / ‖x - hyperplaneReflect hn lam y‖ ^ n := by
  let a : ℝ := ‖x - y‖
  let b : ℝ := ‖x - hyperplaneReflect hn lam y‖
  have ha_pos : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hab : a < b := by
    have h := dist_lt_dist_hyperplaneReflect hn hx hy
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hsq : b ^ 2 - a ^ 2 = 4 * (lam - lastCoord hn x) * (lam - lastCoord hn y) :=
    norm_sub_hyperplaneReflect_sq_sub_norm_sub_sq hn lam x y
  have hba_ge : (b ^ 2 - a ^ 2) / (2 * B) ≤ b - a := by
    have h1 : b + a ≤ 2 * B := by linarith
    have h2 : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sub_pos.mpr hab]
  have hbn_eq : b ^ n = b ^ (n - 1) * b := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have han_eq : a ^ n = a * a ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hnum_ge : (b - a) * b ^ (n - 1) ≤ b ^ n - a ^ n := by
    have hpow_le : a ^ (n - 1) ≤ b ^ (n - 1) := pow_le_pow_left₀ ha_pos.le hab.le (n - 1)
    have h1 : 0 ≤ a * (b ^ (n - 1) - a ^ (n - 1)) :=
      mul_nonneg ha_pos.le (sub_nonneg.mpr hpow_le)
    linarith [show b ^ n = b * b ^ (n - 1) by linarith]
  have hrew : 1 / a ^ n - 1 / b ^ n = (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    field_simp [(by positivity : a ^ n ≠ 0), (by positivity : b ^ n ≠ 0)]
  have hstep1 : (b - a) / (a ^ n * b) ≤ (b ^ n - a ^ n) / (a ^ n * b ^ n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (b - a) * (a ^ n * b ^ n) = ((b - a) * b ^ (n - 1)) * (a ^ n * b) := by
      rw [hbn_eq]
      ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hnum_ge (by positivity)
  have hden_le : a ^ n * b ≤ B ^ (n + 1) := by
    have haB : a ≤ B := le_trans hab.le hbB
    calc a ^ n * b
      ≤ B ^ n * B := mul_le_mul (pow_le_pow_left₀ ha_pos.le haB n) hbB hb_pos.le (by positivity)
      _ = B ^ (n + 1) := by ring
  have hstep2 : (b - a) / B ^ (n + 1) ≤ (b - a) / (a ^ n * b) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity) hden_le
  have hstep3 : (b ^ 2 - a ^ 2) / (2 * B ^ (n + 2)) ≤ (b - a) / B ^ (n + 1) := by
    have heq : (b ^ 2 - a ^ 2) / (2 * B ^ (n + 2)) = ((b ^ 2 - a ^ 2) / (2 * B)) / B ^ (n + 1) := by
      rw [div_div]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hba_ge (by positivity)
  rw [hrew]
  calc (2 * (lam - lastCoord hn x) * (lam - lastCoord hn y)) / B ^ (n + 2)
    = (b ^ 2 - a ^ 2) / (2 * B ^ (n + 2)) := by rw [hsq]; ring
    _ ≤ (b ^ n - a ^ n) / (a ^ n * b ^ n) := hstep3.trans (hstep2.trans hstep1)

/-- Any function continuous on $\overline{\Omega_\varphi}$ and vanishing outside $\Omega_\varphi$
is globally Borel measurable. -/
private lemma measurable_of_continuousOn_closure_epigraph (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    {u : ℝ^[n] → ℝ} (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0) :
    Measurable u := by
  have heq : u = (closure (epigraphSet hn φ)).indicator u := by
    ext x
    by_cases hx : x ∈ closure (epigraphSet hn φ)
    · simp [hx]
    · have hnot : x ∉ epigraphSet hn φ := fun h ↦ hx (subset_closure h)
      simp [hx, hu_zero x hnot]
  rw [heq]
  refine measurable_of_Ioi fun c ↦ ?_
  have hcont_r : Continuous ((closure (epigraphSet hn φ)).domRestrict u) :=
    continuousOn_iff_continuous_domRestrict.mp hu_cont
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hcont_r.isOpen_preimage (Ioi c) isOpen_Ioi)
  have himg : ((↑) '' ((closure (epigraphSet hn φ)).domRestrict u ⁻¹' Ioi c) : Set ℝ^[n]) =
      V ∩ closure (epigraphSet hn φ) := by
    rw [← hV_eq]
    ext x
    simp [and_comm]
  have hm_img : MeasurableSet (((↑) '' ((closure (epigraphSet hn φ)).domRestrict u ⁻¹' Ioi c) :
      Set ℝ^[n])) := by
    rw [himg]
    exact hV_open.measurableSet.inter isClosed_closure.measurableSet
  by_cases hc : 0 ≤ c
  · have hpre : (closure (epigraphSet hn φ)).indicator u ⁻¹' Ioi c =
        (↑) '' ((closure (epigraphSet hn φ)).domRestrict u ⁻¹' Ioi c) := by
      ext x
      by_cases hx : x ∈ closure (epigraphSet hn φ)
      · simp [hx]
      · have hnot : ¬ (0 : ℝ) ∈ Ioi c := not_lt.mpr hc
        simp [hx, hnot]
    rw [hpre]
    exact hm_img
  · have hpre : (closure (epigraphSet hn φ)).indicator u ⁻¹' Ioi c =
        ((↑) '' ((closure (epigraphSet hn φ)).domRestrict u ⁻¹' Ioi c)) ∪
          (closure (epigraphSet hn φ))ᶜ := by
      ext x
      by_cases hx : x ∈ closure (epigraphSet hn φ)
      · simp [hx]
      · have h0 : (0 : ℝ) ∈ Ioi c := lt_of_not_ge hc
        simp [hx, h0]
    rw [hpre]
    exact hm_img.union isClosed_closure.measurableSet.compl

end Helpers

/-! ### Logarithmic blow-up of the reflected singular kernel (`\label{est:infi}`) -/

section KernelLogBlowUp

variable {n : ℕ}

/-- **Reflected singular kernel logarithmic blow-up (`\label{est:infi}`)**: there exists a
dimensional constant $c > 0$ such that for every $\lambda \in \mathbb{R}$, $x \in \mathbb{R}^n$,
and $h \in (0, 1/4)$ with $0 < \lambda - x_n \le h/4$,
$$\int_{\Sigma_\lambda \cap B_1(x)} \frac{1}{|x - y^\lambda|^n}\,dy \ge c \log\frac{1}{2h}.$$ -/
theorem exists_const_reflected_kernel_log_bound (hn : 1 ≤ n) :
    ∃ c > 0, ∀ (lam : ℝ) (x : ℝ^[n]) (h : ℝ),
      0 < h → h < 1 / 4 → lastCoord hn x < lam → lam - lastCoord hn x ≤ h / 4 →
      c * Real.log (1 / (2 * h)) ≤
        ∫ y in lowerHalfSpace hn lam ∩ ball x 1,
          1 / ‖x - hyperplaneReflect hn lam y‖ ^ n := by
  let c₀ : ℝ := ((1 / 2 : ℝ) ^ (2 * n - 1)) * volume.real (ball (0 : ℝ^[n - 1]) 1)
  have hvol0 : 0 < volume.real (ball (0 : ℝ^[n - 1]) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : ℝ^[n - 1]) zero_lt_one).ne'
      measure_ball_lt_top.ne
  refine ⟨c₀, by positivity, fun lam x h hh0 hh4 hxlam hxh ↦ ?_⟩
  let T := hyperplaneReflect hn lam
  let S := lowerHalfSpace hn lam ∩ ball x 1
  have hmS : MeasurableSet S :=
    (isOpen_lowerHalfSpace hn lam).measurableSet.inter isOpen_ball.measurableSet
  have hS_pre : T ⁻¹' S = {z : ℝ^[n] | lam < lastCoord hn z ∧ dist z (T x) < 1} := by
    ext z
    simp only [S, mem_preimage, mem_inter_iff, mem_ball, mem_ofPred_eq]
    rw [hyperplaneReflect_mem_lowerHalfSpace_iff, dist_hyperplaneReflect_comm hn lam x z,
      dist_comm]
  have hint_S : IntegrableOn (fun z : ℝ^[n] ↦ 1 / ‖x - z‖ ^ n) (T ⁻¹' S) volume := by
    have hfin : volume (T ⁻¹' S) < ⊤ := by
      rw [T.measurePreserving.measure_preimage hmS.nullMeasurableSet]
      exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    have hden : 0 < lam - lastCoord hn x := sub_pos.mpr hxlam
    have hmeas : Measurable (fun z : ℝ^[n] ↦ 1 / ‖x - z‖ ^ n) :=
      measurable_const.div ((continuous_const.sub continuous_id).norm.pow n).measurable
    refine (integrableOn_const (C := 1 / (lam - lastCoord hn x) ^ n) hfin.ne).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (T.continuous.measurable hmS)] with z hz
    rw [hS_pre] at hz
    have hdist : lam - lastCoord hn x ≤ ‖x - z‖ := by
      have h1 : lam - lastCoord hn x ≤ lastCoord hn (z - x) := by
        rw [lastCoord_sub]; linarith [hz.1]
      rw [norm_sub_rev]
      exact h1.trans ((le_abs_self _).trans (abs_lastCoord_le hn _))
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (pow_pos (lt_of_lt_of_le hden hdist) n)]
    exact one_div_le_one_div_of_le (pow_pos hden n) (pow_le_pow_left₀ hden.le hdist n)
  have hchg : ∫ y in S, 1 / ‖x - T y‖ ^ n = ∫ z in T ⁻¹' S, 1 / ‖x - z‖ ^ n := by
    have hmp := T.measurePreserving.setIntegral_preimage_emb
      T.toHomeomorph.measurableEmbedding (fun y : ℝ^[n] ↦ 1 / ‖x - T y‖ ^ n) S
    rw [← hmp]
    refine setIntegral_congr_fun (T.continuous.measurable hmS) fun z _ ↦ ?_
    dsimp only [T]
    rw [hyperplaneReflect_hyperplaneReflect]
  let B' : Set ℝ^[n - 1] := ball (initCoords hn x) (1 / 8)
  let I : Set ℝ := Ioo (lastCoord hn x + h / 2) (lastCoord hn x + 1 / 4)
  let e := lastSplitMeasurableEquiv hn
  let Hcyl : Set ℝ^[n] := e ⁻¹' (B' ×ˢ I)
  have hHcyl_sub : Hcyl ⊆ T ⁻¹' S := by
    intro z hz
    rw [hS_pre]
    simp only [Hcyl, e, mem_preimage, lastSplitMeasurableEquiv_apply, mem_prod, B', I, mem_ball,
      dist_eq_norm, mem_Ioo] at hz
    refine ⟨by linarith [hz.2.1], ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - T x‖ ^ 2 < 1 := by
      rw [norm_sq_eq_initCoords_sq_add_lastCoord_sq hn (z - T x)]
      simp only [initCoords_sub, lastCoord_sub, T, hyperplaneReflect_initCoords,
        hyperplaneReflect_lastCoord]
      have h1 : ‖initCoords hn z - initCoords hn x‖ ^ 2 ≤ (1 / 8) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz.1.le 2
      have h2 : |lastCoord hn z - (2 * lam - lastCoord hn x)| ≤ 1 / 4 := by
        rw [abs_le]
        constructor <;> linarith [hz.2.1, hz.2.2]
      have h3 : (lastCoord hn z - (2 * lam - lastCoord hn x)) ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith
    nlinarith [norm_nonneg (z - T x)]
  have hmono1 : ∫ z in Hcyl, 1 / ‖x - z‖ ^ n ≤ ∫ z in T ⁻¹' S, 1 / ‖x - z‖ ^ n :=
    setIntegral_mono_set hint_S (Eventually.of_forall fun z ↦ by positivity)
      (Eventually.of_forall fun z hz ↦ hHcyl_sub hz)
  let g : ℝ^[n - 1] × ℝ → ℝ := fun p ↦
    1 / (√(‖p.1 - initCoords hn x‖ ^ 2 + (p.2 - lastCoord hn x) ^ 2)) ^ n
  have hg_eq : ∀ z : ℝ^[n], 1 / ‖x - z‖ ^ n = g (e z) := by
    intro z
    dsimp only [g, e, lastSplitMeasurableEquiv_apply]
    congr 2
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg (z - x)),
      norm_sq_eq_initCoords_sq_add_lastCoord_sq hn (z - x)]
    simp
  have hm_prod : MeasurableSet (B' ×ˢ I) :=
    isOpen_ball.measurableSet.prod isOpen_Ioo.measurableSet
  have hg_int : IntegrableOn g (B' ×ˢ I) (volume.prod volume) := by
    rw [← (measurePreserving_lastSplitMeasurableEquiv hn).integrableOn_comp_preimage
      e.measurableEmbedding]
    exact (hint_S.mono_set hHcyl_sub).congr_fun (fun z _ ↦ hg_eq z) (e.measurable hm_prod)
  have hprod_eq : ∫ z in Hcyl, 1 / ‖x - z‖ ^ n = ∫ t in I, ∫ y' in B', g (y', t) := by
    have h1 : ∫ z in Hcyl, 1 / ‖x - z‖ ^ n = ∫ p in B' ×ˢ I, g p ∂(volume.prod volume) := by
      rw [← (measurePreserving_lastSplitMeasurableEquiv hn).setIntegral_preimage_emb
        e.measurableEmbedding g (B' ×ˢ I)]
      exact setIntegral_congr_fun (e.measurable hm_prod) fun z _ ↦ hg_eq z
    rw [h1, ← setIntegral_prod_swap]
    exact setIntegral_prod (g ∘ Prod.swap) hg_int.swap
  have hinner : ∀ t ∈ I, c₀ * (t - lastCoord hn x)⁻¹ ≤ ∫ y' in B', g (y', t) := by
    intro t ht
    simp only [I, mem_Ioo] at ht
    let s : ℝ := t - lastCoord hn x
    have hs_pos : 0 < s := by dsimp only [s]; linarith [ht.1]
    have hs_lt : s < 1 / 4 := by dsimp only [s]; linarith [ht.2]
    let B_s : Set ℝ^[n - 1] := ball (initCoords hn x) (s / 2)
    have hBs_sub : B_s ⊆ B' := Metric.ball_subset_ball (by linarith)
    have hg_inner_int : IntegrableOn (fun y' : ℝ^[n - 1] ↦ g (y', t)) B' volume := by
      have hfin : volume B' < ⊤ := measure_ball_lt_top
      have hcont : Continuous (fun y' : ℝ^[n - 1] ↦
          √(‖y' - initCoords hn x‖ ^ 2 + (t - lastCoord hn x) ^ 2) ^ n) := by fun_prop
      have hmeas : Measurable (fun y' : ℝ^[n - 1] ↦ g (y', t)) :=
        measurable_const.div hcont.measurable
      refine (integrableOn_const (C := 1 / s ^ n) hfin.ne).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y' _
      have hs_le : s ≤ √(‖y' - initCoords hn x‖ ^ 2 + (t - lastCoord hn x) ^ 2) := by
        rw [← Real.sqrt_sq hs_pos.le]
        exact Real.sqrt_le_sqrt (by dsimp only [s]; linarith [sq_nonneg ‖y' - initCoords hn x‖])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (pow_pos hs_pos n) (pow_le_pow_left₀ hs_pos.le hs_le n)
    have hpt : ∀ y' ∈ B_s, ((1 / 2 : ℝ) ^ n) * s⁻¹ ^ n ≤ g (y', t) := by
      intro y' hy'
      simp only [B_s, mem_ball, dist_eq_norm] at hy'
      have hsqrt_le : √(‖y' - initCoords hn x‖ ^ 2 + (t - lastCoord hn x) ^ 2) ≤ 2 * s := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * s)]
        refine Real.sqrt_le_sqrt ?_
        have h1 : ‖y' - initCoords hn x‖ ^ 2 ≤ (s / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hy'.le 2
        dsimp only [s]
        nlinarith
      have hrew : ((1 / 2 : ℝ) ^ n) * s⁻¹ ^ n = 1 / (2 * s) ^ n := by
        rw [one_div, one_div, ← mul_pow, ← inv_pow, mul_inv, mul_comm]
      rw [hrew]
      exact one_div_le_one_div_of_le
        (pow_pos (Real.sqrt_pos.mpr (by dsimp only [s]; positivity)) n)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le n)
    have hconst_int : ∫ _y' in B_s, ((1 / 2 : ℝ) ^ n) * s⁻¹ ^ n ≤ ∫ y' in B_s, g (y', t) :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hg_inner_int.mono_set hBs_sub) isOpen_ball.measurableSet hpt
    have hBs_mono : ∫ y' in B_s, g (y', t) ≤ ∫ y' in B', g (y', t) :=
      setIntegral_mono_set hg_inner_int (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun _ hy ↦ hBs_sub hy)
    rw [setIntegral_const, smul_eq_mul,
      volume_real_ball_initCoords hn (initCoords hn x) (half_pos hs_pos)] at hconst_int
    have hpow_alg :
        ((s / 2) ^ (n - 1) * volume.real (ball (0 : ℝ^[n - 1]) 1)) *
          (((1 / 2 : ℝ) ^ n) * s⁻¹ ^ n) = c₀ * s⁻¹ := by
      dsimp only [c₀]
      have hpow_one : s ^ (n - 1) * s⁻¹ ^ (n - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow]
      have hs_pow : s ^ (n - 1) * s⁻¹ ^ n = s⁻¹ := by
        have hn_eq : s⁻¹ ^ n = s⁻¹ ^ (n - 1) * s⁻¹ := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        rw [hn_eq, ← mul_assoc, hpow_one, one_mul]
      have htwo_pow : ((1 / 2 : ℝ) ^ (n - 1)) * ((1 / 2 : ℝ) ^ n) = (1 / 2 : ℝ) ^ (2 * n - 1) := by
        rw [← pow_add]
        congr 1
        omega
      have hhalf_pow : (s / 2) ^ (n - 1) = ((1 / 2 : ℝ) ^ (n - 1)) * s ^ (n - 1) := by
        rw [div_eq_mul_inv, mul_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, mul_comm]
      have h1 : ((s / 2) ^ (n - 1) * volume.real (ball (0 : ℝ^[n - 1]) 1)) *
            (((1 / 2 : ℝ) ^ n) * s⁻¹ ^ n) =
          (((1 / 2 : ℝ) ^ (n - 1)) * ((1 / 2 : ℝ) ^ n)) *
            volume.real (ball (0 : ℝ^[n - 1]) 1) * (s ^ (n - 1) * s⁻¹ ^ n) := by
        rw [hhalf_pow]
        ring
      rw [h1, htwo_pow, hs_pow]
    linarith
  have houter_int : c₀ * ∫ t in I, (t - lastCoord hn x)⁻¹ ≤ ∫ t in I, ∫ y' in B', g (y', t) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ c₀ * (t - lastCoord hn x)⁻¹) I volume := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Icc_self
      refine ContinuousOn.integrableOn_Icc ?_
      refine continuousOn_const.mul
        (ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_)
      simp only [mem_Icc] at ht
      linarith [ht.1]
    have h2 : IntegrableOn (fun t : ℝ ↦ ∫ y' in B', g (y', t)) I volume := by
      have hswap : Integrable (g ∘ Prod.swap) ((volume.restrict I).prod (volume.restrict B')) := by
        rw [Measure.prod_restrict]
        exact hg_int.swap
      exact hswap.integral_prod_left
    rw [← integral_const_mul]
    refine setIntegral_mono_on h1 h2 isOpen_Ioo.measurableSet fun t ht ↦ hinner t ht
  have heval_log : ∫ t in I, (t - lastCoord hn x)⁻¹ = Real.log (1 / (2 * h)) := by
    have hle : lastCoord hn x + h / 2 ≤ lastCoord hn x + 1 / 4 := by linarith
    have heq1 : ∫ t in I, (t - lastCoord hn x)⁻¹ =
        ∫ t in (lastCoord hn x + h / 2)..(lastCoord hn x + 1 / 4), (t - lastCoord hn x)⁻¹ := by
      rw [← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hle]
    rw [heq1, intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s⁻¹) (lastCoord hn x)]
    simp only [add_sub_cancel_left]
    rw [integral_inv_of_pos (half_pos hh0) (by norm_num)]
    congr 1
    field_simp [hh0.ne']
    ring
  rw [hchg]
  rw [heval_log] at houter_int
  linarith [hmono1, hprod_eq, houter_int]

end KernelLogBlowUp

/-! ### Moving-planes boundary estimate (`\label{lem:two}`) -/

section BoundaryEstimate

variable {n : ℕ}

/-- Pointwise nonnegativity of $w_\lambda$ on $A_\lambda$ and vanishing on $D_\lambda$ for any
function positive on $\Omega_\varphi$ and zero outside $\Omega_\varphi$. -/
private lemma reflectedDiff_nonneg_reflectedGapSet_and_zero_exterior (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} {u : ℝ^[n] → ℝ}
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0) (lam : ℝ) :
    (∀ y ∈ reflectedGapSet hn φ lam, 0 ≤ reflectedDiff hn u lam y) ∧
      (∀ y ∈ exteriorHalfSet hn φ lam, reflectedDiff hn u lam y = 0) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_reflectedGapSet_iff, mem_reflectedEpigraph_iff] at hy
    simp [reflectedDiff_apply, reflectedFn_apply, (hu_pos _ hy.1).le, hu_zero _ hy.2]
  · rw [mem_exteriorHalfSet_iff, mem_reflectedEpigraph_iff] at hy
    have hy_not : y ∉ epigraphSet hn φ := fun hy_ep ↦
      hy.2 ((mem_reflectedEpigraph_iff hn φ lam y).mp
        (epigraphSlice_subset_reflectedEpigraph hn φ lam
          ((mem_epigraphSlice_iff hn φ lam y).mpr
            ⟨(mem_epigraphSet_iff hn φ y).mp hy_ep, (mem_lowerHalfSpace_iff hn lam y).mp hy.1⟩)))
    simp [reflectedDiff_apply, reflectedFn_apply, hu_zero _ hy.2, hu_zero _ hy_not]

/-- Uniform bound on $|w_\lambda(y)|$ for $y \in H_{\lambda_0 + 1}$ and
$\lambda \in [\lambda_0, \lambda_0 + 1]$. -/
private lemma exists_uniform_bound_reflectedDiff (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ}
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0) (lam₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ lam ∈ Icc lam₀ (lam₀ + 1),
      ∀ y ∈ epigraphSlice hn φ (lam₀ + 1), |reflectedDiff hn u lam y| ≤ M := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_subset_closedBall (0 : ℝ^[n]) |>.mp
    (isBounded_epigraphSlice hn hφ (lam₀ + 1))
  let R₁ : ℝ := 3 * max R₀ 0 + 2 * (|lam₀| + 1)
  let K : Set ℝ^[n] := closure (epigraphSet hn φ) ∩ closedBall 0 R₁
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℝ^[n]) R₁).inter_left isClosed_closure
  have hK_sub : K ⊆ closure (epigraphSet hn φ) := inter_subset_left
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hu_cont.mono hK_sub)
  let M₁ : ℝ := max M₀ 0
  have hu_le : ∀ z : ℝ^[n], ‖z‖ ≤ R₁ → |u z| ≤ M₁ := by
    intro z hz
    by_cases hcl : z ∈ closure (epigraphSet hn φ)
    · have hzK : z ∈ K := ⟨hcl, by simpa [mem_closedBall, dist_zero_right] using hz⟩
      have h1 := (hM₀ z hzK).trans (le_max_left M₀ 0)
      rwa [Real.norm_eq_abs] at h1
    · have hnot : z ∉ epigraphSet hn φ := fun h ↦ hcl (subset_closure h)
      rw [hu_zero z hnot, abs_zero]
      exact le_max_right M₀ 0
  refine ⟨2 * M₁, by positivity, fun lam hlam y hy ↦ ?_⟩
  have hR₀_le : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
  have hR₀_nonneg : 0 ≤ max R₀ 0 := le_max_right R₀ 0
  have hy_norm : ‖y‖ ≤ R₁ := by
    have hy0 : ‖y‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hy
    have hlam_abs : 0 ≤ 2 * (|lam₀| + 1) := by positivity
    dsimp only [R₁]
    linarith
  have href_norm : ‖hyperplaneReflect hn lam y‖ ≤ R₁ := by
    have heq : hyperplaneReflect hn lam y =
        y + (2 * (lam - lastCoord hn y)) • lastUnitVec hn := by
      rw [eq_iff_initCoords_and_lastCoord hn]
      simp only [hyperplaneReflect_initCoords, initCoords_add, initCoords_smul,
        initCoords_lastUnitVec, smul_zero, add_zero, hyperplaneReflect_lastCoord, lastCoord_add,
        lastCoord_smul, lastCoord_lastUnitVec, mul_one, true_and]
      ring
    have hy0 : ‖y‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hy
    have hyn_abs : |lastCoord hn y| ≤ R₀ := (abs_lastCoord_le hn y).trans hy0
    have hlam_abs : |lam| ≤ |lam₀| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hlam.1, hlam.2, neg_abs_le lam₀, le_abs_self lam₀]
    rw [heq]
    calc ‖y + (2 * (lam - lastCoord hn y)) • lastUnitVec hn‖
      ≤ ‖y‖ + ‖(2 * (lam - lastCoord hn y)) • lastUnitVec hn‖ := norm_add_le _ _
      _ = ‖y‖ + 2 * |lam - lastCoord hn y| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, norm_lastUnitVec, mul_one]
      _ ≤ R₀ + 2 * (|lam| + |lastCoord hn y|) := by
        have := abs_sub lam (lastCoord hn y)
        linarith
      _ ≤ R₁ := by
        dsimp only [R₁]
        linarith
  rw [reflectedDiff_apply, reflectedFn_apply]
  calc |u (hyperplaneReflect hn lam y) - u y|
    ≤ |u (hyperplaneReflect hn lam y)| + |u y| := abs_sub _ _
    _ ≤ M₁ + M₁ := add_le_add (hu_le _ href_norm) (hu_le _ hy_norm)
    _ = 2 * M₁ := by ring

/-- Interior closed ball positivity persistence for $w_{\lambda_k}$ as $\lambda_k \to \lambda_0$.
-/
private lemma exists_closedBall_pos_eventually (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ}
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀)) :
    ∃ z₀ : ℝ^[n], ∃ r > 0, ∃ m₀ > 0,
      closedBall z₀ r ⊆ epigraphSlice hn φ lam₀ ∧
        ∀ᶠ k in atTop,
          closedBall z₀ r ⊆ epigraphSlice hn φ (lam k) ∧
            ∀ y ∈ closedBall z₀ r, m₀ ≤ reflectedDiff hn u (lam k) y := by
  obtain ⟨z₀, hz₀⟩ := epigraphSlice_nonempty hn hφ hlam₀
  obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_epigraphSlice hn hφ lam₀) z₀ hz₀
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcb_sub : closedBall z₀ r ⊆ epigraphSlice hn φ lam₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_sub
  have hw₀_cont : ContinuousOn (reflectedDiff hn u lam₀) (closedBall z₀ r) :=
    (continuousOn_reflectedDiff_closure_epigraphSlice hu_cont lam₀).mono
      (hcb_sub.trans subset_closure)
  have hcb_ne : (closedBall z₀ r).Nonempty := ⟨z₀, mem_closedBall_self hr.le⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedBall z₀ r).exists_isMinOn hcb_ne hw₀_cont
  let m₁ : ℝ := reflectedDiff hn u lam₀ y₀
  have hm₁ : 0 < m₁ := hw₀_pos y₀ (hcb_sub hy₀_mem)
  let P : Set (ℝ × ℝ^[n]) := Icc lam₀ (lam₀ + 1) ×ˢ closedBall z₀ r
  have hP_comp : IsCompact P := isCompact_Icc.prod (isCompact_closedBall z₀ r)
  let G : ℝ × ℝ^[n] → ℝ := fun p ↦ reflectedDiff hn u p.1 p.2
  have hG_cont : ContinuousOn G P := by
    have href_map : MapsTo (fun p : ℝ × ℝ^[n] ↦ hyperplaneReflect hn p.1 p.2) P
        (closure (epigraphSet hn φ)) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      have hy_sl := hcb_sub hy
      rw [mem_epigraphSlice_iff] at hy_sl
      refine subset_closure ?_
      rw [mem_epigraphSet_iff, hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
      linarith [ht.1]
    have h1 : ContinuousOn (fun p : ℝ × ℝ^[n] ↦ u (hyperplaneReflect hn p.1 p.2)) P := by
      refine hu_cont.comp ?_ href_map
      have heq : (fun p : ℝ × ℝ^[n] ↦ hyperplaneReflect hn p.1 p.2) =
          fun p ↦ snocCoord hn (initCoords hn p.2) (2 * p.1 - lastCoord hn p.2) :=
        funext fun p ↦ hyperplaneReflect_apply hn p.1 p.2
      rw [heq]
      exact (continuous_snocCoord hn).continuousOn.comp
        (((continuous_initCoords hn).comp continuous_snd).prodMk
          ((continuous_const.mul continuous_fst).sub
            ((continuous_lastCoord hn).comp continuous_snd))).continuousOn (mapsTo_univ _ _)
    have h2 : ContinuousOn (fun p : ℝ × ℝ^[n] ↦ u p.2) P :=
      hu_cont.comp continuous_snd.continuousOn fun p hp ↦
        subset_closure
          ((mem_epigraphSet_iff hn φ p.2).mpr ((mem_epigraphSlice_iff hn φ lam₀ p.2).mp
            (hcb_sub hp.2)).1)
    simp only [G, reflectedDiff_apply, reflectedFn_apply]
    exact h1.sub h2
  have huc : UniformContinuousOn G P := hP_comp.uniformContinuousOn_of_continuous hG_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (m₁ / 2) (half_pos hm₁)
  refine ⟨z₀, r, hr, m₁ / 2, half_pos hm₁, hcb_sub, ?_⟩
  have hev_lam : ∀ᶠ k in atTop, lam k < lam₀ + 1 ∧ dist (lam k) lam₀ < δ :=
    (hlam_tendsto.eventually (gt_mem_nhds (by linarith))).and
      (Metric.tendsto_nhds.mp hlam_tendsto δ hδ_pos)
  filter_upwards [hev_lam] with k ⟨hk1, hkδ⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_sl := hcb_sub hy
    rw [mem_epigraphSlice_iff] at hy_sl ⊢
    exact ⟨hy_sl.1, lt_trans hy_sl.2 (hlam_gt k)⟩
  · have hp1 : (lam k, y) ∈ P := ⟨⟨(hlam_gt k).le, hk1.le⟩, hy⟩
    have hp0 : (lam₀, y) ∈ P := ⟨⟨le_rfl, by linarith⟩, hy⟩
    have hdist_p : dist (lam k, y) (lam₀, y) < δ := by
      simpa [Prod.dist_eq] using hkδ
    have hdiff := hδ (lam k, y) hp1 (lam₀, y) hp0 hdist_p
    rw [Real.dist_eq] at hdiff
    have hy_min : m₁ ≤ G (lam₀, y) := hy₀_min hy
    linarith [(abs_lt.mp hdiff).1]

/-- **Boundary estimate (`\label{lem:two}`, eventual strict upper bound for $(-\Delta)^L$)**:
under the hypotheses of the moving-planes boundary configuration, there exists $c < 0$ such that
$(-\Delta)^L w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \le c$ for all sufficiently large $k$. -/
theorem eventually_le_neg_logLaplacianPV_div (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀) :
    ∃ c < 0, ∀ᶠ k in atTop,
      logLaplacianPV (reflectedDiff hn u (lam k)) (x k) / (lam k - lastCoord hn (x k)) ≤ c := by
  obtain ⟨z₀, r, hr, m₀, hm₀, hcb_sub0, hev_ball⟩ :=
    exists_closedBall_pos_eventually hn hφ hu_cont hlam₀ hw₀_pos hlam_gt hlam_tendsto
  obtain ⟨M_w, hM_w, hbound_w⟩ := exists_uniform_bound_reflectedDiff hn hφ hu_cont hu_zero lam₀
  have hu_meas : Measurable u := measurable_of_continuousOn_closure_epigraph hn hu_cont hu_zero
  let w : ℕ → ℝ^[n] → ℝ := fun k ↦ reflectedDiff hn u (lam k)
  let δ : ℕ → ℝ := fun k ↦ lam k - lastCoord hn (x k)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦
    sub_pos.mpr ((mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)).2
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hlim_x : Tendsto (fun k ↦ lastCoord hn (x k)) atTop (𝓝 lam₀) :=
      hx₀_bdry ▸ ((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto
    simpa [δ, sub_self] using hlam_tendsto.sub hlim_x
  let K : ℕ → ℝ^[n] → ℝ := fun k y ↦
    (1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n) * w k y
  have hK_meas : ∀ k, Measurable (K k) := by
    intro k
    have hw_meas : Measurable (w k) := by
      dsimp only [w]
      rw [reflectedDiff_def, reflectedFn_def]
      exact (hu_meas.comp (hyperplaneReflect hn (lam k)).continuous.measurable).sub hu_meas
    have hk_meas : Measurable (fun y : ℝ^[n] ↦
        1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n) :=
      (measurable_const.div ((continuous_const.sub
        (hyperplaneReflect hn (lam k)).continuous).norm.pow n).measurable).sub
        (measurable_const.div ((continuous_const.sub continuous_id).norm.pow n).measurable)
    exact hk_meas.mul hw_meas
  let B : ℝ := max 1 ((‖x₀‖ + 1) + (‖z₀‖ + r) + 2 * ((|lam₀| + 1) + (‖z₀‖ + r)))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hη₁ : 0 < lam₀ - (lastCoord hn z₀ + r) := by
    have hz_pt : z₀ + r • lastUnitVec hn ∈ closedBall z₀ r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, norm_lastUnitVec, mul_one]
    have hz_sl := hcb_sub0 hz_pt
    rw [mem_epigraphSlice_iff, lastCoord_add, lastCoord_smul, lastCoord_lastUnitVec, mul_one]
      at hz_sl
    linarith [hz_sl.2]
  let η₁ : ℝ := lam₀ - (lastCoord hn z₀ + r)
  let c_ball : ℝ := (2 * η₁ * m₀) / B ^ (n + 2)
  have hc_ball : 0 < c_ball := by dsimp only [c_ball]; positivity
  let c₂ : ℝ := c_ball * volume.real (ball z₀ r)
  have hvol_ball : 0 < volume.real (ball z₀ r) :=
    ENNReal.toReal_pos (measure_ball_pos volume z₀ hr).ne' measure_ball_lt_top.ne
  have hc₂ : 0 < c₂ := mul_pos hc_ball hvol_ball
  let H₁ : Set ℝ^[n] := epigraphSlice hn φ (lam₀ + 1)
  have hmH₁ : MeasurableSet H₁ := (isOpen_epigraphSlice hn hφ (lam₀ + 1)).measurableSet
  have hH₁_fin : volume H₁ < ⊤ := (isBounded_epigraphSlice hn hφ (lam₀ + 1)).measure_lt_top
  let R : ℕ → Set ℝ^[n] := fun k ↦
    (epigraphSlice hn φ (lam k) \ ball (x k) 1) \ closedBall z₀ r
  have hmR : ∀ k, MeasurableSet (R k) := fun k ↦
    ((isOpen_epigraphSlice hn hφ (lam k)).measurableSet.diff isOpen_ball.measurableSet).diff
      isClosed_closedBall.measurableSet
  let L_h : ℝ := max ((lam₀ + 1) - epigraphInf φ) 0
  have hLh_nonneg : 0 ≤ L_h := le_max_right _ 0
  let C_dom : ℝ := 2 * (n : ℝ) * L_h * M_w
  let F : ℕ → ℝ^[n] → ℝ := fun k y ↦
    if lam k < lam₀ + 1 then max ((R k).indicator (fun z ↦ K k z / δ k) y) 0 else 0
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict H₁) := by
    intro k
    by_cases hk : lam k < lam₀ + 1
    · simp only [F, hk, ↓reduceIte]
      exact (((hK_meas k).div_const (δ k)).indicator (hmR k)).sup measurable_const
        |>.aestronglyMeasurable
    · simp only [F, hk, ↓reduceIte]
      exact aestronglyMeasurable_const
  have hF_bound : ∀ k, ∀ᵐ y ∂(volume.restrict H₁), ‖F k y‖ ≤ C_dom := by
    intro k
    filter_upwards [ae_restrict_mem hmH₁] with y hyH₁
    by_cases hk : lam k < lam₀ + 1
    · simp only [F, hk, ↓reduceIte]
      have hnonneg : 0 ≤ max ((R k).indicator (fun z ↦ K k z / δ k) y) 0 := le_max_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, max_le_iff]
      refine ⟨?_, by dsimp only [C_dom]; positivity⟩
      by_cases hyR : y ∈ R k
      · rw [indicator_of_mem hyR, div_le_iff₀ (hδ_pos k)]
        have hy_sl : y ∈ epigraphSlice hn φ (lam k) := hyR.1.1
        have hy_out : 1 ≤ ‖x k - y‖ := by
          simpa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] using hyR.1.2
        have hx_sig : x k ∈ lowerHalfSpace hn (lam k) :=
          epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
        have hy_sig : y ∈ lowerHalfSpace hn (lam k) :=
          epigraphSlice_subset_lowerHalfSpace hn φ (lam k) hy_sl
        have hker : 1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n ≤
            2 * (n : ℝ) * δ k * (lam k - lastCoord hn y) :=
          one_div_norm_pow_sub_reflect_le_of_one_le hn hx_sig hy_sig hy_out
        have hker_abs : |1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n| ≤
            2 * (n : ℝ) * δ k * L_h := by
          have hneg_k : 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n ≤ 0 :=
            (reflection_kernel_diff_neg hn hx_sig hy_sig fun h ↦ by
              subst h; rw [sub_self, norm_zero] at hy_out; linarith).le
          rw [abs_of_nonpos hneg_k, neg_sub]
          have hly : lam k - lastCoord hn y ≤ L_h := by
            have hy_ep : y ∈ epigraphSet hn φ :=
              (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ (lam k) y).mp hy_sl).1
            have hinf : epigraphInf φ < lastCoord hn y :=
              epigraphInf_lt_lastCoord_of_mem hn hφ hy_ep
            exact le_trans (by linarith) (le_max_left _ 0)
          exact hker.trans (mul_le_mul_of_nonneg_left hly (by have := hδ_pos k; positivity))
        have hw_abs : |w k y| ≤ M_w :=
          hbound_w (lam k) ⟨(hlam_gt k).le, hk.le⟩ y hyH₁
        have hK_le : K k y ≤ |K k y| := le_abs_self _
        have hK_abs : |K k y| ≤ (2 * (n : ℝ) * δ k * L_h) * M_w := by
          dsimp only [K]
          rw [abs_mul]
          exact mul_le_mul hker_abs hw_abs (abs_nonneg _) (by have := hδ_pos k; positivity)
        calc K k y
          ≤ |K k y| := hK_le
          _ ≤ (2 * (n : ℝ) * δ k * L_h) * M_w := hK_abs
          _ = C_dom * δ k := by dsimp only [C_dom]; ring
      · rw [indicator_of_notMem hyR]
        dsimp only [C_dom]; positivity
    · simp only [F, hk, ↓reduceIte, norm_zero]
      dsimp only [C_dom]; positivity
  have hF_tendsto : ∀ᵐ y ∂(volume.restrict H₁), Tendsto (fun k ↦ F k y) atTop (𝓝 0) := by
    let Nset : Set ℝ^[n] := frontier (epigraphSet hn φ) ∪ hyperplaneSlice hn lam₀
    have hN_null : volume Nset = 0 :=
      measure_union_null (volume_frontier_epigraphSet_eq_zero hn hφ)
        (volume_hyperplaneSlice_eq_zero hn lam₀)
    have hae : ∀ᵐ y ∂(volume.restrict H₁), y ∈ H₁ \ Nset := by
      rw [ae_restrict_iff' hmH₁]
      have hsub : {y : ℝ^[n] | y ∈ H₁ → y ∈ H₁ \ Nset}ᶜ ⊆ Nset := by
        intro y hy
        simp only [mem_compl_iff, mem_ofPred_eq, Set.mem_sdiff, not_imp, not_and, not_not] at hy
        exact hy.2 hy.1
      exact ae_iff.mpr (measure_mono_null hsub hN_null)
    filter_upwards [hae] with y ⟨hyH₁, hyN⟩
    simp only [Nset, mem_union, mem_hyperplaneSlice_iff, not_or] at hyN
    have hy_ep : y ∈ epigraphSet hn φ :=
      (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ (lam₀ + 1) y).mp hyH₁).1
    rcases lt_or_gt_of_ne hyN.2 with hylt | hygt
    · have hy_sl0 : y ∈ epigraphSlice hn φ lam₀ :=
        (mem_epigraphSlice_iff hn φ lam₀ y).mpr ⟨(mem_epigraphSet_iff hn φ y).mp hy_ep, hylt⟩
      have href0_ep : hyperplaneReflect hn lam₀ y ∈ epigraphSet hn φ :=
        (mem_reflectedEpigraph_iff hn φ lam₀ y).mp
          (epigraphSlice_subset_reflectedEpigraph hn φ lam₀ hy_sl0)
      have hw_tend : Tendsto (fun k ↦ w k y) atTop (𝓝 (reflectedDiff hn u lam₀ y)) := by
        have href_tend : Tendsto (fun k ↦ hyperplaneReflect hn (lam k) y) atTop
            (𝓝 (hyperplaneReflect hn lam₀ y)) := by
          have hcomp : (fun k ↦ hyperplaneReflect hn (lam k) y) =
              fun k ↦ snocCoord hn (initCoords hn y) (2 * lam k - lastCoord hn y) :=
            funext fun k ↦ hyperplaneReflect_apply hn (lam k) y
          rw [hcomp, hyperplaneReflect_apply]
          exact ((continuous_snocCoord hn).tendsto _).comp
            (tendsto_const_nhds.prodMk_nhds ((hlam_tendsto.const_mul 2).sub tendsto_const_nhds))
        have href_cl : ∀ k, hyperplaneReflect hn (lam k) y ∈ closure (epigraphSet hn φ) := by
          intro k
          refine subset_closure ?_
          rw [mem_epigraphSet_iff] at hy_ep ⊢
          rw [hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
          linarith [hy_ep, hlam_gt k]
        have hu_ref_tend : Tendsto (fun k ↦ u (hyperplaneReflect hn (lam k) y)) atTop
            (𝓝 (u (hyperplaneReflect hn lam₀ y))) :=
          (hu_cont (hyperplaneReflect hn lam₀ y) (subset_closure href0_ep)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ href_tend
              (Eventually.of_forall href_cl))
        simp_rw [w, reflectedDiff_apply, reflectedFn_apply]
        exact hu_ref_tend.sub tendsto_const_nhds
      have hw_pos_ev : ∀ᶠ k in atTop, 0 < w k y :=
        hw_tend.eventually (lt_mem_nhds (hw₀_pos y hy_sl0))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw_pos_ev] with k hwk
      symm
      dsimp only [F]
      split_ifs with hk
      · rw [max_eq_right_iff]
        by_cases hyR : y ∈ R k
        · rw [indicator_of_mem hyR]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (hδ_pos k).le
          have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
          have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) hyR.1.1
          have hne : x k ≠ y := fun h ↦ by subst h; linarith [hx_neg k]
          exact mul_nonpos_of_nonpos_of_nonneg
            (reflection_kernel_diff_neg hn hx_sig hy_sig hne).le hwk.le
        · rw [indicator_of_notMem hyR]
      · rfl
    · have hnotR : ∀ᶠ k in atTop, y ∉ R k := by
        filter_upwards [hlam_tendsto.eventually (gt_mem_nhds hygt)] with k hlk hR
        have hy_lt : lastCoord hn y < lam k :=
          ((mem_epigraphSlice_iff hn φ (lam k) y).mp hR.1.1).2
        linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnotR] with k hkR
      symm
      dsimp only [F]
      split_ifs with hk
      · simp [indicator_of_notMem hkR]
      · rfl
  have hdom_tendsto : Tendsto (fun k ↦ ∫ y in H₁, F k y) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ : ℝ^[n] ↦ C_dom) hF_meas
      (integrableOn_const hH₁_fin.ne) hF_bound hF_tendsto
  have hev_rem : ∀ᶠ k in atTop, ∫ y in R k, K k y / δ k ≤ c₂ / 2 := by
    have hev1 := hdom_tendsto.eventually (gt_mem_nhds (half_pos hc₂))
    have hev2 := hlam_tendsto.eventually (gt_mem_nhds (by linarith : lam₀ < lam₀ + 1))
    filter_upwards [hev1, hev2] with k hk_int hk_lam
    have hR_sub : R k ⊆ H₁ := fun y hy ↦ by
      have hy_sl := (mem_epigraphSlice_iff hn φ (lam k) y).mp hy.1.1
      exact (mem_epigraphSlice_iff hn φ (lam₀ + 1) y).mpr ⟨hy_sl.1, lt_trans hy_sl.2 hk_lam⟩
    have hK_R_int : IntegrableOn (fun y ↦ K k y / δ k) (R k) volume := by
      have hfin : volume (R k) < ⊤ := (measure_mono hR_sub).trans_lt hH₁_fin
      refine (integrableOn_const (C := C_dom) hfin.ne).mono'
        ((hK_meas k).div_const (δ k)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hmR k)] with y hyR
      have hy_sl : y ∈ epigraphSlice hn φ (lam k) := hyR.1.1
      have hy_out : 1 ≤ ‖x k - y‖ := by
        simpa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] using hyR.1.2
      have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
      have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) hy_sl
      have hker : 1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n ≤
          2 * (n : ℝ) * δ k * (lam k - lastCoord hn y) :=
        one_div_norm_pow_sub_reflect_le_of_one_le hn hx_sig hy_sig hy_out
      have hker_abs : |1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n| ≤
          2 * (n : ℝ) * δ k * L_h := by
        have hneg_k : 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n ≤ 0 :=
          (reflection_kernel_diff_neg hn hx_sig hy_sig fun h ↦ by
            subst h; rw [sub_self, norm_zero] at hy_out; linarith).le
        rw [abs_of_nonpos hneg_k, neg_sub]
        have hly : lam k - lastCoord hn y ≤ L_h := by
          have hy_ep : y ∈ epigraphSet hn φ :=
            (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ (lam k) y).mp hy_sl).1
          have hinf : epigraphInf φ < lastCoord hn y :=
            epigraphInf_lt_lastCoord_of_mem hn hφ hy_ep
          exact le_trans (by linarith) (le_max_left _ 0)
        exact hker.trans (mul_le_mul_of_nonneg_left hly (by have := hδ_pos k; positivity))
      have hw_abs : |w k y| ≤ M_w :=
        hbound_w (lam k) ⟨(hlam_gt k).le, hk_lam.le⟩ y (hR_sub hyR)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hδ_pos k), div_le_iff₀ (hδ_pos k)]
      dsimp only [K]
      rw [abs_mul]
      calc |1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n| * |w k y|
        ≤ (2 * (n : ℝ) * δ k * L_h) * M_w :=
          mul_le_mul hker_abs hw_abs (abs_nonneg _) (by have := hδ_pos k; positivity)
        _ = C_dom * δ k := by dsimp only [C_dom]; ring
    have hind_eq : ∫ y in R k, K k y / δ k =
        ∫ y in H₁, (R k).indicator (fun z ↦ K k z / δ k) y := by
      rw [setIntegral_indicator (hmR k), inter_eq_self_of_subset_right hR_sub]
    have hF_int : IntegrableOn (F k) H₁ volume :=
      (integrableOn_const hH₁_fin.ne).mono' (hF_meas k) (hF_bound k)
    have hind_int : IntegrableOn ((R k).indicator (fun z ↦ K k z / δ k)) H₁ volume := by
      rw [integrableOn_indicator_iff (hmR k).nullMeasurableSet, inter_eq_self_of_subset_left hR_sub]
      exact hK_R_int
    have hle_F : ∫ y in H₁, (R k).indicator (fun z ↦ K k z / δ k) y ≤ ∫ y in H₁, F k y := by
      refine setIntegral_mono_on hind_int hF_int hmH₁ fun y _ ↦ ?_
      simp only [F, hk_lam, ↓reduceIte, le_max_left]
    linarith
  refine ⟨-(logLaplacianConst n * (c₂ / 2)),
    neg_lt_zero.mpr (mul_pos (logLaplacianConst_pos hn) (half_pos hc₂)), ?_⟩
  have hev_lam1 : ∀ᶠ k in atTop, lam k < lam₀ + 1 :=
    hlam_tendsto.eventually (gt_mem_nhds (by linarith))
  have hev_x1 : ∀ᶠ k in atTop, dist (x k) x₀ < 1 :=
    Metric.tendsto_nhds.mp hx_tendsto 1 zero_lt_one
  have hev_δ : ∀ᶠ k in atTop, δ k < 1 :=
    hδ_tendsto.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hev_ball, hev_rem, hev_lam1, hev_x1, hev_δ] with
    k hk_ball hk_rem hk_lam1 hk_x1 hk_δ
  have hanti : ∀ y : ℝ^[n], w k (hyperplaneReflect hn (lam k) y) = -w k y :=
    reflectedDiff_hyperplaneReflect hn u (lam k)
  obtain ⟨hA, hD⟩ :=
    reflectedDiff_nonneg_reflectedGapSet_and_zero_exterior hn hu_pos hu_zero (lam k)
  have hpv := logLaplacianPV_le_of_isMinOn_antisymmetric_ball hn hφ
    (inLogTailSpace_reflectedDiff hn huL (lam k)) (isC11LocOn_reflectedDiff hφ huC (lam k))
    hanti hA hD (hx_mem k) (hx_min k) (hx_neg k) hr hk_ball.1
    (fun y hy ↦ le_trans hm₀.le (hk_ball.2 y hy))
  have hI1_nonpos : w k (x k) *
      (∫ y in (lowerHalfSpace hn (lam k) ∩ ball (x k) 1) \ closedBall z₀ r,
        1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hx_neg k).le
      (setIntegral_nonneg
        (((isOpen_lowerHalfSpace hn (lam k)).measurableSet.inter isOpen_ball.measurableSet).diff
          isClosed_closedBall.measurableSet)
        fun _ _ ↦ by positivity)
  have hK_out_int : IntegrableOn (K k) (epigraphSlice hn φ (lam k) \ ball (x k) 1) volume := by
    have hfin : volume (epigraphSlice hn φ (lam k) \ ball (x k) 1) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt (isBounded_epigraphSlice hn hφ (lam k)).measure_lt_top
    refine (integrableOn_const (C := 2 * M_w) hfin.ne).mono'
      (hK_meas k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem
      ((isOpen_epigraphSlice hn hφ (lam k)).measurableSet.diff isOpen_ball.measurableSet)] with y hy
    have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
    have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) hy.1
    have hy_out : 1 ≤ ‖x k - y‖ := by
      simpa [mem_ball, not_lt, dist_eq_norm, norm_sub_rev] using hy.2
    have hneg_k : 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n ≤ 0 :=
      (reflection_kernel_diff_neg hn hx_sig hy_sig fun h ↦ by
        subst h; rw [sub_self, norm_zero] at hy_out; linarith).le
    have hker_abs : |1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n - 1 / ‖x k - y‖ ^ n| ≤ 2 := by
      rw [abs_of_nonpos hneg_k, neg_sub]
      have h1 : 1 / ‖x k - y‖ ^ n ≤ 1 :=
        div_le_one_of_le₀ (one_le_pow₀ hy_out) (by positivity)
      have h2 : 0 ≤ 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n := by positivity
      linarith
    have hy_H₁ : y ∈ H₁ := by
      have hy_sl := (mem_epigraphSlice_iff hn φ (lam k) y).mp hy.1
      exact (mem_epigraphSlice_iff hn φ (lam₀ + 1) y).mpr ⟨hy_sl.1, lt_trans hy_sl.2 hk_lam1⟩
    have hw_abs : |w k y| ≤ M_w := hbound_w (lam k) ⟨(hlam_gt k).le, hk_lam1.le⟩ y hy_H₁
    rw [Real.norm_eq_abs]
    dsimp only [K]
    rw [abs_mul]
    exact mul_le_mul hker_abs hw_abs (abs_nonneg _) (by positivity)
  have hsplit_out :
      ∫ y in epigraphSlice hn φ (lam k) \ ball (x k) 1, K k y =
        (∫ y in (epigraphSlice hn φ (lam k) \ ball (x k) 1) ∩ closedBall z₀ r, K k y) +
          (∫ y in R k, K k y) := by
    conv_lhs => rw [← Set.inter_union_sdiff (epigraphSlice hn φ (lam k) \ ball (x k) 1)
      (closedBall z₀ r)]
    exact setIntegral_union
      (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ by
        simp only [mem_inter_iff, Set.mem_sdiff] at hy₁ hy₂
        exact hy₂.2 hy₁.2)
      (((isOpen_epigraphSlice hn hφ (lam k)).measurableSet.diff isOpen_ball.measurableSet).diff
        isClosed_closedBall.measurableSet)
      (hK_out_int.mono_set inter_subset_left) (hK_out_int.mono_set sdiff_subset)
  have hx_not_cb : x k ∉ closedBall z₀ r := fun hmem ↦ by
    linarith [hk_ball.2 (x k) hmem, hx_neg k]
  have hK_cb_int : IntegrableOn (K k) (closedBall z₀ r) volume := by
    have hcont_K : ContinuousOn (K k) (closedBall z₀ r) := by
      have hcont_w : ContinuousOn (w k) (closedBall z₀ r) :=
        (continuousOn_reflectedDiff_closure_epigraphSlice hu_cont (lam k)).mono
          ((hk_ball.1).trans subset_closure)
      have hc1 : Continuous (fun y : ℝ^[n] ↦ ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n) :=
        (continuous_const.sub (hyperplaneReflect hn (lam k)).continuous).norm.pow n
      have hc2 : Continuous (fun y : ℝ^[n] ↦ ‖x k - y‖ ^ n) := by fun_prop
      refine (ContinuousOn.sub ?_ ?_).mul hcont_w
      · refine continuousOn_const.div hc1.continuousOn fun y hy ↦ ?_
        have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
        have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hk_ball.1 hy)
        have hlt := dist_lt_dist_hyperplaneReflect hn hx_sig hy_sig
        rw [dist_eq_norm, dist_eq_norm] at hlt
        exact pow_ne_zero n (ne_of_gt (lt_of_le_of_lt (norm_nonneg _) hlt))
      · refine continuousOn_const.div hc2.continuousOn fun y hy ↦ ?_
        exact pow_ne_zero n (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hx_not_cb (h ▸ hy)))
    exact hcont_K.integrableOn_compact (isCompact_closedBall z₀ r)
  have hcb_union_eq :
      (∫ y in closedBall z₀ r ∩ ball (x k) 1, K k y) +
        (∫ y in (epigraphSlice hn φ (lam k) \ ball (x k) 1) ∩ closedBall z₀ r, K k y) =
      ∫ y in closedBall z₀ r, K k y := by
    have hset : (epigraphSlice hn φ (lam k) \ ball (x k) 1) ∩ closedBall z₀ r =
        closedBall z₀ r \ ball (x k) 1 := by
      ext y
      simp only [mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hk_ball.1 h.1, h.2⟩, h.1⟩⟩
    rw [hset]
    conv_rhs => rw [← Set.inter_union_sdiff (closedBall z₀ r) (ball (x k) 1)]
    exact (setIntegral_union
      (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ by
        simp only [mem_inter_iff, Set.mem_sdiff] at hy₁ hy₂
        exact hy₂.2 hy₁.2)
      (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)
      (hK_cb_int.mono_set inter_subset_left) (hK_cb_int.mono_set sdiff_subset)).symm
  have hK_cb_nonpos : ∀ y ∈ closedBall z₀ r, K k y ≤ 0 := by
    intro y hy
    have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
    have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hk_ball.1 hy)
    have hne : x k ≠ y := fun h ↦ hx_not_cb (h ▸ hy)
    exact mul_nonpos_of_nonpos_of_nonneg
      (reflection_kernel_diff_neg hn hx_sig hy_sig hne).le
      (le_trans hm₀.le (hk_ball.2 y hy))
  have hcb_le_ball : ∫ y in closedBall z₀ r, K k y ≤ ∫ y in ball z₀ r, K k y := by
    conv_lhs => rw [← Set.union_sdiff_cancel (Metric.ball_subset_closedBall (x := z₀) (ε := r))]
    rw [setIntegral_union
      (Set.disjoint_left.mpr fun (y : ℝ^[n]) hy₁ hy₂ ↦ by
        simp only [Set.mem_sdiff] at hy₂
        exact hy₂.2 hy₁)
      (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)
      (hK_cb_int.mono_set Metric.ball_subset_closedBall)
      (hK_cb_int.mono_set sdiff_subset)]
    have hdiff_nonpos : ∫ y in closedBall z₀ r \ ball z₀ r, K k y ≤ 0 :=
      integral_nonpos_of_ae (by
        filter_upwards [ae_restrict_mem
          (isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)] with y hy
        exact hK_cb_nonpos y hy.1)
    linarith
  have hball_bound : ∫ y in ball z₀ r, K k y ≤ (-c₂) * δ k := by
    have hpt : ∫ y in ball z₀ r, K k y ≤ ∫ _y in ball z₀ r, (-c_ball * δ k) := by
      refine setIntegral_mono_on (hK_cb_int.mono_set Metric.ball_subset_closedBall)
        (integrableOn_const measure_ball_lt_top.ne) isOpen_ball.measurableSet fun y hy ↦ ?_
      have hy_cb : y ∈ closedBall z₀ r := Metric.ball_subset_closedBall hy
      have hx_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hx_mem k)
      have hy_sig := epigraphSlice_subset_lowerHalfSpace hn φ (lam k) (hk_ball.1 hy_cb)
      have hne : x k ≠ y := fun h ↦ hx_not_cb (h ▸ hy_cb)
      have hbB : ‖x k - hyperplaneReflect hn (lam k) y‖ ≤ B := by
        have hy_norm : ‖y‖ ≤ ‖z₀‖ + r := by
          have : ‖y - z₀‖ ≤ r := by simpa [mem_ball, dist_eq_norm] using hy.le
          calc ‖y‖ = ‖(y - z₀) + z₀‖ := by simp
            _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + r := by linarith
        have hx_norm : ‖x k‖ ≤ ‖x₀‖ + 1 := by
          have : ‖x k - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using hk_x1.le
          calc ‖x k‖ = ‖(x k - x₀) + x₀‖ := by simp
            _ ≤ ‖x k - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ ‖x₀‖ + 1 := by linarith
        have hlam_abs : |lam k| ≤ |lam₀| + 1 := by
          rw [abs_le]
          constructor <;> linarith [hlam_gt k, hk_lam1, neg_abs_le lam₀, le_abs_self lam₀]
        have href_eq : hyperplaneReflect hn (lam k) y =
            y + (2 * (lam k - lastCoord hn y)) • lastUnitVec hn := by
          rw [eq_iff_initCoords_and_lastCoord hn]
          simp only [hyperplaneReflect_initCoords, initCoords_add, initCoords_smul,
            initCoords_lastUnitVec, smul_zero, add_zero, hyperplaneReflect_lastCoord,
            lastCoord_add, lastCoord_smul, lastCoord_lastUnitVec, mul_one, true_and]
          ring
        have href_norm : ‖hyperplaneReflect hn (lam k) y‖ ≤
            (‖z₀‖ + r) + 2 * ((|lam₀| + 1) + (‖z₀‖ + r)) := by
          rw [href_eq]
          calc ‖y + (2 * (lam k - lastCoord hn y)) • lastUnitVec hn‖
            ≤ ‖y‖ + ‖(2 * (lam k - lastCoord hn y)) • lastUnitVec hn‖ := norm_add_le _ _
            _ = ‖y‖ + 2 * |lam k - lastCoord hn y| := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, norm_lastUnitVec,
                mul_one]
            _ ≤ (‖z₀‖ + r) + 2 * (|lam k| + |lastCoord hn y|) := by
              have := abs_sub (lam k) (lastCoord hn y)
              linarith
            _ ≤ (‖z₀‖ + r) + 2 * ((|lam₀| + 1) + (‖z₀‖ + r)) := by
              have := (abs_lastCoord_le hn y).trans hy_norm
              linarith
        calc ‖x k - hyperplaneReflect hn (lam k) y‖
          ≤ ‖x k‖ + ‖hyperplaneReflect hn (lam k) y‖ := norm_sub_le _ _
          _ ≤ (‖x₀‖ + 1) + ((‖z₀‖ + r) + 2 * ((|lam₀| + 1) + (‖z₀‖ + r))) := by linarith
          _ ≤ B := by
            dsimp only [B]
            linarith [le_max_right 1
              ((‖x₀‖ + 1) + (‖z₀‖ + r) + 2 * ((|lam₀| + 1) + (‖z₀‖ + r)))]
      have hker := le_one_div_norm_pow_sub_reflect hn hB1 hx_sig hy_sig hne hbB
      have hy_gap : η₁ ≤ lam k - lastCoord hn y := by
        have h1 : |lastCoord hn y - lastCoord hn z₀| ≤ r := by
          calc |lastCoord hn y - lastCoord hn z₀|
            = |lastCoord hn (y - z₀)| := by simp
            _ ≤ ‖y - z₀‖ := abs_lastCoord_le hn _
            _ ≤ r := by simpa [mem_ball, dist_eq_norm] using hy.le
        dsimp only [η₁]
        linarith [(abs_le.mp h1).2, hlam_gt k]
      have hker2 : c_ball * δ k ≤
          (1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n) * w k y := by
        have h1 : (2 * δ k * η₁) / B ^ (n + 2) ≤
            1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n :=
          le_trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hy_gap (by have := hδ_pos k; positivity))
            (by positivity)) hker
        have h2 : c_ball * δ k ≤
            (1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n) * m₀ := by
          have heq : c_ball * δ k = ((2 * δ k * η₁) / B ^ (n + 2)) * m₀ := by
            dsimp only [c_ball]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right h1 hm₀.le
        have h1_nonneg : 0 ≤ 1 / ‖x k - y‖ ^ n - 1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n :=
          le_trans (div_nonneg (by have := hδ_pos k; positivity) (by positivity)) h1
        exact h2.trans (mul_le_mul_of_nonneg_left (hk_ball.2 y hy_cb) h1_nonneg)
      dsimp only [K]
      linarith
    rw [setIntegral_const, smul_eq_mul] at hpt
    have heq : volume.real (ball z₀ r) * (-c_ball * δ k) = (-c₂) * δ k := by
      dsimp only [c₂]; ring
    linarith
  have hrem_mul : ∫ y in R k, K k y ≤ (c₂ / 2) * δ k := by
    have h1 : (∫ y in R k, K k y) / δ k = ∫ y in R k, K k y / δ k := by
      rw [div_eq_mul_inv, ← integral_mul_const]
      exact setIntegral_congr_fun (hmR k) fun y _ ↦ (div_eq_mul_inv _ _).symm
    rw [← h1] at hk_rem
    exact (div_le_iff₀ (hδ_pos k)).mp hk_rem
  have hsum_le :
      w k (x k) * (∫ y in (lowerHalfSpace hn (lam k) ∩ ball (x k) 1) \ closedBall z₀ r,
          1 / ‖x k - hyperplaneReflect hn (lam k) y‖ ^ n) +
        (∫ y in closedBall z₀ r ∩ ball (x k) 1, K k y) +
        (∫ y in epigraphSlice hn φ (lam k) \ ball (x k) 1, K k y) ≤
      (-(c₂ / 2)) * δ k := by
    linarith
  rw [div_le_iff₀ (hδ_pos k)]
  have hmul_pos := mul_le_mul_of_nonneg_left hsum_le (logLaplacianConst_pos hn).le
  have halg : logLaplacianConst n * (-(c₂ / 2) * δ k) =
      -(logLaplacianConst n * (c₂ / 2)) * δ k := by ring
  linarith [hpv, hmul_pos, halg, hk_δ]

/-- **Boundary estimate (`\label{lem:two}`, `EReal`-valued `Filter.limsup` for $(-\Delta)^L$)**:
the `EReal`-valued upper limit of $(-\Delta)^L w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$ as
$k \to \infty$ is strictly negative for all $n \ge 1$. -/
theorem boundary_estimate_logLaplacianPV_ereal (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀) :
    Filter.limsup (fun k ↦ ((logLaplacianPV (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k)) : ℝ) : EReal)) atTop < 0 := by
  obtain ⟨c, hc_neg, hev⟩ := eventually_le_neg_logLaplacianPV_div hn hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry
  have hle : Filter.limsup (fun k ↦ ((logLaplacianPV (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k)) : ℝ) : EReal)) atTop ≤ (c : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hc_neg)

/-- **Boundary estimate (`\label{lem:two}`, $\mathbb{R}$-valued `Filter.limsup` for
$(-\Delta)^L$)**: when the quotient sequence is cobounded below in $\mathbb{R}$, its upper limit
is strictly negative for all $n \ge 1$. -/
theorem boundary_estimate_logLaplacianPV (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀)
    (hbdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ logLaplacianPV (reflectedDiff hn u (lam k)) (x k) /
        (lam k - lastCoord hn (x k)))) :
    Filter.limsup (fun k ↦ logLaplacianPV (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k))) atTop < 0 := by
  obtain ⟨c, hc_neg, hev⟩ := eventually_le_neg_logLaplacianPV_div hn hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry
  exact lt_of_le_of_lt (Filter.limsup_le_of_le hbdd hev) hc_neg

/-- **Boundary estimate (`\label{lem:two}`, eventual strict upper bound for $L_\Delta$)**: when
$w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$, there exists $c < 0$ such that
$L_\Delta w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \le c$ for all sufficiently large $k$ and
all $n \ge 1$. -/
theorem eventually_le_neg_logLaplacian_div (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀)
    (hdw : Tendsto (fun k ↦ reflectedDiff hn u (lam k) (x k) /
      (lam k - lastCoord hn (x k))) atTop (𝓝 0)) :
    ∃ c < 0, ∀ᶠ k in atTop,
      logLaplacian (reflectedDiff hn u (lam k)) (x k) / (lam k - lastCoord hn (x k)) ≤ c := by
  obtain ⟨c, hc_neg, hev_pv⟩ := eventually_le_neg_logLaplacianPV_div hn hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry
  have hshift_tend : Tendsto (fun k ↦ logLaplacianShift n *
      (reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k)))) atTop (𝓝 0) := by
    simpa using hdw.const_mul (logLaplacianShift n)
  have hev_shift : ∀ᶠ k in atTop, logLaplacianShift n *
      (reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k))) ≤ (-c) / 2 :=
    (hshift_tend.eventually (gt_mem_nhds (show (0 : ℝ) < (-c) / 2 by linarith))).mono
      fun _ h ↦ h.le
  refine ⟨c / 2, by linarith, ?_⟩
  filter_upwards [hev_pv, hev_shift] with k h1 h2
  rw [logLaplacian_def, add_div, mul_div_assoc]
  linarith

/-- **Boundary estimate (`\label{lem:two}`, `EReal`-valued `Filter.limsup` for $L_\Delta$)**:
when $w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$, the `EReal`-valued upper limit of
$L_\Delta w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$ is strictly negative for all $n \ge 1$. -/
theorem boundary_estimate_logLaplacian_ereal (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀)
    (hdw : Tendsto (fun k ↦ reflectedDiff hn u (lam k) (x k) /
      (lam k - lastCoord hn (x k))) atTop (𝓝 0)) :
    Filter.limsup (fun k ↦ ((logLaplacian (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k)) : ℝ) : EReal)) atTop < 0 := by
  obtain ⟨c, hc_neg, hev⟩ := eventually_le_neg_logLaplacian_div hn hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry hdw
  have hle : Filter.limsup (fun k ↦ ((logLaplacian (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k)) : ℝ) : EReal)) atTop ≤ (c : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault)
      (hev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk)
  exact lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hc_neg)

/-- **Boundary estimate (`\label{lem:two}`, $\mathbb{R}$-valued `Filter.limsup` for
$L_\Delta$)**: when $w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$ and the quotient sequence is
cobounded below in $\mathbb{R}$, its upper limit is strictly negative for all $n \ge 1$. -/
theorem boundary_estimate_logLaplacian (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet hn φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet hn φ)))
    (hu_pos : ∀ x ∈ epigraphSet hn φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet hn φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀)) (hx₀_bdry : lastCoord hn x₀ = lam₀)
    (hdw : Tendsto (fun k ↦ reflectedDiff hn u (lam k) (x k) /
      (lam k - lastCoord hn (x k))) atTop (𝓝 0))
    (hbdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ logLaplacian (reflectedDiff hn u (lam k)) (x k) /
        (lam k - lastCoord hn (x k)))) :
    Filter.limsup (fun k ↦ logLaplacian (reflectedDiff hn u (lam k)) (x k) /
      (lam k - lastCoord hn (x k))) atTop < 0 := by
  obtain ⟨c, hc_neg, hev⟩ := eventually_le_neg_logLaplacian_div hn hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry hdw
  exact lt_of_le_of_lt (Filter.limsup_le_of_le hbdd hev) hc_neg

/-- **Boundary estimate for $n \ge 2$ (`\label{lem:two}`, without gradient vanishing)**: for
$n \ge 2$, since $\rho_n > 0$ and $w_{\lambda_k}(x^k) < 0$, the strict negative bound on
$L_\Delta w_{\lambda_k}(x^k) / (\lambda_k - x^k_n)$ holds without assuming
$w_{\lambda_k}(x^k) / (\lambda_k - x^k_n) \to 0$. -/
theorem boundary_estimate_logLaplacian_of_two_le (hn : 2 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {u : ℝ^[n] → ℝ} (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (epigraphSet (Nat.le_of_succ_le hn) φ))
    (hu_cont : ContinuousOn u (closure (epigraphSet (Nat.le_of_succ_le hn) φ)))
    (hu_pos : ∀ x ∈ epigraphSet (Nat.le_of_succ_le hn) φ, 0 < u x)
    (hu_zero : ∀ x ∈ (epigraphSet (Nat.le_of_succ_le hn) φ)ᶜ, u x = 0)
    {lam₀ : ℝ} (hlam₀ : epigraphInf φ < lam₀)
    (hw₀_pos : ∀ x ∈ epigraphSlice (Nat.le_of_succ_le hn) φ lam₀,
      0 < reflectedDiff (Nat.le_of_succ_le hn) u lam₀ x)
    {lam : ℕ → ℝ} (hlam_gt : ∀ k, lam₀ < lam k) (hlam_tendsto : Tendsto lam atTop (𝓝 lam₀))
    {x : ℕ → ℝ^[n]} (hx_mem : ∀ k, x k ∈ epigraphSlice (Nat.le_of_succ_le hn) φ (lam k))
    (hx_min : ∀ k, IsMinOn (reflectedDiff (Nat.le_of_succ_le hn) u (lam k))
      (epigraphSlice (Nat.le_of_succ_le hn) φ (lam k)) (x k))
    (hx_neg : ∀ k, reflectedDiff (Nat.le_of_succ_le hn) u (lam k) (x k) < 0)
    {x₀ : ℝ^[n]} (hx_tendsto : Tendsto x atTop (𝓝 x₀))
    (hx₀_bdry : lastCoord (Nat.le_of_succ_le hn) x₀ = lam₀)
    (hbdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun k ↦ logLaplacian (reflectedDiff (Nat.le_of_succ_le hn) u (lam k)) (x k) /
        (lam k - lastCoord (Nat.le_of_succ_le hn) (x k)))) :
    Filter.limsup (fun k ↦ logLaplacian (reflectedDiff (Nat.le_of_succ_le hn) u (lam k)) (x k) /
      (lam k - lastCoord (Nat.le_of_succ_le hn) (x k))) atTop < 0 := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  obtain ⟨c, hc_neg, hev_pv⟩ := eventually_le_neg_logLaplacianPV_div hn1 hφ huL huC hu_cont hu_pos
    hu_zero hlam₀ hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry
  have hev : ∀ᶠ k in atTop,
      logLaplacian (reflectedDiff hn1 u (lam k)) (x k) / (lam k - lastCoord hn1 (x k)) ≤ c := by
    filter_upwards [hev_pv] with k hk
    have hδ : 0 < lam k - lastCoord hn1 (x k) :=
      sub_pos.mpr ((mem_epigraphSlice_iff hn1 φ (lam k) (x k)).mp (hx_mem k)).2
    have hshift : logLaplacianShift n *
        (reflectedDiff hn1 u (lam k) (x k) / (lam k - lastCoord hn1 (x k))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (logLaplacianShift_pos hn).le
        (div_nonpos_of_nonpos_of_nonneg (hx_neg k).le hδ.le)
    rw [logLaplacian_def, add_div, mul_div_assoc]
    linarith
  exact lt_of_le_of_lt (Filter.limsup_le_of_le hbdd hev) hc_neg

end BoundaryEstimate

end Papers.arxiv_2310_10440
