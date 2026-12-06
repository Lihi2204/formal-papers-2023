module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhe Zhang, Hua Wang, "Several
   inequalities concerning interpolation in classical Fourier analysis", arXiv:2303.01981,
   https://arxiv.org/abs/2303.01981. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2303_01981.MorreySpaces

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Papers.arxiv_2303_01981.Foundations
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Strictness Benchmarks, Non-Vacuity Witnesses, and Morrey–BMO Counterexamples

This module formalizes under standard Lean axioms the canonical benchmark examples on
`EuclideanSpace ℝ (Fin n)` from Runzhe Zhang and Hua Wang, *Several inequalities concerning
interpolation in classical Fourier analysis* (`arXiv:2303.01981v1`), together with explicit
unbounded witnesses and sharp counterexamples documenting the $\kappa \to 1^-$ blow-up in the
Morrey–$\mathrm{BMO}$ interpolation regime.

## Main declarations

* `Papers.arxiv_2303_01981.radialWeakLpWitness`, `memWeakLp_radialWeakLpWitness`,
  `weakLpNorm_radialWeakLpWitness`, `not_memLp_radialWeakLpWitness`: the radial power benchmark
  $F(x) = \|x\|^{-n/p}$ belongs to $WL^p(\mathbb{R}^n) \setminus L^p(\mathbb{R}^n)$ for $n \ge 1$
  and $1 \le p < \infty$, with $\|F\|_{WL^p} = |B(0, 1)|^{1/p}$.
* `Papers.arxiv_2303_01981.memCubeBMO_log_norm`, `not_memLp_top_log_norm`,
  `memCubeBMO_abs_log_norm_rpow_iff`: $x \mapsto \log \|x\|$ belongs to
  $\mathrm{BMO}(\mathbb{R}^n) \setminus L^\infty(\mathbb{R}^n)$ for $n \ge 1$, and for
  $\delta \ge 0$ the power $x \mapsto |\log \|x\||^\delta$ belongs to $\mathrm{BMO}(\mathbb{R}^n)$
  if and only if $\delta \le 1$.
* `Papers.arxiv_2303_01981.truncNegLogNorm`, `memCubeBMO_truncNegLogNorm`,
  `not_memLp_top_truncNegLogNorm`, `memLp_truncNegLogNorm`, `memCubeMorrey_truncNegLogNorm`,
  `exists_cubeMorreyNorm_truncNegLogNorm_le`, `exists_le_cubeMorreyNorm_truncNegLogNorm`: the
  radially symmetric function $f(x) = \max(0, -\log \|x\|)$ lies in
  $(L^p(\mathbb{R}^n) \cap L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n))
  \setminus L^\infty(\mathbb{R}^n)$ and satisfies $\|f\|_{L^{q,\kappa}} \asymp (1 - \kappa)^{-1}$
  uniformly as $\kappa \to 1^-$.
* `Papers.arxiv_2303_01981.paperMorreyBMOConst`, `exists_memCubeBMO_indicator_norm_gt_two_mul`,
  `not_memCubeBMO_indicator_truncNegLogNorm`, `not_exists_kappa_indep_morrey_bmo_const`,
  `exists_counterexample_paperMorreyBMOConst`, `not_exists_kappa_indep_morrey_bmo_bilinear_const`,
  `not_exists_kappa_indep_morrey_bmo_bilinear_geom_const`: explicit counterexamples on
  `EuclideanSpace ℝ (Fin n)` to cube-cutoff stability in $\mathrm{BMO}$ and to $\kappa$-independence
  of Morrey–$\mathrm{BMO}$ interpolation and bilinear constants.

## Source correspondence

* `main.tex` (`arXiv:2303.01981v1`), Section 1, Remark 1.1
  (lines 128–131): `radialWeakLpWitness`, `memWeakLp_radialWeakLpWitness`,
  `weakLpNorm_radialWeakLpWitness`, `not_memLp_radialWeakLpWitness`.
* `main.tex` (`arXiv:2303.01981v1`), Section 1, Remark 1.2
  (lines 133–135): `memCubeBMO_log_norm`, `not_memLp_top_log_norm`,
  `memCubeBMO_abs_log_norm_rpow_iff` (interpreting $(\log |x|)^\delta$ as $|\log \|x\||^\delta$
  so real powers are well-defined on $\{\|x\| < 1\}$ for all $\delta \ge 0$).
* `main.tex` (`arXiv:2303.01981v1`), Subsection 2.2, Theorem 2.10
  (lines 462–625), equation (2.9) (lines 571–585), and the
  Morrey–BMO bilinear estimates (lines 656–669): `paperMorreyBMOConst` and the $\kappa \to 1^-$
  counterexamples.

## Formalization notes

In `arXiv:2303.01981v1`, Subsection 2.2, Theorem 2.10 (lines 571–585), equation
(2.9) asserts $\|f \chi_Q\|_{\mathrm{BMO}} \le 2 \|f\|_{\mathrm{BMO}}$ for every
cube $Q \subset \mathbb{R}^n$ and $f \in \mathrm{BMO}(\mathbb{R}^n)$ by equating
$\int_{\mathcal{R}} |(f \chi_Q)(y) - f_{\mathcal{R}}|\,dy$ to
$\int_{\mathcal{R} \cap Q} |f(y) - f_{\mathcal{R}}|\,dy$ (line 582), omitting
$|f_{\mathcal{R}}| \cdot |\mathcal{R} \setminus Q|$.

1. For $f \equiv 1$ (`\|f\|_{\mathrm{BMO}} = 0`) and $Q = [0, 1)^n$,
   $\|f \chi_Q\|_{\mathrm{BMO}} > 0 = 2 \|f\|_{\mathrm{BMO}}$
   (`exists_memCubeBMO_indicator_norm_gt_two_mul`); for
   $f(x) = \max(0, -\log \|x\|) \in L^{p,\kappa}(\mathbb{R}^n) \cap \mathrm{BMO}(\mathbb{R}^n)$,
   $f \chi_Q \notin \mathrm{BMO}(\mathbb{R}^n)$ (`not_memCubeBMO_indicator_truncNegLogNorm`).
2. Since $\|f\|_{L^{r,\kappa}} \asymp (1 - \kappa)^{-1}$ as $\kappa \to 1^-$ on
   $f(x) = \max(0, -\log \|x\|)$ while $\|f\|_{\mathrm{BMO}}$ is $\kappa$-independent, no
   $\kappa$-independent constant—in particular not `paperMorreyBMOConst p q n`—bounds the
   Morrey–$\mathrm{BMO}$ interpolation or bilinear inequalities on $\kappa \in (0, 1)$
   (`not_exists_kappa_indep_morrey_bmo_const`, `exists_counterexample_paperMorreyBMOConst`,
   `not_exists_kappa_indep_morrey_bmo_bilinear_const`,
   `not_exists_kappa_indep_morrey_bmo_bilinear_geom_const`).
-/

public section

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_01981

/-! ### 0. Norm and Null-Set Helpers on `EuclideanSpace ℝ (Fin n)` -/

section Helpers

private theorem norm_ofLp_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x.ofLp‖ ≤ ‖x‖ := by
  simpa using PiLp.dist_ofLp_le x 0

private theorem norm_le_sqrt_mul_norm_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ Real.sqrt n * ‖x.ofLp‖ := by simpa using PiLp.dist_le_sqrt_card_mul_dist_ofLp x 0

private theorem dist_le_sqrt_mul_dist_ofLp {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    dist x y ≤ Real.sqrt n * dist x.ofLp y.ofLp := by
  simpa using PiLp.dist_le_sqrt_card_mul_dist_ofLp x y

private theorem volume_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    volume ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  have hsub : ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) ⊆ closedCube (0 : Fin n → ℝ) 0 :=
    fun x hx ↦ by simp_all [closedCube_def]
  refine le_antisymm ((measure_mono hsub).trans_eq ?_) zero_le
  rw [volume_closedCube 0 le_rfl, mul_zero, zero_pow (Nat.one_le_iff_ne_zero.1 hn),
    ENNReal.ofReal_zero]

private theorem ae_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin n) | ¬x ≠ 0} = {0} by ext x; simp]
  exact volume_singleton_zero hn

private theorem volume_pi_singleton_zero {n : ℕ} (hn : 1 ≤ n) :
    volume ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) = 0 := by
  have hsub : ({(0 : Fin n → ℝ)} : Set _) ⊆ Metric.closedBall 0 0 := fun x hx ↦ by simp_all
  refine le_antisymm ((measure_mono hsub).trans_eq ?_) zero_le
  rw [Real.volume_pi_closedBall 0 le_rfl, Fintype.card_fin, mul_zero,
    zero_pow (Nat.one_le_iff_ne_zero.1 hn), ENNReal.ofReal_zero]

private theorem volume_ball_zero_eq {n : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal (R ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simpa [mul_one, finrank_euclideanSpace_fin] using
    volume.addHaar_ball_mul_of_pos (0 : EuclideanSpace ℝ (Fin n)) hR 1

private theorem setLIntegral_Ioc_rpow_aux {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
    ∫⁻ t in Set.Ioc 0 B, ENNReal.ofReal (r * t ^ (r - 1)) = ENNReal.ofReal (B ^ r) := by
  have hr1 : -1 < r - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Set.Ioc 0 B) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).1
      (intervalIntegral.intervalIntegrable_rpow' hr1)).const_mul r
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 B)] fun t : ℝ ↦ r * t ^ (r - 1) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact mul_nonneg hr.le (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr1), sub_add_cancel,
    Real.zero_rpow hr.ne', sub_zero, mul_div_cancel₀ _ hr.ne']

private theorem setLIntegral_Ioi_rpow_mul_exp_neg {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(b * t))) =
      ENNReal.ofReal (b ^ (-p) * Real.Gamma (p + 1)) := by
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb
  have hpos_val : 0 < (1 / b) ^ p * Real.Gamma p := by positivity
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(b * t))) (Set.Ioi 0) volume := by
    by_contra hnot; rw [integral_undef hnot] at hval; exact hpos_val.ne hval
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun t : ℝ ↦ p * (t ^ (p - 1) * Real.exp (-(b * t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
  have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-(b * t))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * (t ^ (p - 1) * Real.exp (-(b * t)))) :=
    lintegral_congr fun _ ↦ by rw [mul_assoc]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint0.const_mul p) hnn, integral_const_mul,
    hval]
  congr 1; rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, Real.Gamma_add_one hp.ne']; ring

end Helpers

/-! ### 1. Strictness of $L^p(\mathbb{R}^n) \subset WL^p(\mathbb{R}^n)$ -/

section WeakLpStrictness

/-- The radial benchmark function $x \mapsto \|x\|^{-n/p}$ on `EuclideanSpace ℝ (Fin n)`
witnessing the strictness of the inclusion $L^p(\mathbb{R}^n) \subset WL^p(\mathbb{R}^n)$. -/
@[nolint defsWithUnderscore]
noncomputable def radialWeakLpWitness (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ (-(n : ℝ) / p)

/-- Definitional unfolding of `radialWeakLpWitness`. -/
theorem radialWeakLpWitness_def (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialWeakLpWitness n p x = ‖x‖ ^ (-(n : ℝ) / p) := by rfl

private theorem measurable_radialWeakLpWitness (n : ℕ) (p : ℝ) :
    Measurable (radialWeakLpWitness n p) := continuous_norm.measurable.pow_const (-(n : ℝ) / p)

private theorem distFun_radialWeakLpWitness {n : ℕ} {p lam : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hlam : 0 < lam) :
    distFun (radialWeakLpWitness n p) lam =
      ENNReal.ofReal (lam ^ (-p)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hexp_neg : -(n : ℝ) / p < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hn_pos) hp_pos
  have hexp_inv_neg : -p / (n : ℝ) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hp_pos) hn_pos
  set R : ℝ := lam ^ (-p / (n : ℝ))
  have hset : {x : EuclideanSpace ℝ (Fin n) | lam < |radialWeakLpWitness n p x|} =
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ {0} := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball, dist_zero_right, mem_singleton_iff,
      radialWeakLpWitness_def]
    by_cases hx : x = 0
    · subst hx; simp [Real.zero_rpow hexp_neg.ne, not_lt_of_gt hlam]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
      refine ⟨fun hgt ↦ ⟨?_, hx⟩, fun ⟨hlt, _⟩ ↦ ?_⟩
      · have h1 := Real.rpow_lt_rpow_of_neg hlam hgt hexp_inv_neg
        rwa [← Real.rpow_mul hx_pos.le,
          show -(n : ℝ) / p * (-p / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hp_pos.ne'],
          Real.rpow_one] at h1
      · have h1 := Real.rpow_lt_rpow_of_neg hx_pos hlt hexp_neg
        rwa [← Real.rpow_mul hlam.le,
          show -p / (n : ℝ) * (-(n : ℝ) / p) = 1 by field_simp [hn_pos.ne', hp_pos.ne'],
          Real.rpow_one] at h1
  rw [distFun_def, hset, measure_sdiff_null (volume_singleton_zero hn),
    volume_ball_zero_eq (Real.rpow_pos_of_pos hlam _)]
  congr 2; rw [← Real.rpow_natCast R n, ← Real.rpow_mul hlam.le]; congr 1; field_simp [hn_pos.ne']

/-- Extended weak-$L^p$ quasinorm of `radialWeakLpWitness n p`: for `1 ≤ n` and `1 ≤ p`,
`eWeakLp (radialWeakLpWitness n p) p = (volume (Metric.ball 0 1)) ^ (1 / p)`. -/
theorem eWeakLp_radialWeakLpWitness {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    eWeakLp (radialWeakLpWitness n p) p =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hterm (lam : ℝ) (hlam : 0 < lam) :
      ENNReal.ofReal lam * (distFun (radialWeakLpWitness n p) lam) ^ (1 / p) =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / p) := by
    rw [distFun_radialWeakLpWitness hn hp hlam,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp_pos.le), ← mul_assoc]
    have hcancel : ENNReal.ofReal lam * (ENNReal.ofReal (lam ^ (-p))) ^ (1 / p) = 1 := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hlam _), ← ENNReal.ofReal_mul hlam.le,
        ← Real.rpow_mul hlam.le, show -p * (1 / p) = -1 by field_simp [hp_pos.ne'],
        Real.rpow_neg_one, mul_inv_cancel₀ hlam.ne', ENNReal.ofReal_one]
    rw [hcancel, one_mul]
  rw [eWeakLp_def]
  exact le_antisymm (iSup₂_le fun lam hlam ↦ (hterm lam hlam).le)
    ((hterm 1 one_pos).symm.trans_le (le_iSup₂_of_le 1 one_pos le_rfl))

/-- For `1 ≤ n` and `1 ≤ p`, the radial power `x ↦ ‖x‖ ^ (-n / p)` belongs to `WL^p(ℝ^n)`. -/
theorem memWeakLp_radialWeakLpWitness {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    MemWeakLp (radialWeakLpWitness n p) p := by
  rw [memWeakLp_iff, eWeakLp_radialWeakLpWitness hn hp]
  exact ⟨(measurable_radialWeakLpWitness n p).aestronglyMeasurable,
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 (zero_lt_one.trans_le hp).le)
      measure_ball_lt_top.ne⟩

/-- Exact real-valued weak-$L^p$ norm of `x ↦ ‖x‖ ^ (-n / p)` (`1 ≤ n`, `1 ≤ p`):
`weakLpNorm (radialWeakLpWitness n p) p = (volume.real (Metric.ball 0 1)) ^ (1 / p)`. -/
theorem weakLpNorm_radialWeakLpWitness {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    weakLpNorm (radialWeakLpWitness n p) p =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / p) := by
  rw [weakLpNorm_def, eWeakLp_radialWeakLpWitness hn hp, ← ENNReal.toReal_rpow, measureReal_def]

/-- Strictness of $L^p(\mathbb{R}^n) \subset WL^p(\mathbb{R}^n)$: for `1 ≤ n` and `1 ≤ p`,
`radialWeakLpWitness n p` does not belong to $L^p(\mathbb{R}^n)$. -/
theorem not_memLp_radialWeakLpWitness {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ¬ MeasureTheory.MemLp (radialWeakLpWitness n p) (ENNReal.ofReal p) volume := by
  intro hmem
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hfin : ∫⁻ x, ‖radialWeakLpWitness n p x‖ₑ ^ p ∂volume < ∞ := by
    have hlt : eLpNorm (radialWeakLpWitness n p) (ENNReal.ofReal p) volume < ∞ := hmem
    rwa [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp_pos).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le] at hlt
  set V₁ : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hV₁_pos : 0 < V₁ := measure_ball_pos volume 0 one_pos
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    Metric.ball 0 ((2 : ℝ) ^ (k + 1)) \ Metric.ball 0 ((2 : ℝ) ^ k)
  have hA_meas (k : ℕ) : MeasurableSet (A k) := measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    have hlt_disj {i j : ℕ} (hij : i < j) : Disjoint (A i) (A j) := by
      rw [Set.disjoint_left]; intro x hxi hxj
      have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hij)
      have h1 : ‖x‖ < (2 : ℝ) ^ (i + 1) := by simpa [A] using hxi.1
      have h2 : (2 : ℝ) ^ j ≤ ‖x‖ := by simpa [A] using hxj.2
      linarith
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt_disj fun h ↦ (hlt_disj h).symm
  have h2n_sub : (0 : ℝ) < ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two hn
    exact div_pos (by linarith) (by positivity)
  set c : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) * V₁
  have hc_ne_zero : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 h2n_sub).ne' hV₁_pos.ne'
  have hA_lower (k : ℕ) : c ≤ ∫⁻ x in A k, ‖radialWeakLpWitness n p x‖ₑ ^ p ∂volume := by
    have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ) ^ k) ⊆
        Metric.ball 0 ((2 : ℝ) ^ (k + 1)) :=
      Metric.ball_subset_ball (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
    have hvolA : volume (A k) =
        ENNReal.ofReal (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ k) ^ n) * V₁ := by
      rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        volume_ball_zero_eq (R := (2 : ℝ) ^ (k + 1)) (by positivity),
        volume_ball_zero_eq (R := (2 : ℝ) ^ k) (by positivity),
        ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
        ← ENNReal.ofReal_sub _ (by positivity)]
      dsimp only [V₁]; congr 2; rw [pow_succ, mul_pow]; ring
    have hpt : ∀ x ∈ A k,
        ENNReal.ofReal ((((2 : ℝ) ^ (k + 1)) ^ n)⁻¹) ≤ ‖radialWeakLpWitness n p x‖ₑ ^ p := by
      intro x hx
      have hx_lo : (2 : ℝ) ^ k ≤ ‖x‖ := by simpa [A] using hx.2
      have hx_hi : ‖x‖ < (2 : ℝ) ^ (k + 1) := by simpa [A] using hx.1
      have hx_pos : 0 < ‖x‖ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).trans_le hx_lo
      rw [radialWeakLpWitness_def, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos _),
        ← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hp_pos.ne']
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_neg hx_pos.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos hx_pos n) (pow_le_pow_left₀ hx_pos.le hx_hi.le n)
    refine (?_ : c = ∫⁻ _ in A k, ENNReal.ofReal ((((2 : ℝ) ^ (k + 1)) ^ n)⁻¹) ∂volume).trans_le
      (setLIntegral_mono' (hA_meas k) hpt)
    rw [setLIntegral_const, hvolA, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    dsimp only [c]; congr 2; rw [pow_succ, mul_pow]; field_simp
  have htop : ∞ ≤ ∫⁻ x, ‖radialWeakLpWitness n p x‖ₑ ^ p ∂volume :=
    (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne_zero).symm.trans_le <|
      (_root_.tsum_le_tsum hA_lower).trans <|
        (lintegral_iUnion hA_meas hA_disj _).symm.trans_le (setLIntegral_le_lintegral _ _)
  exact (htop.trans_lt hfin).false

end WeakLpStrictness

/-! ### 2. Strictness of $L^\infty \subset \mathrm{BMO}$ and Powers of $|\log \|x\||$ -/

section LogBMO

private noncomputable def supTruncNegLog (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (-Real.log ‖x.ofLp‖)

private theorem measurable_supTruncNegLog (n : ℕ) : Measurable (supTruncNegLog n) :=
  measurable_const.max ((((PiLp.continuous_ofLp 2 _).norm).measurable.log).neg)

private theorem supTruncNegLog_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ supTruncNegLog n x := le_max_left 0 _

private theorem setOf_lt_supTruncNegLog {n : ℕ} {t : ℝ} (ht : 0 < t) :
    {x : EuclideanSpace ℝ (Fin n) | t < supTruncNegLog n x} =
      openCube (0 : Fin n → ℝ) (Real.exp (-t)) \ {0} := by
  ext x
  simp only [supTruncNegLog, mem_ofPred_eq, lt_max_iff, not_lt_of_gt ht, false_or, Set.mem_sdiff,
    openCube_def, mem_preimage, mem_ball, dist_zero_right, mem_singleton_iff]
  by_cases hx : x = 0
  · subst hx; simp [not_lt_of_gt ht]
  · have hx_pos : 0 < ‖x.ofLp‖ := norm_pos_iff.2 fun h ↦ hx (WithLp.ofLp_injective 2 h)
    refine ⟨fun hlt ↦ ⟨(Real.log_lt_iff_lt_exp hx_pos).1 (by linarith), hx⟩, fun ⟨hlt, _⟩ ↦ ?_⟩
    linarith [(Real.log_lt_iff_lt_exp hx_pos).2 hlt]

private theorem volume_lt_supTruncNegLog {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    volume {x : EuclideanSpace ℝ (Fin n) | t < supTruncNegLog n x} =
      ENNReal.ofReal ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) * t))) := by
  rw [setOf_lt_supTruncNegLog ht, measure_sdiff_null (volume_singleton_zero hn),
    volume_openCube 0 (Real.exp_pos (-t))]
  congr 1; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

private theorem lintegral_supTruncNegLog_rpow {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖supTruncNegLog n x‖ₑ ^ p ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ n * (n : ℝ) ^ (-p) * Real.Gamma (p + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [lintegral_rpow_eq_lintegral_meas_lt (measurable_supTruncNegLog n).aemeasurable hp]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      volume {x | t < |supTruncNegLog n x|} * ENNReal.ofReal (p * t ^ (p - 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ n) *
          ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-((n : ℝ) * t))) := by
    intro t ht; rw [mem_Ioi] at ht
    have habs : {x | t < |supTruncNegLog n x|} = {x | t < supTruncNegLog n x} := by
      ext x; rw [mem_ofPred_eq, mem_ofPred_eq, abs_of_nonneg (supTruncNegLog_nonneg n x)]
    rw [habs, volume_lt_supTruncNegLog hn ht, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_Ioi_rpow_mul_exp_neg hp hn_pos, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

private theorem integrable_supTruncNegLog {n : ℕ} (hn : 1 ≤ n) :
    Integrable (supTruncNegLog n) volume := by
  rw [← memLp_one_iff_integrable, memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top one_ne_zero ENNReal.one_ne_top
      (measurable_supTruncNegLog n).aestronglyMeasurable,
    ENNReal.toReal_one, lintegral_supTruncNegLog_rpow hn one_pos]
  exact ENNReal.ofReal_lt_top

private theorem locallyIntegrable_log_norm {n : ℕ} (hn : 1 ≤ n) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x‖) volume := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x‖) volume :=
    (continuous_norm.measurable.log).aestronglyMeasurable
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set S : ℝ := max R 1
  have hdom : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ supTruncNegLog n x + Real.log S)
      K volume :=
    (integrable_supTruncNegLog hn).integrableOn.add (integrableOn_const hK.measure_lt_top.ne)
  refine hdom.mono' hmeas.restrict (ae_restrict_of_forall_mem hK.measurableSet fun x hxK ↦ ?_)
  rw [Real.norm_eq_abs]
  have hxS : ‖x‖ ≤ S := (by simpa using hKR hxK : ‖x‖ ≤ R).trans (le_max_left R 1)
  have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg (le_max_right R 1)
  have hsup_nn : 0 ≤ supTruncNegLog n x := supTruncNegLog_nonneg n x
  by_cases hx0 : x = 0
  · subst hx0; simp; linarith
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hx_ofLp_pos : 0 < ‖x.ofLp‖ := norm_pos_iff.2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
    rcases lt_or_ge ‖x‖ 1 with hlt1 | hge1
    · rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hlt1.le)]
      have hle_sup : -Real.log ‖x‖ ≤ supTruncNegLog n x :=
        (neg_le_neg (Real.log_le_log hx_ofLp_pos (norm_ofLp_le x))).trans (le_max_right 0 _)
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg hge1)]; linarith [Real.log_le_log hx_pos hxS]

private theorem setLIntegral_closedCube_log_div {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in closedCube (0 : Fin n → ℝ) R,
        ENNReal.ofReal (max 0 (Real.log (R / ‖x.ofLp‖))) ∂volume =
      ENNReal.ofReal ((2 * R) ^ n / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max 0 (Real.log (R / ‖x.ofLp‖))
  have hg_meas : Measurable g :=
    measurable_const.max ((measurable_const.div ((PiLp.continuous_ofLp 2 _).norm).measurable).log)
  have hrew : ∫⁻ x in closedCube (0 : Fin n → ℝ) R, ENNReal.ofReal (g x) ∂volume =
      ∫⁻ x in closedCube (0 : Fin n → ℝ) R, ‖g x‖ₑ ^ (1 : ℝ) ∂volume :=
    lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_left 0 _)]
  rw [hrew, setLIntegral_rpow_eq_lintegral_meas_lt (measurableSet_closedCube 0 R)
    hg_meas.aemeasurable.restrict one_pos]
  have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ),
      volume {x ∈ closedCube (0 : Fin n → ℝ) R | t < |g x|} *
          ENNReal.ofReal ((1 : ℝ) * t ^ ((1 : ℝ) - 1)) =
        ENNReal.ofReal ((2 * R) ^ n) *
          ENNReal.ofReal ((1 : ℝ) * t ^ ((1 : ℝ) - 1) * Real.exp (-((n : ℝ) * t))) := by
    intro t ht; rw [mem_Ioi] at ht
    have hset : {x ∈ closedCube (0 : Fin n → ℝ) R | t < |g x|} =
        openCube (0 : Fin n → ℝ) (R * Real.exp (-t)) \ {0} := by
      ext x
      simp only [g, abs_of_nonneg (le_max_left (0 : ℝ) _), lt_max_iff, not_lt_of_gt ht, false_or,
        mem_ofPred_eq, Set.mem_sdiff, closedCube_def, openCube_def, mem_preimage, mem_closedBall,
        mem_ball, dist_zero_right, mem_singleton_iff]
      by_cases hx : x = 0
      · subst hx; simp [not_lt_of_gt ht]
      · have hx_pos : 0 < ‖x.ofLp‖ := norm_pos_iff.2 fun h ↦ hx (WithLp.ofLp_injective 2 h)
        refine ⟨fun ⟨_, hlog⟩ ↦ ⟨?_, hx⟩, fun ⟨hlt, _⟩ ↦ ⟨?_, ?_⟩⟩
        · have hexp : Real.exp t * ‖x.ofLp‖ < R :=
            (lt_div_iff₀ hx_pos).1 ((Real.lt_log_iff_exp_lt (div_pos hR hx_pos)).1 hlog)
          calc ‖x.ofLp‖ = Real.exp t * ‖x.ofLp‖ * Real.exp (-t) := by
                rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            _ < R * Real.exp (-t) := mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
        · exact hlt.le.trans (mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2 (by linarith)))
        · rw [Real.lt_log_iff_exp_lt (div_pos hR hx_pos), lt_div_iff₀ hx_pos]
          calc Real.exp t * ‖x.ofLp‖ < Real.exp t * (R * Real.exp (-t)) :=
                mul_lt_mul_of_pos_left hlt (Real.exp_pos t)
            _ = R := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hset, measure_sdiff_null (volume_singleton_zero hn),
      volume_openCube 0 (mul_pos hR (Real.exp_pos (-t))),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show (2 * (R * Real.exp (-t))) ^ n = (2 * R) ^ n * Real.exp (-((n : ℝ) * t)) by
      rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul]; ring_nf]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_Ioi_rpow_mul_exp_neg one_pos hn_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, Real.rpow_neg_one,
    div_eq_mul_inv]

private theorem abs_log_sub_log_le_of_ge {r u v : ℝ} (hr : 0 < r) (hu : r ≤ u) (hv : r ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / r := by
  have haux {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) : Real.log b - Real.log a ≤ (b - a) / r := by
    have ha0 : 0 < a := hr.trans_le ha
    have hb0 : 0 < b := ha0.trans_le hab
    calc Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb0.ne' ha0.ne').symm
      _ ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
      _ = (b - a) / a := by field_simp [ha0.ne']
      _ ≤ (b - a) / r := div_le_div_of_nonneg_left (sub_nonneg.2 hab) hr ha
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hr.trans_le hv) hvu)),
      abs_of_nonneg (sub_nonneg.2 hvu)]
    exact haux hv hvu
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (hr.trans_le hu) huv)),
      abs_of_nonneg (sub_nonneg.2 huv)]
    exact haux hu huv

/-- For `1 ≤ n`, the logarithmic potential `x ↦ Real.log ‖x‖` belongs to
$\mathrm{BMO}(\mathbb{R}^n)$. -/
theorem memCubeBMO_log_norm {n : ℕ} (hn : 1 ≤ n) :
    MemCubeBMO (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x‖) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log ‖x‖
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hf_loc : LocallyIntegrable f volume := locallyIntegrable_log_norm hn
  rw [memCubeBMO_iff]
  refine ⟨hf_loc, ?_⟩
  set B : ℝ := max ((3 : ℝ) ^ n * (Real.log (Real.sqrt n) + 1 / (n : ℝ))) (Real.sqrt n)
  have hB_nn : 0 ≤ B := le_trans hsqrt_pos.le (le_max_right _ _)
  refine lt_of_le_of_lt (b := 2 * ENNReal.ofReal B) ?_
    (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  rw [eCubeBMO_eq_iSup_closedCube]
  refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  have hQ : IsAxisCube (closedCube c r) := isAxisCube_closedCube c hr
  have hfQ : IntegrableOn f (closedCube c r) volume :=
    hf_loc.integrableOn_isCompact (isCompact_closedCube c r)
  rcases le_or_gt ‖c‖ (2 * r) with hc_le | hc_gt
  · have hsub3 : closedCube c r ⊆ closedCube (0 : Fin n → ℝ) (3 * r) := by
      intro x hx
      rw [closedCube_def, mem_preimage, mem_closedBall, dist_eq_norm] at hx
      rw [closedCube_def, mem_preimage, mem_closedBall, dist_zero_right]
      calc ‖x.ofLp‖ = ‖(x.ofLp - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖x.ofLp - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 3 * r := by linarith
    set c₀ : ℝ := Real.log (3 * Real.sqrt n * r)
    refine (setLAverage_sub_cubeAvg_le_two_mul hQ hfQ c₀).trans (mul_le_mul_right ?_ _)
    have hae_bound : ∀ᵐ x ∂volume.restrict (closedCube (0 : Fin n → ℝ) (3 * r)),
        ‖f x - c₀‖ₑ ≤ ENNReal.ofReal (Real.log (Real.sqrt n)) +
          ENNReal.ofReal (max 0 (Real.log (3 * r / ‖x.ofLp‖))) := by
      filter_upwards [ae_restrict_of_ae (ae_ne_zero hn),
        self_mem_ae_restrict (measurableSet_closedCube 0 (3 * r))] with x hx0 hx3
      rw [closedCube_def, mem_preimage, mem_closedBall, dist_zero_right] at hx3
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hx_ofLp_pos : 0 < ‖x.ofLp‖ := norm_pos_iff.2 fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
      have hnorm_hi : ‖x‖ ≤ 3 * Real.sqrt n * r :=
        (norm_le_sqrt_mul_norm_ofLp x).trans
          ((mul_le_mul_of_nonneg_left hx3 hsqrt_pos.le).trans_eq (by ring))
      have hlog_lo : Real.log ‖x.ofLp‖ ≤ Real.log ‖x‖ :=
        Real.log_le_log hx_ofLp_pos (norm_ofLp_le x)
      have hlog_hi : Real.log ‖x‖ ≤ c₀ := Real.log_le_log hx_pos hnorm_hi
      have hdiff : |f x - c₀| ≤ Real.log (Real.sqrt n) + max 0 (Real.log (3 * r / ‖x.ofLp‖)) := by
        have h1 : |f x - c₀| = c₀ - f x := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hlog_hi)]
        have h2 : c₀ - Real.log ‖x.ofLp‖ =
            Real.log (Real.sqrt n) + Real.log (3 * r / ‖x.ofLp‖) := by
          simp only [c₀]; rw [← Real.log_div (by positivity) hx_ofLp_pos.ne',
            show 3 * Real.sqrt n * r / ‖x.ofLp‖ = Real.sqrt n * (3 * r / ‖x.ofLp‖) by ring,
            Real.log_mul hsqrt_pos.ne' (div_pos (by positivity) hx_ofLp_pos).ne']
        linarith [le_max_right 0 (Real.log (3 * r / ‖x.ofLp‖))]
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (Real.log_nonneg hsqrt_ge_one)
        (le_max_left 0 _)]
      exact ENNReal.ofReal_le_ofReal hdiff
    have hlogn_nn : 0 ≤ Real.log (Real.sqrt n) := Real.log_nonneg hsqrt_ge_one
    have hint_le : ∫⁻ x in closedCube c r, ‖f x - c₀‖ₑ ∂volume ≤
        ENNReal.ofReal ((3 : ℝ) ^ n * (Real.log (Real.sqrt n) + 1 / (n : ℝ)) * (2 * r) ^ n) := by
      refine (lintegral_mono_set hsub3).trans ((lintegral_mono_ae hae_bound).trans_eq ?_)
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        volume_closedCube 0 (by positivity), setLIntegral_closedCube_log_div hn (by positivity),
        ← ENNReal.ofReal_mul hlogn_nn,
        ← ENNReal.ofReal_add (mul_nonneg hlogn_nn (by positivity)) (by positivity)]
      congr 1
      rw [show (2 * (3 * r)) ^ n = (3 : ℝ) ^ n * (2 * r) ^ n by
        rw [show 2 * (3 * r) = 3 * (2 * r) by ring, mul_pow]]; ring
    rw [setLAverage_eq, volume_closedCube c hr.le,
      ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top)]
    refine hint_le.trans ?_; rw [← ENNReal.ofReal_mul hB_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · set c₀ : ℝ := Real.log ‖WithLp.toLp 2 c‖
    refine (setLAverage_sub_cubeAvg_le_two_mul hQ hfQ c₀).trans (mul_le_mul_right ?_ _)
    have hpt : ∀ x ∈ closedCube c r, ‖f x - c₀‖ₑ ≤ ENNReal.ofReal B := by
      intro x hx; rw [closedCube_def, mem_preimage, mem_closedBall, dist_eq_norm] at hx
      have hrc : r ≤ ‖WithLp.toLp 2 c‖ := by linarith [norm_ofLp_le (WithLp.toLp 2 c)]
      have hrx : r ≤ ‖x‖ := by
        have h1 : ‖c‖ - ‖x.ofLp‖ ≤ ‖x.ofLp - c‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le c x.ofLp
        linarith [norm_ofLp_le x]
      have hdist : |‖x‖ - ‖WithLp.toLp 2 c‖| ≤ Real.sqrt n * r :=
        (abs_norm_sub_norm_le x (WithLp.toLp 2 c)).trans <|
          (dist_eq_norm x (WithLp.toLp 2 c)).symm.trans_le <|
            (dist_le_sqrt_mul_dist_ofLp x (WithLp.toLp 2 c)).trans
              (by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left hx hsqrt_pos.le)
      have hlog : |f x - c₀| ≤ Real.sqrt n :=
        (abs_log_sub_log_le_of_ge hr hrx hrc).trans
          ((div_le_div_of_nonneg_right hdist hr.le).trans_eq (mul_div_cancel_right₀ _ hr.ne'))
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hlog.trans (le_max_right _ _))
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hQ.volume_ne_zero) (.inl hQ.volume_ne_top)]
    exact (setLIntegral_mono' hQ.measurableSet hpt).trans_eq (setLIntegral_const _ _)

private theorem not_memLp_top_of_exceeds_near_zero {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ M : ℝ, 0 < M → ∀ x : EuclideanSpace ℝ (Fin n),
      x ≠ 0 → ‖x‖ < Real.exp (-M - 1) → M < |f x|) :
    ¬ MeasureTheory.MemLp f ⊤ volume := by
  intro hmem
  set M : ℝ := (eLpNorm f ⊤ volume).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hlt_top : eLpNorm f ⊤ volume < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).2 (by linarith)
  rw [eLpNorm_exponent_top hmem.aestronglyMeasurable, eLpNormEssSup] at hlt_top
  have hae : ∀ᵐ x ∂volume, ‖f x‖ₑ < ENNReal.ofReal M := ae_lt_of_essSup_lt hlt_top
  set S : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (Real.exp (-M - 1)) \ {0}
  have hS_pos : 0 < volume S := by
    rw [measure_sdiff_null (volume_singleton_zero hn)]
    exact measure_ball_pos volume 0 (Real.exp_pos _)
  have hS_sub : S ⊆ {x | ¬‖f x‖ₑ < ENNReal.ofReal M} := fun x ⟨hxB, hx0⟩ ↦ by
    rw [mem_ofPred_eq, not_lt, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hf M hM_pos x hx0 (by simpa using hxB)).le
  exact (hS_pos.trans_le ((measure_mono hS_sub).trans_eq (ae_iff.1 hae))).false

/-- Strictness of $L^\infty(\mathbb{R}^n) \subset \mathrm{BMO}(\mathbb{R}^n)$: for `1 ≤ n`,
`x ↦ Real.log ‖x‖` does not belong to $L^\infty(\mathbb{R}^n)$. -/
theorem not_memLp_top_log_norm {n : ℕ} (hn : 1 ≤ n) :
    ¬ MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖x‖) ⊤ volume := by
  refine not_memLp_top_of_exceeds_near_zero hn fun M hM x hx0 hxB ↦ ?_
  have hlog : Real.log ‖x‖ < -M - 1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hx0)).2 hxB
  rw [abs_of_neg (by linarith)]; linarith

private theorem abs_rpow_sub_abs_rpow_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a b : ℝ) :
    |(|a| ^ δ - |b| ^ δ)| ≤ |a - b| ^ δ := by
  have hsubadd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : (u + v) ^ δ ≤ u ^ δ + v ^ δ := by
    rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
    · simp [le_antisymm (by linarith) hu, le_antisymm (by linarith) hv, Real.zero_rpow hδ0.ne']
    · have hunit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ t ^ δ := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [Real.zero_rpow hδ0.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hδ1
      have h1 : 1 ≤ (u / (u + v)) ^ δ + (v / (u + v)) ^ δ :=
        ((div_self huv_pos.ne').symm.trans (add_div u v (u + v))).trans_le
          (add_le_add
            (hunit (div_nonneg hu huv_pos.le) (div_le_one_of_le₀ (by linarith) huv_pos.le))
            (hunit (div_nonneg hv huv_pos.le) (div_le_one_of_le₀ (by linarith) huv_pos.le)))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg huv_pos.le δ)
      rwa [one_mul, add_mul, Real.div_rpow hu huv_pos.le, Real.div_rpow hv huv_pos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos huv_pos δ).ne',
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos huv_pos δ).ne'] at h2
  have hhalf (x y : ℝ) : |x| ^ δ - |y| ^ δ ≤ |x - y| ^ δ := by
    have hmon := Real.rpow_le_rpow (abs_nonneg x) (by simpa using abs_add_le (x - y) y) hδ0.le
    linarith [hsubadd (abs_nonneg (x - y)) (abs_nonneg y)]
  exact abs_sub_le_iff.2 ⟨hhalf a b, by rw [abs_sub_comm]; exact hhalf b a⟩

/-- Sharp characterization of powers of $|\log \|x\||$ in $\mathrm{BMO}(\mathbb{R}^n)$:
for `1 ≤ n` and `0 ≤ δ`, `x ↦ |Real.log ‖x‖| ^ δ` belongs to $\mathrm{BMO}(\mathbb{R}^n)$
if and only if `δ ≤ 1`. -/
theorem memCubeBMO_abs_log_norm_rpow_iff {n : ℕ} {δ : ℝ} (hn : 1 ≤ n) (hδ : 0 ≤ δ) :
    MemCubeBMO (fun x : EuclideanSpace ℝ (Fin n) ↦ |Real.log ‖x‖| ^ δ) ↔ δ ≤ 1 := by
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |Real.log ‖x‖| ^ δ
  refine ⟨fun hg ↦ ?_, fun hδ1 ↦ ?_⟩
  · by_contra! hδ_gt
    have hg_bmo : TauCeti.MemBMO (g ∘ WithLp.toLp 2) volume :=
      (memCubeBMO_iff_memBMO_comp_toLp g).1 hg
    have hbmo_eq : (TauCeti.bmoSeminorm (g ∘ WithLp.toLp 2) volume).toReal = cubeBMONorm g := by
      rw [cubeBMONorm_def, eCubeBMO_eq_bmoSeminorm]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
    set r₀ : ℝ := (2 * Real.sqrt n)⁻¹
    have hr₀ : 0 < r₀ := by positivity
    set A₀ : ℝ := |⨍ y in Metric.closedBall (0 : Fin n → ℝ) r₀, (g ∘ WithLp.toLp 2) y ∂volume|
    set B : ℝ := (2 : ℝ) ^ n * cubeBMONorm g
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (cubeBMONorm_nonneg g)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hstep_bound (m : ℕ) : ((m + 1 : ℝ) * Real.log 2) ^ δ ≤ A₀ + (m : ℝ) * B := by
      set r_m : ℝ := (2 : ℝ) ^ (-(m : ℤ)) * r₀
      have hr_m : 0 < r_m := mul_pos (zpow_pos two_pos _) hr₀
      have hscale : (2 : ℝ) ^ m * r_m = r₀ := by
        simp only [r_m, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
          add_neg_cancel, zpow_zero, one_mul]
      have htel := abs_setAverage_closedBall_sub_le hg_bmo 0 hr_m m
      rw [hscale, hbmo_eq] at htel
      have havg_upper :
          ⨍ y in Metric.closedBall (0 : Fin n → ℝ) r_m, (g ∘ WithLp.toLp 2) y ∂volume ≤
            A₀ + (m : ℝ) * B := by
        have h1 : (⨍ y in Metric.closedBall (0 : Fin n → ℝ) r_m, (g ∘ WithLp.toLp 2) y ∂volume) -
            ⨍ y in Metric.closedBall (0 : Fin n → ℝ) r₀, (g ∘ WithLp.toLp 2) y ∂volume ≤
            (m : ℝ) * B := (le_abs_self _).trans (by simpa [B, mul_assoc] using htel)
        linarith [le_abs_self (⨍ y in Metric.closedBall (0 : Fin n → ℝ) r₀,
          (g ∘ WithLp.toLp 2) y ∂volume)]
      set L_m : ℝ := ((m + 1 : ℝ) * Real.log 2) ^ δ
      have hvol_pos : 0 < volume.real (Metric.closedBall (0 : Fin n → ℝ) r_m) := by
        rw [measureReal_def, Real.volume_pi_closedBall 0 hr_m.le, Fintype.card_fin,
          ENNReal.toReal_ofReal (by positivity)]; positivity
      have hint_rm : IntegrableOn (g ∘ WithLp.toLp 2) (Metric.closedBall 0 r_m) volume :=
        hg_bmo.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 r_m)
      have hae_ne : ∀ᵐ y : Fin n → ℝ ∂volume.restrict (Metric.closedBall 0 r_m), y ≠ 0 := by
        refine ae_restrict_of_ae ?_; rw [ae_iff, show {y : Fin n → ℝ | ¬y ≠ 0} = {0} by ext y; simp]
        exact volume_pi_singleton_zero hn
      have hae_lo : ∀ᵐ y : Fin n → ℝ ∂volume.restrict (Metric.closedBall 0 r_m),
          L_m ≤ (g ∘ WithLp.toLp 2) y := by
        filter_upwards [hae_ne, self_mem_ae_restrict measurableSet_closedBall] with y hy0 hyB
        rw [mem_closedBall, dist_zero_right] at hyB
        have hy_eucl_pos : 0 < ‖WithLp.toLp 2 y‖ :=
          norm_pos_iff.2 fun h ↦ hy0 (by simpa using congrArg WithLp.ofLp h)
        have hy_eucl_le : ‖WithLp.toLp 2 y‖ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ :=
          (norm_le_sqrt_mul_norm_ofLp _).trans
            ((mul_le_mul_of_nonneg_left hyB hsqrt_pos.le).trans_eq <| by
              simp only [r_m, r₀, zpow_neg, zpow_natCast, pow_succ]
              field_simp [hsqrt_pos.ne'])
        have hlog_le : Real.log ‖WithLp.toLp 2 y‖ ≤ -((m + 1 : ℝ) * Real.log 2) :=
          (Real.log_le_log hy_eucl_pos hy_eucl_le).trans_eq
            (by rw [Real.log_inv, Real.log_pow]; push_cast; ring)
        have habs_ge : (m + 1 : ℝ) * Real.log 2 ≤ |Real.log ‖WithLp.toLp 2 y‖| := by
          rw [abs_of_nonpos (hlog_le.trans (neg_nonpos.2 (by positivity)))]; linarith
        exact Real.rpow_le_rpow (by positivity) habs_ge hδ
      have hint_lo := setIntegral_mono_ae_restrict
        (integrableOn_const measure_closedBall_lt_top.ne) hint_rm hae_lo
      rw [setIntegral_const, smul_eq_mul] at hint_lo
      have havg_lower :
          L_m ≤ ⨍ y in Metric.closedBall (0 : Fin n → ℝ) r_m, (g ∘ WithLp.toLp 2) y ∂volume := by
        rw [setAverage_eq, smul_eq_mul, ← inv_mul_cancel_left₀ hvol_pos.ne' L_m]
        exact mul_le_mul_of_nonneg_left hint_lo (inv_nonneg.2 hvol_pos.le)
      exact havg_lower.trans havg_upper
    have hδ_sub_pos : 0 < δ - 1 := sub_pos.2 hδ_gt
    have hA₀_nn : 0 ≤ A₀ := abs_nonneg _
    let K : ℝ := (A₀ + B + 1) / (Real.log 2) ^ δ + 2
    have hK_gt_one : 1 < K := by
      have hdiv_nn : 0 ≤ (A₀ + B + 1) / (Real.log 2) ^ δ :=
        div_nonneg (by linarith) (Real.rpow_nonneg hlog2_pos.le δ)
      dsimp only [K]; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (K ^ (1 / (δ - 1)))
    have hm_pos : 0 < (m : ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans hK_gt_one) _).trans hm
    have hK_lt : K < (m + 1 : ℝ) ^ (δ - 1) := by
      calc K = (K ^ (1 / (δ - 1))) ^ (δ - 1) := by
            rw [← Real.rpow_mul (zero_lt_one.trans hK_gt_one).le,
              one_div_mul_cancel hδ_sub_pos.ne', Real.rpow_one]
        _ < (m : ℝ) ^ (δ - 1) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (zero_lt_one.trans hK_gt_one).le _) hm hδ_sub_pos
        _ ≤ (m + 1 : ℝ) ^ (δ - 1) := Real.rpow_le_rpow hm_pos.le (by linarith) hδ_sub_pos.le
    have hK_ge : (m + 1 : ℝ) ^ (δ - 1) ≤ (A₀ + B + 1) / (Real.log 2) ^ δ := by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hpow_split : ((m + 1 : ℝ) * Real.log 2) ^ δ =
          (m + 1 : ℝ) * (Real.log 2) ^ δ * (m + 1 : ℝ) ^ (δ - 1) := by
        rw [Real.mul_rpow hm1_pos.le hlog2_pos.le, mul_right_comm,
          ← Real.rpow_one_add' hm1_pos.le (by linarith)]; ring_nf
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog2_pos δ)]
      nlinarith [hstep_bound m, hpow_split, Real.rpow_pos_of_pos hlog2_pos δ]
    dsimp only [K] at hK_lt; linarith
  · rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · rw [show g = fun _ ↦ (1 : ℝ) by ext x; simp [g]]; exact memCubeBMO_const 1
    set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.log ‖x‖
    have hf : MemCubeBMO f := memCubeBMO_log_norm hn
    have hpt_dom (x : EuclideanSpace ℝ (Fin n)) : |g x| ≤ 1 + |f x| := by
      simp only [g, f, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) δ)]
      rcases le_or_gt |Real.log ‖x‖| 1 with hle1 | hgt1
      · linarith [Real.rpow_le_one (abs_nonneg _) hle1 hδ_pos.le, abs_nonneg (Real.log ‖x‖)]
      · linarith [show |Real.log ‖x‖| ^ δ ≤ |Real.log ‖x‖| by
          simpa using Real.rpow_le_rpow_of_exponent_le hgt1.le hδ1]
    have hg_meas : AEStronglyMeasurable g volume :=
      ((continuous_abs.measurable.comp (continuous_norm.measurable.log)).pow_const δ)
        |>.aestronglyMeasurable
    have hg_loc : LocallyIntegrable g volume := by
      have hf_norm : LocallyIntegrable (fun x ↦ ‖f x‖) volume := fun x ↦ (hf.1 x).norm
      refine ((locallyIntegrable_const (1 : ℝ)).add hf_norm).mono hg_meas (.of_forall fun x ↦ ?_)
      simpa only [Pi.add_apply, Real.norm_eq_abs, abs_abs] using (hpt_dom x).trans (le_abs_self _)
    rw [memCubeBMO_iff]
    refine ⟨hg_loc, lt_of_le_of_lt (b := 2 * (1 + eCubeBMO f)) ?_
      (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, hf.2⟩))⟩
    rw [eCubeBMO_le_iff]; intro Q hQ
    have hgQ : IntegrableOn g Q volume := by
      obtain ⟨c, r, _, _, _, hclosed⟩ := hQ
      exact (hg_loc.integrableOn_isCompact (isCompact_closedCube c r)).mono_set hclosed
    refine (setLAverage_sub_cubeAvg_le_two_mul hQ hgQ (|cubeAvg f Q| ^ δ)).trans
      (mul_le_mul_right ?_ _)
    have hpt_osc (x : EuclideanSpace ℝ (Fin n)) :
        ‖g x - |cubeAvg f Q| ^ δ‖ₑ ≤ 1 + ‖f x - cubeAvg f Q‖ₑ := by
      have h1 : ‖g x - |cubeAvg f Q| ^ δ‖ₑ ≤ ‖f x - cubeAvg f Q‖ₑ ^ δ := by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hδ_pos.le]
        exact ENNReal.ofReal_le_ofReal (abs_rpow_sub_abs_rpow_le hδ_pos hδ1 (f x) (cubeAvg f Q))
      rcases le_or_gt ‖f x - cubeAvg f Q‖ₑ 1 with hu | hu
      · exact h1.trans ((ENNReal.rpow_le_one hu hδ_pos.le).trans le_self_add)
      · have hpow1 : ‖f x - cubeAvg f Q‖ₑ ^ δ ≤ ‖f x - cubeAvg f Q‖ₑ := by
          simpa using ENNReal.rpow_le_rpow_of_exponent_le hu.le hδ1
        exact h1.trans (hpow1.trans le_add_self)
    calc ⨍⁻ x in Q, ‖g x - |cubeAvg f Q| ^ δ‖ₑ ∂volume
        ≤ ⨍⁻ x in Q, (1 + ‖f x - cubeAvg f Q‖ₑ) ∂volume := by
          rw [setLAverage_eq, setLAverage_eq]
          exact ENNReal.div_le_div_right (lintegral_mono hpt_osc) _
      _ = 1 + ⨍⁻ x in Q, ‖f x - cubeAvg f Q‖ₑ ∂volume := by
          rw [setLAverage_eq, lintegral_add_left measurable_const, setLIntegral_const, one_mul,
            ENNReal.add_div, ENNReal.div_self hQ.volume_ne_zero hQ.volume_ne_top, ← setLAverage_eq]
      _ ≤ 1 + eCubeBMO f := add_le_add_right (setLAverage_le_eCubeBMO f hQ) 1

end LogBMO

/-! ### 3. Unbounded Witness `truncNegLogNorm` and Morrey–BMO Counterexamples -/

section Counterexamples

/-- The $\kappa$-independent constant formula stated in the source paper for the Morrey–BMO
interpolation inequality on $\mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def paperMorreyBMOConst (p q : ℝ) (n : ℕ) : ℝ :=
  (q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
    (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * q) * Real.Gamma (q + 1) *
      Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p) + 1) * Real.exp 1)⁻¹ + q + 1)) ^ (1 / q)

/-- Definitional unfolding of `paperMorreyBMOConst`. -/
theorem paperMorreyBMOConst_def (p q : ℝ) (n : ℕ) :
    paperMorreyBMOConst p q n =
      (q / (q - p) + (2 : ℝ) ^ ((n : ℝ) * q / p) +
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * q) * Real.Gamma (q + 1) *
          Real.exp (((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / p) + 1) * Real.exp 1)⁻¹ + q + 1)) ^ (1 / q) := by
  rfl

/-- The radially symmetric unbounded function $x \mapsto \max(0, -\log \|x\|)$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def truncNegLogNorm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (-Real.log ‖x‖)

/-- Definitional unfolding of `truncNegLogNorm`. -/
theorem truncNegLogNorm_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    truncNegLogNorm n x = max 0 (-Real.log ‖x‖) := by rfl

private theorem measurable_truncNegLogNorm (n : ℕ) : Measurable (truncNegLogNorm n) :=
  measurable_const.max ((continuous_norm.measurable.log).neg)

private theorem truncNegLogNorm_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ truncNegLogNorm n x := le_max_left 0 _

private theorem truncNegLogNorm_le_supTruncNegLog (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    truncNegLogNorm n x ≤ supTruncNegLog n x := by
  rw [truncNegLogNorm_def, supTruncNegLog]
  by_cases hx : x = 0
  · subst hx; simp
  · exact max_le_max_left 0 (neg_le_neg (Real.log_le_log
      (norm_pos_iff.2 fun h ↦ hx (WithLp.ofLp_injective 2 h)) (norm_ofLp_le x)))

/-- For `1 ≤ n`, `truncNegLogNorm n` belongs to $\mathrm{BMO}(\mathbb{R}^n)$. -/
theorem memCubeBMO_truncNegLogNorm {n : ℕ} (hn : 1 ≤ n) : MemCubeBMO (truncNegLogNorm n) :=
  ((memCubeBMO_log_norm hn).comp_lipschitzWith (LipschitzWith.id.neg.const_max 0)).1

/-- For `1 ≤ n`, `truncNegLogNorm n` does not belong to $L^\infty(\mathbb{R}^n)$. -/
theorem not_memLp_top_truncNegLogNorm {n : ℕ} (hn : 1 ≤ n) :
    ¬ MeasureTheory.MemLp (truncNegLogNorm n) ⊤ volume := by
  refine not_memLp_top_of_exceeds_near_zero hn fun M hM x hx0 hxB ↦ ?_
  have hlog : Real.log ‖x‖ < -M - 1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hx0)).2 hxB
  rw [abs_of_nonneg (truncNegLogNorm_nonneg n x), truncNegLogNorm_def, max_eq_right (by linarith)]
  linarith

/-- For `1 ≤ n`, `truncNegLogNorm n` has strictly positive $\mathrm{BMO}$ seminorm. -/
theorem cubeBMONorm_truncNegLogNorm_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < cubeBMONorm (truncNegLogNorm n) := by
  refine lt_of_le_of_ne (cubeBMONorm_nonneg _) fun hzero ↦ ?_
  obtain ⟨b, hb⟩ := (cubeBMONorm_eq_zero_iff (memCubeBMO_truncNegLogNorm hn)).1 hzero.symm
  exact not_memLp_top_truncNegLogNorm hn ((memLp_top_const b).ae_eq hb.symm)

/-- For `1 ≤ n` and `1 ≤ p`, `truncNegLogNorm n` belongs to $L^p(\mathbb{R}^n)$. -/
theorem memLp_truncNegLogNorm {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    MeasureTheory.MemLp (truncNegLogNorm n) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp_pos).ne'
    ENNReal.ofReal_ne_top (measurable_truncNegLogNorm n).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le)
    (by rw [lintegral_supTruncNegLog_rpow hn hp_pos]; exact ENNReal.ofReal_lt_top)
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (truncNegLogNorm_nonneg n x), abs_of_nonneg (supTruncNegLog_nonneg n x)]
  exact ENNReal.ofReal_le_ofReal (truncNegLogNorm_le_supTruncNegLog n x)

/-- For `1 ≤ n` and `1 ≤ p`, `truncNegLogNorm n` has strictly positive $L^p$ norm. -/
theorem lpNorm_truncNegLogNorm_pos {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    0 < MeasureTheory.lpNorm (truncNegLogNorm n) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hmem := memLp_truncNegLogNorm hn hp
  refine lt_of_le_of_ne lpNorm_nonneg fun hzero ↦ ?_
  have he0 : eLpNorm (truncNegLogNorm n) (ENNReal.ofReal p) volume = 0 :=
    (ENNReal.toReal_eq_zero_iff _).1 hzero.symm |>.resolve_right hmem.eLpNorm_ne_top
  exact not_memLp_top_truncNegLogNorm hn ((memLp_top_const (0 : ℝ)).ae_eq
    ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp_pos).ne').1 he0).symm)

/-- Uniform $\mathcal{O}((1 - \kappa)^{-1})$ upper bound on `cubeMorreyNorm (truncNegLogNorm n) p κ`
as $\kappa \to 1^-$: for `1 ≤ n` and `1 ≤ p`, there exists `K > 0` (independent of `κ`) such that
for every `0 ≤ κ < 1`, `truncNegLogNorm n ∈ L^{p,κ}(ℝ^n)` with
`cubeMorreyNorm (truncNegLogNorm n) p κ ≤ K / (1 - κ)`. -/
theorem exists_cubeMorreyNorm_truncNegLogNorm_le {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ κ : ℝ, 0 ≤ κ → κ < 1 →
      MemCubeMorrey (truncNegLogNorm n) p κ ∧
        cubeMorreyNorm (truncNegLogNorm n) p κ ≤ K / (1 - κ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hgamma_pos : 0 < Real.Gamma (p + 1) := Real.Gamma_pos_of_pos (by linarith)
  let K₀ : ℝ := (2 : ℝ) ^ n *
    ((2 * p / (Real.exp 1 * (n : ℝ))) ^ p + (2 / (n : ℝ)) ^ p * Real.Gamma (p + 1))
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  refine ⟨K₀ ^ (1 / p), Real.rpow_pos_of_pos hK₀_pos _, fun κ hκ0 hκ1 ↦ ?_⟩
  have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ1
  have h1κ_le_one : 1 - κ ≤ 1 := by linarith
  have h1κp_le_one : (1 - κ) ^ p ≤ 1 := Real.rpow_le_one h1κ_pos.le h1κ_le_one hp_pos.le
  have hpow_bound : eCubeMorreyPow (truncNegLogNorm n) p κ ≤
      ENNReal.ofReal (K₀ / (1 - κ) ^ p) := by
    rw [eCubeMorreyPow_eq_iSup_closedCube]
    refine iSup_le fun c ↦ iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    have hdom : ∫⁻ y in closedCube c r, ‖truncNegLogNorm n y‖ₑ ^ p ∂volume ≤
        ∫⁻ y in closedCube c r, ‖supTruncNegLog n y‖ₑ ^ p ∂volume := by
      refine lintegral_mono fun y ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (truncNegLogNorm_nonneg n y), abs_of_nonneg (supTruncNegLog_nonneg n y)]
      exact ENNReal.ofReal_le_ofReal (truncNegLogNorm_le_supTruncNegLog n y)
    refine (mul_le_mul_right hdom _).trans ?_
    rcases le_or_gt 1 r with hr1 | hr1
    · have hvol_le_one : (volume (closedCube c r)) ^ (-κ) ≤ 1 := by
        rw [volume_closedCube c hr.le, ENNReal.ofReal_rpow_of_pos (by positivity)]
        exact ENNReal.ofReal_le_one.2
          (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by linarith)) (neg_nonpos.2 hκ0))
      have hnp : (n : ℝ) ^ (-p) ≤ (2 / (n : ℝ)) ^ p := by
        rw [Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le, ← one_div]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right one_le_two hn_pos.le) hp_pos.le
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnp (pow_nonneg zero_le_two n)) hgamma_pos.le
      have hterm1_nn : 0 ≤ (2 : ℝ) ^ n * (2 * p / (Real.exp 1 * (n : ℝ))) ^ p := by positivity
      refine (mul_le_mul hvol_le_one (setLIntegral_le_lintegral _ _) zero_le zero_le).trans ?_
      rw [one_mul, lintegral_supTruncNegLog_rpow hn hp_pos]
      exact (ENNReal.ofReal_le_ofReal (by dsimp only [K₀]; linarith)).trans
        (ENNReal.ofReal_le_ofReal
          (le_div_self hK₀_pos.le (Real.rpow_pos_of_pos h1κ_pos p) h1κp_le_one))
    · set t₀ : ℝ := -Real.log r
      have ht₀_pos : 0 < t₀ := neg_pos.2 (Real.log_neg hr hr1)
      have h2t₀_pos : 0 < 2 * t₀ := by positivity
      rw [setLIntegral_rpow_eq_lintegral_meas_lt (measurableSet_closedCube c r)
        (measurable_supTruncNegLog n).aemeasurable.restrict hp_pos,
        (Set.Ioc_union_Ioi_eq_Ioi h2t₀_pos.le).symm,
        lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
      have hlow : ∫⁻ t in Set.Ioc 0 (2 * t₀),
          volume {y ∈ closedCube c r | t < |supTruncNegLog n y|} *
            ENNReal.ofReal (p * t ^ (p - 1)) ≤
          ENNReal.ofReal ((2 * r) ^ n * (2 * t₀) ^ p) :=
        (setLIntegral_mono (by fun_prop) fun t _ ↦
          mul_le_mul_left ((measure_mono (sep_subset _ _)).trans_eq
            (volume_closedCube c hr.le)) _).trans_eq <| by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_Ioc_rpow_aux h2t₀_pos hp_pos, ← ENNReal.ofReal_mul (by positivity)]
      have hhigh : ∫⁻ t in Set.Ioi (2 * t₀),
          volume {y ∈ closedCube c r | t < |supTruncNegLog n y|} *
            ENNReal.ofReal (p * t ^ (p - 1)) ≤
          ENNReal.ofReal ((2 * r) ^ n * ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1))) := by
        have hexp_t₀ : (2 : ℝ) ^ n * Real.exp (-((n : ℝ) * t₀)) = (2 * r) ^ n := by
          simp only [t₀, mul_neg, neg_neg]
          rw [mul_comm (n : ℝ) (Real.log r), ← Real.rpow_def_of_pos hr, Real.rpow_natCast, mul_pow]
        have hpt_hi : ∀ t ∈ Set.Ioi (2 * t₀),
            volume {y ∈ closedCube c r | t < |supTruncNegLog n y|} *
                ENNReal.ofReal (p * t ^ (p - 1)) ≤
              ENNReal.ofReal ((2 * r) ^ n) *
                ENNReal.ofReal (p * t ^ (p - 1) * Real.exp (-((n : ℝ) / 2 * t))) := by
          intro t ht; rw [mem_Ioi] at ht
          have hsub_t : {y ∈ closedCube c r | t < |supTruncNegLog n y|} ⊆
              {y | t < supTruncNegLog n y} := fun y hy ↦ by
            simpa [abs_of_nonneg (supTruncNegLog_nonneg n y)] using hy.2
          have hv_t : volume {y ∈ closedCube c r | t < |supTruncNegLog n y|} ≤
              ENNReal.ofReal ((2 * r) ^ n * Real.exp (-((n : ℝ) / 2 * t))) := by
            refine (measure_mono hsub_t).trans ?_
            rw [volume_lt_supTruncNegLog hn (h2t₀_pos.trans ht)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hexp_t₀, mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
            linarith [mul_le_mul_of_nonneg_left (by linarith : t₀ ≤ t / 2) hn_pos.le]
          refine (mul_le_mul_left hv_t _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        refine (setLIntegral_mono (by fun_prop) hpt_hi).trans <|
          (lintegral_mono_set (Set.Ioi_subset_Ioi h2t₀_pos.le)).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_Ioi_rpow_mul_exp_neg hp_pos (half_pos hn_pos),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have hvol_pow : (volume (closedCube c r)) ^ (-κ) =
          ENNReal.ofReal ((2 * r) ^ (-((n : ℝ) * κ))) := by
        rw [volume_closedCube c hr.le, ENNReal.ofReal_rpow_of_pos (by positivity),
          ← Real.rpow_natCast (2 * r) n, ← Real.rpow_mul (by positivity)]
        congr 2; ring
      rw [hvol_pow]
      refine (mul_le_mul_right (add_le_add hlow hhigh) _).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2r_prod : (2 * r) ^ (-((n : ℝ) * κ)) * (2 * r) ^ n =
          (2 : ℝ) ^ ((n : ℝ) * (1 - κ)) * r ^ ((n : ℝ) * (1 - κ)) := by
        rw [← Real.rpow_natCast (2 * r) n, ← Real.rpow_add (by positivity),
          show -((n : ℝ) * κ) + (n : ℝ) = (n : ℝ) * (1 - κ) by ring,
          Real.mul_rpow zero_le_two hr.le]
      have h2_le : (2 : ℝ) ^ ((n : ℝ) * (1 - κ)) ≤ (2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast 2 n]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_of_le_one_right hn_pos.le h1κ_le_one)
      have hr_le_one : r ^ ((n : ℝ) * (1 - κ)) ≤ 1 :=
        Real.rpow_le_one hr.le hr1.le (mul_nonneg hn_pos.le h1κ_pos.le)
      set α : ℝ := (n : ℝ) * (1 - κ) / p
      have hα_pos : 0 < α := by positivity
      have hu_ge : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1.le
      have hlog_pow : r ^ ((n : ℝ) * (1 - κ)) * (2 * t₀) ^ p ≤
          (2 * p / (Real.exp 1 * (n : ℝ))) ^ p / (1 - κ) ^ p := by
        have hlhs_eq : r ^ ((n : ℝ) * (1 - κ)) * (2 * t₀) ^ p =
            (2 * ((r⁻¹) ^ (-α) * Real.log (r⁻¹))) ^ p := by
          rw [Real.log_inv, show -Real.log r = t₀ from rfl, Real.inv_rpow hr.le,
            ← Real.rpow_neg hr.le, neg_neg,
            Real.mul_rpow zero_le_two (mul_nonneg (Real.rpow_nonneg hr.le _) ht₀_pos.le),
            Real.mul_rpow (Real.rpow_nonneg hr.le _) ht₀_pos.le, ← Real.rpow_mul hr.le,
            show α * p = (n : ℝ) * (1 - κ) by simp only [α]; field_simp [hp_pos.ne'],
            Real.mul_rpow zero_le_two ht₀_pos.le]; ring
        have hrhs_eq : (2 * (Real.exp 1 * α)⁻¹) ^ p =
            (2 * p / (Real.exp 1 * (n : ℝ))) ^ p / (1 - κ) ^ p := by
          rw [← Real.div_rpow (by positivity) h1κ_pos.le]; congr 1; simp only [α]
          field_simp [(Real.exp_pos 1).ne', hn_pos.ne', h1κ_pos.ne', hp_pos.ne']
        rw [hlhs_eq, ← hrhs_eq]
        exact Real.rpow_le_rpow
          (mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 hr.le) _)
            (Real.log_nonneg hu_ge)))
          (mul_le_mul_of_nonneg_left (rpow_neg_mul_log_le hα_pos hu_ge) zero_le_two) hp_pos.le
      have hterm2 : r ^ ((n : ℝ) * (1 - κ)) * ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1)) ≤
          ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1)) / (1 - κ) ^ p :=
        (mul_le_of_le_one_left (by positivity) hr_le_one).trans
          (le_div_self (by positivity) (Real.rpow_pos_of_pos h1κ_pos p) h1κp_le_one)
      calc (2 * r) ^ (-((n : ℝ) * κ)) *
            ((2 * r) ^ n * (2 * t₀) ^ p +
              (2 * r) ^ n * ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1)))
          = (2 : ℝ) ^ ((n : ℝ) * (1 - κ)) *
              (r ^ ((n : ℝ) * (1 - κ)) * (2 * t₀) ^ p +
                r ^ ((n : ℝ) * (1 - κ)) * ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1))) := by
            rw [← mul_add, ← mul_assoc, h2r_prod]; ring
        _ ≤ (2 : ℝ) ^ n *
              ((2 * p / (Real.exp 1 * (n : ℝ))) ^ p / (1 - κ) ^ p +
                ((2 / (n : ℝ)) ^ p * Real.Gamma (p + 1)) / (1 - κ) ^ p) :=
            mul_le_mul h2_le (add_le_add hlog_pow hterm2) (by positivity) (by positivity)
        _ = K₀ / (1 - κ) ^ p := by dsimp only [K₀]; ring
  have heMorrey : eCubeMorrey (truncNegLogNorm n) p κ ≤
      ENNReal.ofReal (K₀ ^ (1 / p) / (1 - κ)) := by
    rw [eCubeMorrey_def]
    refine (ENNReal.rpow_le_rpow hpow_bound (one_div_nonneg.2 hp_pos.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hK₀_pos (Real.rpow_pos_of_pos h1κ_pos p))]
    congr 1
    rw [Real.div_rpow hK₀_pos.le (Real.rpow_nonneg h1κ_pos.le p),
      ← Real.rpow_mul h1κ_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨(memCubeMorrey_iff_aestronglyMeasurable hp).2
    ⟨(measurable_truncNegLogNorm n).aestronglyMeasurable, heMorrey.trans_lt ENNReal.ofReal_lt_top⟩,
    ?_⟩
  rw [cubeMorreyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heMorrey).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- For `1 ≤ n`, `1 ≤ p`, `0 ≤ κ`, and `κ < 1`, `truncNegLogNorm n` belongs to the Morrey space
$L^{p,\kappa}(\mathbb{R}^n)$. -/
theorem memCubeMorrey_truncNegLogNorm {n : ℕ} {p κ : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) : MemCubeMorrey (truncNegLogNorm n) p κ :=
  ((exists_cubeMorreyNorm_truncNegLogNorm_le hn hp).choose_spec.2 κ hκ0 hκ1).1

/-- Uniform $\Omega((1 - \kappa)^{-1})$ lower bound on `cubeMorreyNorm (truncNegLogNorm n) q κ`
as $\kappa \to 1^-$: for `1 ≤ n`, there exists `c₀ > 0` (depending only on `n`, independent of
`q ≥ 1` and `κ ∈ (0, 1)`) such that `c₀ / (1 - κ) ≤ cubeMorreyNorm (truncNegLogNorm n) q κ`
whenever `1 ≤ q` and `0 < κ < 1`. -/
theorem exists_le_cubeMorreyNorm_truncNegLogNorm {n : ℕ} (hn : 1 ≤ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ q κ : ℝ, 1 ≤ q → 0 < κ → κ < 1 →
      c₀ / (1 - κ) ≤ cubeMorreyNorm (truncNegLogNorm n) q κ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  set s₀ : ℝ := min 1 ((2 / Real.sqrt n) ^ (n : ℝ)) * Real.exp (-1)
  have hs₀_pos : 0 < s₀ :=
    mul_pos (lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)
  have hs₀_le_one : s₀ ≤ 1 :=
    (mul_le_mul (min_le_left _ _) (Real.exp_le_one_iff.2 (by linarith))
      (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
  refine ⟨s₀ / (n : ℝ), div_pos hs₀_pos hn_pos, fun q κ hq hκ0 hκ1 ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ1
  set α : ℝ := (n : ℝ) * (1 - κ)
  have hα_pos : 0 < α := mul_pos hn_pos h1κ_pos
  have hα_le_n : α ≤ n := mul_le_of_le_one_right hn_pos.le (sub_lt_self 1 hκ0).le
  set rStar : ℝ := (Real.sqrt n)⁻¹ * Real.exp (-α⁻¹)
  have hrStar_pos : 0 < rStar := by positivity
  set dStar : ℝ := 2 * rStar
  have hdStar_pos : 0 < dStar := by positivity
  have hQStar : IsAxisCube (closedCube (0 : Fin n → ℝ) rStar) := isAxisCube_closedCube 0 hrStar_pos
  have hae_lo : ∀ᵐ y ∂volume.restrict (closedCube (0 : Fin n → ℝ) rStar),
      ENNReal.ofReal ((α⁻¹) ^ q) ≤ ‖truncNegLogNorm n y‖ₑ ^ q := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero hn),
      self_mem_ae_restrict hQStar.measurableSet] with y hy0 hyQ
    rw [closedCube_def, mem_preimage, mem_closedBall, dist_zero_right] at hyQ
    have hy_le : ‖y‖ ≤ Real.exp (-α⁻¹) :=
      (norm_le_sqrt_mul_norm_ofLp y).trans
        ((mul_le_mul_of_nonneg_left hyQ hsqrt_pos.le).trans_eq
          (by simp only [rStar]; rw [mul_inv_cancel_left₀ hsqrt_pos.ne']))
    have hlog_le : Real.log ‖y‖ ≤ -α⁻¹ := (Real.log_le_iff_le_exp (norm_pos_iff.2 hy0)).2 hy_le
    have htrunc_ge : α⁻¹ ≤ truncNegLogNorm n y :=
      (by linarith : α⁻¹ ≤ -Real.log ‖y‖).trans (le_max_right 0 _)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (truncNegLogNorm_nonneg n y),
      ← ENNReal.ofReal_rpow_of_pos (inv_pos.2 hα_pos)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htrunc_ge) hq_pos.le
  have hpow_lo : ENNReal.ofReal ((α⁻¹) ^ q * dStar ^ α) ≤
      eCubeMorreyPow (truncNegLogNorm n) q κ := by
    refine (?_ : ENNReal.ofReal ((α⁻¹) ^ q * dStar ^ α) ≤
      (volume (closedCube (0 : Fin n → ℝ) rStar)) ^ (-κ) *
        ∫⁻ y in closedCube (0 : Fin n → ℝ) rStar, ‖truncNegLogNorm n y‖ₑ ^ q ∂volume).trans
      (le_eCubeMorreyPow (truncNegLogNorm n) q κ hQStar)
    calc ENNReal.ofReal ((α⁻¹) ^ q * dStar ^ α)
        = (volume (closedCube (0 : Fin n → ℝ) rStar)) ^ (-κ) *
            ∫⁻ _ in closedCube (0 : Fin n → ℝ) rStar, ENNReal.ofReal ((α⁻¹) ^ q) ∂volume := by
          rw [setLIntegral_const, volume_closedCube 0 hrStar_pos.le,
            show 2 * rStar = dStar from rfl, ENNReal.ofReal_rpow_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_natCast dStar n, ← Real.rpow_mul hdStar_pos.le,
            mul_left_comm, ← Real.rpow_add hdStar_pos]; congr 2; simp only [α]; ring
      _ ≤ _ := mul_le_mul_right (lintegral_mono_ae hae_lo) _
  have hdStar_lo : s₀ ≤ dStar ^ α := by
    have h2r_eq : dStar ^ α = (2 / Real.sqrt n) ^ α * Real.exp (-1) := by
      rw [show dStar = (2 / Real.sqrt n) * Real.exp (-α⁻¹) by
        simp only [dStar, rStar, div_eq_mul_inv, mul_assoc],
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        neg_mul, inv_mul_cancel₀ hα_pos.ne']
    rw [h2r_eq]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rcases le_or_gt 1 (2 / Real.sqrt n) with hge1 | hlt1
    · exact (min_le_left _ _).trans (Real.one_le_rpow hge1 hα_pos.le)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1.le hα_le_n)
  have hs₀_q : s₀ ≤ (dStar ^ α) ^ (1 / q) :=
    (Real.rpow_one s₀).symm.trans_le <|
      (Real.rpow_le_rpow_of_exponent_ge hs₀_pos hs₀_le_one (div_le_one_of_le₀ hq hq_pos.le)).trans
        (Real.rpow_le_rpow hs₀_pos.le hdStar_lo (one_div_nonneg.2 hq_pos.le))
  have heMorrey_lo : ENNReal.ofReal ((s₀ / (n : ℝ)) / (1 - κ)) ≤
      eCubeMorrey (truncNegLogNorm n) q κ := by
    rw [eCubeMorrey_def]
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      ((ENNReal.ofReal_rpow_of_pos (by positivity)).symm.trans_le
        (ENNReal.rpow_le_rpow hpow_lo (one_div_nonneg.2 hq_pos.le)))
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      show (s₀ / (n : ℝ)) / (1 - κ) = α⁻¹ * s₀ by
        simp only [α]; field_simp [hn_pos.ne', h1κ_pos.ne']]
    exact mul_le_mul_of_nonneg_left hs₀_q (by positivity)
  have hmem := memCubeMorrey_truncNegLogNorm hn hq hκ0.le hκ1
  rw [cubeMorreyNorm_def, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (s₀ / (n : ℝ)) / (1 - κ))]
  exact ENNReal.toReal_mono hmem.eCubeMorrey_ne_top heMorrey_lo

/-! #### 3.1 Disproof of Cube-Cutoff Stability in $\mathrm{BMO}(\mathbb{R}^n)$ -/

/-- Even for a constant function $f \equiv 1$ (`cubeBMONorm f = 0`), multiplying by the indicator
of the unit cube $[0, 1)^n$ (`1 ≤ n`) produces a strictly positive $\mathrm{BMO}$ seminorm,
violating `cubeBMONorm (Q.indicator f) ≤ 2 * cubeBMONorm f`. -/
theorem exists_memCubeBMO_indicator_norm_gt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin n))),
      MemCubeBMO f ∧ MemCubeBMO (Q.indicator f) ∧ IsAxisCube Q ∧
        cubeBMONorm f = 0 ∧ 2 * cubeBMONorm f < cubeBMONorm (Q.indicator f) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1
  set Q : Set (EuclideanSpace ℝ (Fin n)) := halfOpenCube (0 : Fin n → ℝ) 1
  have hQ : IsAxisCube Q := isAxisCube_halfOpenCube 0 one_pos
  have hind_lp : MeasureTheory.MemLp (Q.indicator f) ⊤ volume := by
    refine memLp_top_of_bound (aestronglyMeasurable_const.indicator hQ.measurableSet) 1
      (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Q <;> simp [f, hx]
  have hind_bmo : MemCubeBMO (Q.indicator f) := MemLp.memCubeBMO hind_lp
  refine ⟨f, Q, memCubeBMO_const 1, hind_bmo, hQ, cubeBMONorm_const 1, ?_⟩
  rw [cubeBMONorm_const, mul_zero]
  refine lt_of_le_of_ne (cubeBMONorm_nonneg _) fun hzero ↦ ?_
  obtain ⟨b, hb⟩ := (cubeBMONorm_eq_zero_iff hind_bmo).1 hzero.symm
  have hb1 : b = 1 := by
    by_contra hb_ne
    have hsub : Q ⊆ {x | Q.indicator f x ≠ b} := fun x hx ↦ by
      rw [mem_ofPred_eq, indicator_of_mem hx]; exact Ne.symm hb_ne
    exact hQ.volume_ne_zero (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.1 hb)) zero_le)
  set Q' : Set (EuclideanSpace ℝ (Fin n)) := halfOpenCube (fun _ : Fin n ↦ (-1 : ℝ)) 1
  have hQ' : IsAxisCube Q' := isAxisCube_halfOpenCube _ one_pos
  have hb0 : b = 0 := by
    by_contra hb_ne
    let i₀ : Fin n := ⟨0, hn⟩
    have hsub : Q' ⊆ {x | Q.indicator f x ≠ b} := by
      intro x hx'
      have hx_not : x ∉ Q := by
        intro hxQ
        rw [show Q = halfOpenCube 0 1 from rfl, halfOpenCube_def, mem_ofPred_eq] at hxQ
        rw [show Q' = halfOpenCube (fun _ ↦ -1) 1 from rfl, halfOpenCube_def, mem_ofPred_eq] at hx'
        have h1 := hxQ i₀; have h2 := hx' i₀
        simp only [Pi.zero_apply, zero_add] at h1; linarith [h1.1, h2.2]
      rw [mem_ofPred_eq, indicator_of_notMem hx_not]; exact Ne.symm hb_ne
    exact hQ'.volume_ne_zero (le_antisymm ((measure_mono hsub).trans_eq (ae_iff.1 hb)) zero_le)
  linarith

private theorem setIntegral_mono_set_of_subset {n : ℕ} {s t : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (ht : MeasurableSet t) (hst : s ⊆ t)
    (hf : IntegrableOn f t volume) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in s, f x ∂volume ≤ ∫ x in t, f x ∂volume := by
  have hle : ENNReal.ofReal (∫ x in s, f x ∂volume) ≤ ENNReal.ofReal (∫ x in t, f x ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hf.mono_set hst) (ae_of_all _ hnn),
      ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hnn)]
    exact lintegral_mono_set hst
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg ht fun x _ ↦ hnn x)).1 hle

/-- Multiplying `truncNegLogNorm n ∈ L^{p,κ}(ℝ^n) ∩ BMO(ℝ^n)` (`1 ≤ n`, `1 ≤ p`, `0 < κ < 1`) by
the indicator of the unit cube $[0, 1)^n$ leaves $\mathrm{BMO}(\mathbb{R}^n)$ altogether. -/
theorem not_memCubeBMO_indicator_truncNegLogNorm {n : ℕ} {p κ : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    MemCubeMorrey (truncNegLogNorm n) p κ ∧
      MemCubeBMO (truncNegLogNorm n) ∧
      IsAxisCube (halfOpenCube (0 : Fin n → ℝ) 1) ∧
      ¬ MemCubeBMO ((halfOpenCube (0 : Fin n → ℝ) 1).indicator (truncNegLogNorm n)) := by
  set Q : Set (EuclideanSpace ℝ (Fin n)) := halfOpenCube (0 : Fin n → ℝ) 1
  refine ⟨memCubeMorrey_truncNegLogNorm hn hp hκ0.le hκ1, memCubeBMO_truncNegLogNorm hn,
    isAxisCube_halfOpenCube 0 one_pos, fun hind ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := Q.indicator (truncNegLogNorm n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  set M : ℝ := cubeBMONorm g
  have hM_nn : 0 ≤ M := cubeBMONorm_nonneg g
  set E : ℝ := 2 * (2 : ℝ) ^ n * M + 2
  have hE_pos : 0 < E := by positivity
  set r : ℝ := (Real.sqrt n)⁻¹ * Real.exp (-E)
  have hr_pos : 0 < r := by positivity
  have hr_lt_one : r < 1 :=
    (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hsqrt_ge_one) (Real.exp_pos _).le).trans_lt
      (by linarith [Real.exp_lt_one_iff.2 (by linarith : -E < 0)])
  set R : Set (EuclideanSpace ℝ (Fin n)) := openCube (0 : Fin n → ℝ) r
  have hR : IsAxisCube R := isAxisCube_openCube 0 hr_pos
  have hRQ : R ∩ Q = halfOpenCube (0 : Fin n → ℝ) r := by
    ext x
    simp only [R, Q, openCube_def, halfOpenCube_def, mem_inter_iff, mem_preimage, mem_ball,
      dist_pi_lt_iff hr_pos, Real.dist_eq, Pi.zero_apply, sub_zero, zero_add, mem_ofPred_eq,
      abs_lt]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h2 i).1, (h1 i).2⟩, fun h ↦
      ⟨fun i ↦ ⟨by linarith [(h i).1], (h i).2⟩, fun i ↦ ⟨(h i).1, (h i).2.trans hr_lt_one⟩⟩⟩
  have hvolR_real : volume.real R = (2 * r) ^ n := by
    rw [measureReal_def, volume_openCube 0 hr_pos, ENNReal.toReal_ofReal (by positivity)]
  have hvolRQ_real : volume.real (halfOpenCube (0 : Fin n → ℝ) r) = r ^ n := by
    rw [measureReal_def, volume_halfOpenCube 0 hr_pos.le, ENNReal.toReal_ofReal (by positivity)]
  have hgR : IntegrableOn g R volume := hind.integrableOn_cube hR
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ indicator_nonneg (fun y _ ↦ truncNegLogNorm_nonneg n y) x
  have hae_RQ : ∀ᵐ x ∂volume.restrict (halfOpenCube (0 : Fin n → ℝ) r), E ≤ g x := by
    filter_upwards [ae_restrict_of_ae (ae_ne_zero hn),
      self_mem_ae_restrict (measurableSet_halfOpenCube 0 r)] with x hx0 hxHr
    have hxQ : x ∈ Q := (hRQ.symm ▸ hxHr).2
    have hx_ofLp_le : ‖x.ofLp‖ ≤ r := by
      rw [halfOpenCube_def, mem_ofPred_eq] at hxHr
      refine (pi_norm_le_iff_of_nonneg hr_pos.le).2 fun i ↦ ?_
      have hi := hxHr i; simp only [Pi.zero_apply, zero_add] at hi
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hi.1], hi.2.le⟩
    have hx_le : ‖x‖ ≤ Real.exp (-E) :=
      (norm_le_sqrt_mul_norm_ofLp x).trans
        ((mul_le_mul_of_nonneg_left hx_ofLp_le hsqrt_pos.le).trans_eq
          (by simp only [r]; rw [mul_inv_cancel_left₀ hsqrt_pos.ne']))
    have hlog_le : Real.log ‖x‖ ≤ -E := (Real.log_le_iff_le_exp (norm_pos_iff.2 hx0)).2 hx_le
    simp only [g, indicator_of_mem hxQ, truncNegLogNorm_def]
    exact (by linarith : E ≤ -Real.log ‖x‖).trans (le_max_right 0 _)
  have hint_RQ : r ^ n * E ≤ ∫ x in R, g x ∂volume := by
    have hsub_RQ : halfOpenCube (0 : Fin n → ℝ) r ⊆ R := hRQ ▸ inter_subset_left
    refine (?_ : r ^ n * E ≤ ∫ x in halfOpenCube (0 : Fin n → ℝ) r, g x ∂volume).trans
      (setIntegral_mono_set_of_subset hR.measurableSet hsub_RQ hgR hg_nn)
    rw [← hvolRQ_real, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_ae_restrict
      (integrableOn_const (by rw [volume_halfOpenCube 0 hr_pos.le]; exact ENNReal.ofReal_ne_top))
      (hgR.mono_set hsub_RQ) hae_RQ
  set m_r : ℝ := cubeAvg g R
  have hm_r_lo : E / (2 : ℝ) ^ n ≤ m_r := by
    rw [show m_r = (volume.real R)⁻¹ * ∫ x in R, g x ∂volume from
      cubeAvg_eq_inv_volumeReal_mul_integral g R, hvolR_real]
    exact (by rw [mul_pow]; field_simp [(pow_pos hr_pos n).ne'] :
      E / (2 : ℝ) ^ n = ((2 * r) ^ n)⁻¹ * (r ^ n * E)).trans_le
      (mul_le_mul_of_nonneg_left hint_RQ (by positivity))
  have hm_r_pos : 0 < m_r := (div_pos hE_pos (by positivity)).trans_le hm_r_lo
  have hvol_diff : volume.real (R \ Q) = ((2 : ℝ) ^ n - 1) * r ^ n := by
    rw [sdiff_self_inter.symm, hRQ, measureReal_def,
      measure_sdiff (hRQ ▸ inter_subset_left) (measurableSet_halfOpenCube 0 r).nullMeasurableSet
        (by rw [volume_halfOpenCube 0 hr_pos.le]; exact ENNReal.ofReal_ne_top),
      volume_openCube 0 hr_pos, volume_halfOpenCube 0 hr_pos.le,
      ← ENNReal.ofReal_sub _ (by positivity),
      ENNReal.toReal_ofReal (sub_nonneg.2 (pow_le_pow_left₀ hr_pos.le (by linarith) n)), mul_pow]
    ring
  have hosc_lo : m_r * (((2 : ℝ) ^ n - 1) * r ^ n) ≤ ∫ x in R, |g x - m_r| ∂volume := by
    have hg_sub_int : IntegrableOn (fun x ↦ |g x - m_r|) R volume :=
      (hgR.sub (integrableOn_const hR.volume_ne_top)).norm
    refine (?_ : m_r * (((2 : ℝ) ^ n - 1) * r ^ n) = ∫ x in R \ Q, |g x - m_r| ∂volume).trans_le
      (setIntegral_mono_set_of_subset hR.measurableSet sdiff_subset hg_sub_int
        fun _ ↦ abs_nonneg _)
    rw [← hvol_diff, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_congr_fun (hR.measurableSet.diff (measurableSet_halfOpenCube 0 1))
      fun x hx ↦ by simp [g, hx.2, abs_of_pos hm_r_pos]
  have hbmo_ge : m_r / 2 ≤ M := by
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      simpa using pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two hn
    have hfrac : (1 : ℝ) / 2 ≤ ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
    refine ((by ring : m_r / 2 = m_r * (1 / 2)).trans_le
      (mul_le_mul_of_nonneg_left hfrac hm_r_pos.le)).trans ?_
    refine ((by rw [hvolR_real, mul_pow]; field_simp [(pow_pos hr_pos n).ne'] :
      m_r * (((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) =
        (volume.real R)⁻¹ * (m_r * (((2 : ℝ) ^ n - 1) * r ^ n))).trans_le
      (mul_le_mul_of_nonneg_left hosc_lo (inv_nonneg.2 hR.volumeReal_pos.le))).trans
      (inv_volumeReal_mul_setIntegral_sub_cubeAvg_le hind hR)
  have h1 : E ≤ m_r * (2 : ℝ) ^ n := (div_le_iff₀ (pow_pos two_pos n)).1 hm_r_lo
  have h2 : m_r * (2 : ℝ) ^ n ≤ (2 * M) * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith [show E = 2 * (2 : ℝ) ^ n * M + 2 from rfl]

/-! #### 3.2 Disproof of $\kappa$-Independence in Morrey–$\mathrm{BMO}$ Interpolation -/

/-- No constant `C` independent of $\kappa \in (0, 1)$ can satisfy the Morrey–$\mathrm{BMO}$
interpolation inequality
`cubeMorreyNorm f q κ ≤ C * (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q)`
for `1 ≤ n` and `1 ≤ p < q`. -/
theorem not_exists_kappa_indep_morrey_bmo_const {n : ℕ} {p q : ℝ} (hn : 1 ≤ n)
    (hp : 1 ≤ p) (hpq : p < q) :
    ¬ ∃ C : ℝ, ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCubeMorrey f p κ → MemCubeBMO f →
          cubeMorreyNorm f q κ ≤
            C * (cubeMorreyNorm f p κ) ^ (p / q) * (cubeBMONorm f) ^ (1 - p / q) := by
  rintro ⟨C, hC⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq : 1 ≤ q := hp.trans hpq.le
  have hq_pos : 0 < q := hp_pos.trans hpq
  set θ : ℝ := 1 - p / q
  have hθ_pos : 0 < θ := sub_pos.2 ((div_lt_one hq_pos).2 hpq)
  set f := truncNegLogNorm n
  have hbmo : MemCubeBMO f := memCubeBMO_truncNegLogNorm hn
  set M : ℝ := cubeBMONorm f
  have hM_pos : 0 < M := cubeBMONorm_truncNegLogNorm_pos hn
  obtain ⟨K, hK_pos, hK⟩ := exists_cubeMorreyNorm_truncNegLogNorm_le (p := p) hn hp
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_le_cubeMorreyNorm_truncNegLogNorm hn
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right one_pos
  set B : ℝ := C' * K ^ (p / q) * M ^ θ
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := min (1 / 2) ((c₀ / (2 * B)) ^ (1 / θ))
  have hδ_pos : 0 < δ := lt_min one_half_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  set κ : ℝ := 1 - δ
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  obtain ⟨hmem_p, hup_p⟩ := hK κ hκ0.le hκ1
  have hlo_q := hc₀ q κ hq hκ0 hκ1
  rw [show 1 - κ = δ by ring] at hup_p hlo_q
  have hineq : cubeMorreyNorm f q κ ≤ C * (cubeMorreyNorm f p κ) ^ (p / q) * M ^ θ :=
    hC κ hκ0 hκ1 f hmem_p hbmo
  have hrhs : C * (cubeMorreyNorm f p κ) ^ (p / q) * M ^ θ ≤ B * δ ^ (-(p / q)) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C 1)
      (Real.rpow_le_rpow (cubeMorreyNorm_nonneg _ _ _) hup_p (by positivity))
      (Real.rpow_nonneg (cubeMorreyNorm_nonneg _ _ _) _) hC'_pos.le)
      (Real.rpow_nonneg hM_pos.le _)).trans_eq <| by
      rw [div_eq_mul_inv, Real.mul_rpow hK_pos.le (inv_nonneg.2 hδ_pos.le),
        Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
      simp only [B]; ring
  have hc₀_le : c₀ ≤ B * δ ^ θ := by
    refine ((div_le_iff₀ hδ_pos).1 (hlo_q.trans (hineq.trans hrhs))).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add_one hδ_pos.ne']; congr 2; simp only [θ]; ring
  have hBδ_le : B * δ ^ θ ≤ c₀ / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hθ_pos.le)
      hB_pos.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
      field_simp [hB_pos.ne']
  linarith

/-- Explicit counterexample to `paperMorreyBMOConst`: for every `1 ≤ n` and `1 ≤ p < q`, there
exist `κ ∈ (0, 1)` and `f ∈ L^{p,κ}(ℝ^n) ∩ BMO(ℝ^n)` violating the Morrey–$\mathrm{BMO}$
inequality with constant `paperMorreyBMOConst p q n`. -/
theorem exists_counterexample_paperMorreyBMOConst {n : ℕ} {p q : ℝ} (hn : 1 ≤ n)
    (hp : 1 ≤ p) (hpq : p < q) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCubeMorrey f p κ ∧ MemCubeBMO f ∧
          paperMorreyBMOConst p q n * (cubeMorreyNorm f p κ) ^ (p / q) *
            (cubeBMONorm f) ^ (1 - p / q) < cubeMorreyNorm f q κ := by
  by_contra h; push Not at h
  exact not_exists_kappa_indep_morrey_bmo_const hn hp hpq
    ⟨paperMorreyBMOConst p q n, fun κ hκ0 hκ1 f hfp hfb ↦ h κ hκ0 hκ1 f hfp hfb⟩

/-! #### 3.3 Disproof of $\kappa$-Independence in the Morrey–$\mathrm{BMO}$ Bilinear Estimate -/

private theorem cubeMorreyNorm_mul_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {p : ℝ} (hp : 0 < p) (κ : ℝ) :
    cubeMorreyNorm (f * f) p κ = (cubeMorreyNorm f (2 * p) κ) ^ (2 : ℕ) := by
  have hpow : eCubeMorreyPow (f * f) p κ = eCubeMorreyPow f (2 * p) κ := by
    simp only [eCubeMorreyPow_def]
    refine iSup_congr fun Q ↦ iSup_congr fun _ ↦ congrArg _ (lintegral_congr fun y ↦ ?_)
    rw [Pi.mul_apply, eNorm_mul, ← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul]
  have he : eCubeMorrey (f * f) p κ = (eCubeMorrey f (2 * p) κ) ^ (2 : ℝ) := by
    rw [eCubeMorrey_def, eCubeMorrey_def, hpow, ← ENNReal.rpow_mul,
      show 1 / (2 * p) * 2 = 1 / p by field_simp [hp.ne']]
  rw [cubeMorreyNorm_def, cubeMorreyNorm_def, he, ← ENNReal.toReal_rpow, Real.rpow_two]

/-- No constant `C` independent of $\kappa \in (0, 1)$ can satisfy the Morrey–$\mathrm{BMO}$
bilinear inequality
`cubeMorreyNorm (F * G) p κ ≤ C * (cubeMorreyNorm F p κ * cubeBMONorm G +
  cubeMorreyNorm G p κ * cubeBMONorm F)` for `1 ≤ n` and `1 ≤ p`. -/
theorem not_exists_kappa_indep_morrey_bmo_bilinear_const {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCubeMorrey F p κ → MemCubeBMO F → MemCubeMorrey G p κ → MemCubeBMO G →
          cubeMorreyNorm (F * G) p κ ≤
            C * (cubeMorreyNorm F p κ * cubeBMONorm G +
              cubeMorreyNorm G p κ * cubeBMONorm F) := by
  rintro ⟨C, hC⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set f := truncNegLogNorm n
  have hbmo : MemCubeBMO f := memCubeBMO_truncNegLogNorm hn
  set M : ℝ := cubeBMONorm f
  have hM_pos : 0 < M := cubeBMONorm_truncNegLogNorm_pos hn
  obtain ⟨K, hK_pos, hK⟩ := exists_cubeMorreyNorm_truncNegLogNorm_le (p := p) hn hp
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_le_cubeMorreyNorm_truncNegLogNorm hn
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right one_pos
  set B : ℝ := 2 * C' * K * M
  have hB_pos : 0 < B := by positivity
  set δ : ℝ := min (1 / 2) (c₀ ^ 2 / (2 * B))
  have hδ_pos : 0 < δ := lt_min one_half_pos (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  set κ : ℝ := 1 - δ
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  obtain ⟨hmem_p, hup_p⟩ := hK κ hκ0.le hκ1
  have hlo_2p := hc₀ (2 * p) κ (by linarith) hκ0 hκ1
  rw [show 1 - κ = δ by ring] at hup_p hlo_2p
  have hineq := hC κ hκ0 hκ1 f f hmem_p hbmo hmem_p hbmo
  rw [cubeMorreyNorm_mul_self f hp_pos κ] at hineq
  have hlhs : (c₀ / δ) ^ 2 ≤ (cubeMorreyNorm f (2 * p) κ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlo_2p 2
  have hrhs : C * (cubeMorreyNorm f p κ * M + cubeMorreyNorm f p κ * M) ≤ B / δ := by
    rw [← two_mul]
    refine (mul_le_mul (le_max_left C 1)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hup_p hM_pos.le) zero_le_two)
      (mul_nonneg zero_le_two (mul_nonneg (cubeMorreyNorm_nonneg _ _ _) hM_pos.le))
      hC'_pos.le).trans_eq ?_
    simp only [B]; ring
  have hmul := mul_le_mul_of_nonneg_right (hlhs.trans (hineq.trans hrhs)) (sq_pos_of_pos hδ_pos).le
  have h1 : (c₀ / δ) ^ 2 * δ ^ 2 = c₀ ^ 2 := by field_simp [hδ_pos.ne']
  have h2 : B / δ * δ ^ 2 = B * δ := by field_simp [hδ_pos.ne']
  have hBδ_le : B * δ ≤ c₀ ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
  linarith [sq_pos_of_pos hc₀_pos]

/-- No constant `C` independent of $\kappa \in (0, 1)$ can satisfy the geometric-mean
Morrey–$\mathrm{BMO}$ bilinear inequality
`cubeMorreyNorm (F * G) p κ ≤ C * (cubeMorreyNorm F p κ * cubeBMONorm G *
  (cubeMorreyNorm G p κ * cubeBMONorm F)) ^ ((1 : ℝ) / 2)` for `1 ≤ n` and `1 ≤ p`. -/
theorem not_exists_kappa_indep_morrey_bmo_bilinear_geom_const {n : ℕ} {p : ℝ} (hn : 1 ≤ n)
    (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, ∀ κ : ℝ, 0 < κ → κ < 1 →
      ∀ F G : EuclideanSpace ℝ (Fin n) → ℝ,
        MemCubeMorrey F p κ → MemCubeBMO F → MemCubeMorrey G p κ → MemCubeBMO G →
          cubeMorreyNorm (F * G) p κ ≤
            C * (cubeMorreyNorm F p κ * cubeBMONorm G *
              (cubeMorreyNorm G p κ * cubeBMONorm F)) ^ ((1 : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  refine not_exists_kappa_indep_morrey_bmo_bilinear_const hn hp ⟨max C 0, ?_⟩
  intro κ hκ0 hκ1 F G hFp hFbmo hGp hGbmo
  set a : ℝ := cubeMorreyNorm F p κ * cubeBMONorm G
  set b : ℝ := cubeMorreyNorm G p κ * cubeBMONorm F
  have ha : 0 ≤ a := mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)
  have hb : 0 ≤ b := mul_nonneg (cubeMorreyNorm_nonneg _ _ _) (cubeBMONorm_nonneg _)
  have hgeom : (a * b) ^ ((1 : ℝ) / 2) ≤ a + b := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc cubeMorreyNorm (F * G) p κ
      ≤ C * (a * b) ^ ((1 : ℝ) / 2) := hC κ hκ0 hκ1 F G hFp hFbmo hGp hGbmo
    _ ≤ max C 0 * (a * b) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (mul_nonneg ha hb) _)
    _ ≤ max C 0 * (a + b) := mul_le_mul_of_nonneg_left hgeom (le_max_right C 0)

end Counterexamples

end Papers.arxiv_2303_01981
