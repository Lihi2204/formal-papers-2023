module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.AveragingKernels

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Oscillatory Integral Decay for Negative-Moment Averaging Kernels

This module proves the oscillatory decay estimate for the weighted
negative-moment integral
$\Upsilon_r(\eta) := \int_\eta^{2\eta} K_\eta(x) x^{-r} f(x/\varepsilon)\,dx$
when $K \in \mathbb{K}^{-p, q}([1, 2])$ and $f \in C(\mathbb{R})$ is $1$-periodic, via $(q+1)$-fold
integration by parts against the iterated zero-mean primitives of $f - \langle f \rangle$ followed
by a bounded-variation unit-period partition estimate on $[\eta/\varepsilon, 2\eta/\varepsilon]$.

## Main declarations

* `Papers.arxiv_2308_07563.upsilonIntegral`: oscillatory negative-moment integral
  $\Upsilon_r(\eta) = \int_\eta^{2\eta} K_\eta(x) x^{-r} f(x / \varepsilon)\,dx$.
* `Papers.arxiv_2308_07563.averaging_kernel_decay_estimate`: $(q+1)$-fold integration-by-parts
  and bounded-variation decay bound for $|\Upsilon_r(\eta)|$ for $r \le p$ and $r > p$.

## Source correspondence

* `averaging_kernels.tex`, and `appendix_proofs.tex` lines 40--106
  (`arXiv:2308.07563v1`): `upsilonIntegral`, `averaging_kernel_decay_estimate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07563

open MeasureTheory Set Function Filter intervalIntegral
open scoped ENNReal NNReal Topology

/-- Oscillatory negative-moment integral
$\Upsilon_r(\eta) := \int_\eta^{2\eta} K_\eta(x) x^{-r} f(x / \varepsilon)\,dx$
from `averaging_kernels.tex`, `\label{eq:averaged_decay}`. -/
noncomputable def upsilonIntegral (K f : ℝ → ℝ) (ε : ℝ) (r : ℕ) (η : ℝ) : ℝ :=
  ∫ x in η..(2 * η), rescaledKernel K η x * (x ^ r)⁻¹ * f (x / ε)

theorem upsilonIntegral_def (K f : ℝ → ℝ) (ε : ℝ) (r : ℕ) (η : ℝ) :
    upsilonIntegral K f ε r η =
      ∫ x in η..(2 * η), rescaledKernel K η x * (x ^ r)⁻¹ * f (x / ε) := by rfl

/-- Clamping helper extending a `BoundedVariationOn` function on `[1, 2]` to `ℝ`. -/
private def clampUnitDyadic (x : ℝ) : ℝ :=
  max 1 (min 2 x)

private theorem clampUnitDyadic_mem (x : ℝ) : clampUnitDyadic x ∈ Icc (1 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le one_lt_two.le (min_le_left _ _)⟩

private theorem clampUnitDyadic_eq_self {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    clampUnitDyadic x = x := by
  simp [clampUnitDyadic, min_eq_right hx.2, max_eq_right hx.1]

private theorem monotone_clampUnitDyadic : Monotone clampUnitDyadic :=
  fun _ _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl hxy)

/-- Explicit $m$-th derivative $(-1)^m \left(\prod_{j=0}^{m-1}(r + j)\right) u^{-(r+m)}$ of
$u \mapsto u^{-r}$ for $u > 0$. -/
private noncomputable def invPowDeriv (r m : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) * (u ^ (r + m))⁻¹

private theorem invPowDeriv_zero (r : ℕ) (u : ℝ) :
    invPowDeriv r 0 u = (u ^ r)⁻¹ := by
  simp [invPowDeriv]

private theorem hasDerivAt_invPowDeriv {r m : ℕ} {u : ℝ} (hu : 0 < u) :
    HasDerivAt (invPowDeriv r m) (invPowDeriv r (m + 1) u) u := by
  have hd : HasDerivAt (fun t : ℝ ↦ (t ^ (r + m))⁻¹)
      (-((r + m : ℕ) : ℝ) * (u ^ (r + m + 1))⁻¹) u := by
    rcases Nat.eq_zero_or_pos (r + m) with h0 | hpos
    · simp only [h0, pow_zero, inv_one, Nat.cast_zero, neg_zero, zero_mul]
      exact hasDerivAt_const u 1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      change r + m = k + 1 at hk
      rw [hk]
      have hp := (hasDerivAt_pow (k + 1) u).inv (pow_ne_zero (k + 1) hu.ne')
      refine hp.congr_deriv ?_
      have hunz : u ≠ 0 := hu.ne'
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp [hunz]
      ring
  unfold invPowDeriv
  refine (hd.const_mul ((-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ))).congr_deriv ?_
  have hadd : r + (m + 1) = r + m + 1 := by omega
  rw [hadd, Finset.prod_range_succ, pow_succ (-1 : ℝ)]
  ring

private theorem continuousOn_invPowDeriv (r m : ℕ) :
    ContinuousOn (invPowDeriv r m) (Icc 1 2) := by
  unfold invPowDeriv
  refine continuousOn_const.mul ?_
  exact (continuousOn_id.pow (r + m)).inv₀ (fun u hu ↦ pow_ne_zero _ (by simp; linarith [hu.1]))

private theorem prod_rising_le_pow {r m q : ℕ} (hr : 1 ≤ r) (hm : m ≤ q + 1) :
    (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) ≤
      ((q + 1 : ℕ) : ℝ) ^ (q + 1) * (r : ℝ) ^ (q + 1) := by
  have h1 : (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) ≤
      (((q + 1 : ℕ) : ℝ) * (r : ℝ)) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hk : k ≤ q + 1 := Nat.le_of_succ_le hm
      have hstep : ((r + k : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (r : ℝ) := by
        exact_mod_cast (show r + k ≤ (q + 1) * r by nlinarith)
      exact mul_le_mul (ih hk) hstep (Nat.cast_nonneg _) (by positivity)
  have hbase : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (r : ℝ) := by
    exact_mod_cast (show 1 ≤ (q + 1) * r by nlinarith)
  exact (h1.trans (pow_le_pow_right₀ hbase hm)).trans_eq (mul_pow _ _ _)

/-- Weak-BV integration by parts on $[1, 2]$: if $U(u) = \int_1^u K'(s)\,ds$ with
$K' \in BV([1, 2])$ and $U(2) = 0$, then
$\int_1^2 U(u) \Psi'(u)\,du = -\int_1^2 K'(u) \Psi(u)\,du$ for every $C^1$ function $\Psi$ on
$[1, 2]$. -/
private theorem integral_bv_primitive_mul_deriv {K' Ψ Ψ' : ℝ → ℝ}
    (hbv : BoundedVariationOn K' (Icc 1 2))
    (hzero2 : ∫ s in (1 : ℝ)..2, K' s = 0)
    (hΨ : ∀ u ∈ Icc (1 : ℝ) 2, HasDerivWithinAt Ψ (Ψ' u) (Icc 1 2) u)
    (hΨ'_cont : ContinuousOn Ψ' (Icc 1 2)) :
    (∫ u in (1 : ℝ)..2, (∫ s in (1 : ℝ)..u, K' s) * Ψ' u) =
      -∫ u in (1 : ℝ)..2, K' u * Ψ u := by
  let K'_ext := fun x ↦ K' (clampUnitDyadic x)
  have hbv_univ : BoundedVariationOn K'_ext univ :=
    ne_top_of_le_ne_top hbv
      (eVariationOn.comp_le_of_monotoneOn K' clampUnitDyadic
        (fun _ _ _ _ hxy ↦ monotone_clampUnitDyadic hxy) (fun x _ ↦ clampUnitDyadic_mem x))
  have hK'_int : ∀ a b : ℝ, IntervalIntegrable K'_ext volume a b :=
    fun a b ↦ hbv_univ.intervalIntegrable (subset_univ _)
  let U := fun u ↦ ∫ s in (1 : ℝ)..u, K'_ext s
  have hU_eq : ∀ u ∈ Icc (1 : ℝ) 2, U u = ∫ s in (1 : ℝ)..u, K' s := by
    intro u hu
    refine intervalIntegral.integral_congr (fun s hs ↦ ?_)
    rw [uIcc_of_le hu.1] at hs
    exact congrArg K' (clampUnitDyadic_eq_self ⟨hs.1, hs.2.trans hu.2⟩)
  have hU_cont : ContinuousOn U (uIcc 1 2) :=
    (intervalIntegral.continuous_primitive hK'_int 1).continuousOn
  have hΨ_cont : ContinuousOn Ψ (uIcc 1 2) := by
    rw [uIcc_of_le one_lt_two.le]
    exact fun u hu ↦ (hΨ u hu).continuousWithinAt
  have hU_right : ∀ u ∈ Ioo (min (1 : ℝ) 2) (max 1 2),
      HasDerivWithinAt U (Function.rightLim K'_ext u) (Ioi u) u := by
    intro u _
    have hlim : Tendsto K'_ext (𝓝[>] u) (𝓝 (Function.rightLim K'_ext u)) :=
      hbv_univ.tendsto_rightLim u
    have hmeas : StronglyMeasurableAtFilter K'_ext (𝓝[>] u) volume :=
      hbv_univ.stronglyMeasurable.stronglyMeasurableAtFilter
    have hd : HasDerivWithinAt U (Function.rightLim K'_ext u) (Ici u) u :=
      intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right (hK'_int 1 u) hmeas
        (hlim.mono_left inf_le_left)
    exact hd.mono Ioi_subset_Ici_self
  have hΨ_right : ∀ u ∈ Ioo (min (1 : ℝ) 2) (max 1 2),
      HasDerivWithinAt Ψ (Ψ' u) (Ioi u) u := by
    rw [min_eq_left one_lt_two.le, max_eq_right one_lt_two.le]
    intro u hu
    exact ((hΨ u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt
  have hae_eq : Function.rightLim K'_ext =ᵐ[volume] K'_ext := by
    have hcnt : {x : ℝ | ¬ ContinuousAt K'_ext x}.Countable :=
      hbv_univ.countable_not_continuousAt
    filter_upwards [hcnt.ae_notMem volume] with x hx
    push Not at hx
    have h1 : Tendsto K'_ext (𝓝[>] x) (𝓝 (Function.rightLim K'_ext x)) :=
      hbv_univ.tendsto_rightLim x
    have h2 : Tendsto K'_ext (𝓝[>] x) (𝓝 (K'_ext x)) :=
      hx.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 h2
  have hlim_int : IntervalIntegrable (Function.rightLim K'_ext) volume 1 2 :=
    (hK'_int 1 2).congr_ae (ae_restrict_of_ae hae_eq.symm)
  have hΨ'_int : IntervalIntegrable Ψ' volume 1 2 := by
    have hc : ContinuousOn Ψ' (uIcc 1 2) := by rwa [uIcc_of_le one_lt_two.le]
    exact hc.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hU_cont hΨ_cont hU_right hΨ_right hlim_int hΨ'_int
  have hU1 : U 1 = 0 := by simp [U]
  have hU2 : U 2 = 0 := by rw [hU_eq 2 (right_mem_Icc.mpr one_lt_two.le), hzero2]
  have hlhs : (∫ u in (1 : ℝ)..2, U u * Ψ' u) =
      ∫ u in (1 : ℝ)..2, (∫ s in (1 : ℝ)..u, K' s) * Ψ' u := by
    refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
    rw [uIcc_of_le one_lt_two.le] at hu
    rw [hU_eq u hu]
  have hrhs : (∫ u in (1 : ℝ)..2, Function.rightLim K'_ext u * Ψ u) =
      ∫ u in (1 : ℝ)..2, K' u * Ψ u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_eq] with u hu hu_mem
    rw [uIoc_of_le one_lt_two.le] at hu_mem
    have hu_icc : u ∈ Icc (1 : ℝ) 2 := Ioc_subset_Icc_self hu_mem
    have hext : K'_ext u = K' u := congrArg K' (clampUnitDyadic_eq_self hu_icc)
    rw [hu, hext]
  rw [hlhs, hU1, hU2, zero_mul, zero_mul, sub_self, zero_sub, hrhs] at hibp
  exact hibp

/-- Intermediate Leibniz sum $\sum_{m=0}^k \binom{k}{m} K^{(k-m)}(u) (u^{-r})^{(m)}$ ($k \le q$). -/
private noncomputable def leibnizStage (K : ℝ → ℝ) (r k : ℕ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1),
    (k.choose m : ℝ) * iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r m u

/-- Top $(q+1)$-st Leibniz sum replacing $K^{(q+1)}$ by the weak $BV([1, 2])$ derivative $K'$. -/
private noncomputable def leibnizTopBV (K K' : ℝ → ℝ) (q r : ℕ) (u : ℝ) : ℝ :=
  K' u * invPowDeriv r 0 u +
    ∑ m ∈ Finset.Icc 1 (q + 1),
      ((q + 1).choose m : ℝ) * iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * invPowDeriv r m u

private theorem hasDerivWithinAt_leibnizStage {q : ℕ} {K : ℝ → ℝ}
    (hKq : ContDiffOn ℝ q K (Icc 1 2)) {r k : ℕ} (hk : k < q)
    {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) :
    HasDerivWithinAt (leibnizStage K r k) (leibnizStage K r (k + 1) u) (Icc 1 2) u := by
  have hu_pos : 0 < u := by linarith [hu.1]
  have hu_uniq : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc one_lt_two
  rcases (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu_uniq).mp hKq with
    ⟨_, hdiff_lt⟩
  have hterm : ∀ m ∈ Finset.range (k + 1),
      HasDerivWithinAt
        (fun x ↦ (k.choose m : ℝ) * iteratedDerivWithin (k - m) K (Icc 1 2) x * invPowDeriv r m x)
        ((k.choose m : ℝ) *
          (iteratedDerivWithin (k - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
            iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u))
        (Icc 1 2) u := by
    intro m hm
    have hm_le : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hkm_lt : k - m < q := by omega
    have hdK : HasDerivWithinAt (iteratedDerivWithin (k - m) K (Icc 1 2))
        (iteratedDerivWithin (k - m + 1) K (Icc 1 2) u) (Icc 1 2) u := by
      rw [iteratedDerivWithin_succ]
      exact (hdiff_lt (k - m) hkm_lt u hu).hasDerivWithinAt
    have hdP : HasDerivWithinAt (invPowDeriv r m) (invPowDeriv r (m + 1) u) (Icc 1 2) u :=
      (hasDerivAt_invPowDeriv hu_pos).hasDerivWithinAt
    refine ((hdK.const_mul (k.choose m : ℝ)).mul hdP).congr_deriv ?_
    ring
  have hsum := HasDerivWithinAt.sum hterm
  have hfn : (∑ m ∈ Finset.range (k + 1), fun x ↦
      (k.choose m : ℝ) * iteratedDerivWithin (k - m) K (Icc 1 2) x * invPowDeriv r m x) =
      leibnizStage K r k := by
    ext x; simp [leibnizStage]
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  simp only [mul_add, Finset.sum_add_distrib]
  have hsplit1 : ∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * (iteratedDerivWithin (k - m + 1) K (Icc 1 2) u * invPowDeriv r m u) =
      iteratedDerivWithin (k + 1) K (Icc 1 2) u * invPowDeriv r 0 u +
        ∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℝ) *
            (iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    have hm_lt : m < k := Finset.mem_range.mp hm
    have hsub : k - (m + 1) + 1 = k - m := by omega
    rw [hsub]
  have hsplit2 : ∑ m ∈ Finset.range (k + 1),
      (k.choose m : ℝ) * (iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u) =
      (∑ m ∈ Finset.range k,
        (k.choose m : ℝ) *
          (iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)) +
        iteratedDerivWithin 0 K (Icc 1 2) u * invPowDeriv r (k + 1) u := by
    rw [Finset.sum_range_succ]
    simp [Nat.choose_self]
  rw [hsplit1, hsplit2]
  unfold leibnizStage
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
    tsub_self]
  have hmid : (∑ m ∈ Finset.range k,
        (k.choose (m + 1) : ℝ) *
          (iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)) +
      (∑ m ∈ Finset.range k,
        (k.choose m : ℝ) *
          (iteratedDerivWithin (k - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)) =
      ∑ m ∈ Finset.range k,
        ((k + 1).choose (m + 1) : ℝ) *
          iteratedDerivWithin (k + 1 - (m + 1)) K (Icc 1 2) u * invPowDeriv r (m + 1) u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
    ring
  linarith [hmid]

/-- Bounded-variation partition bound on $[\delta, 2\delta]$ ($\delta > 0$) for a continuous
$1$-periodic mean-zero function $H$:
$\left|\int_\delta^{2\delta} g(t / \delta) H(t)\,dt\right| \le
(2 \|g\|_{L^\infty([1, 2])} + V_1^2(g)) \|H\|_\infty$. -/
private theorem abs_integral_bv_oscillatory_le {g H : ℝ → ℝ} {δ B_g : ℝ}
    (hδ0 : 0 < δ)
    (hbv : BoundedVariationOn g (Icc 1 2))
    (hBg0 : 0 ≤ B_g)
    (hBg : ∀ u ∈ Icc (1 : ℝ) 2, |g u| ≤ B_g)
    (hH_cont : Continuous H)
    (hH_per : Periodic H 1)
    (hH_mean : unitPeriodMean H = 0) :
    |∫ t in δ..(2 * δ), g (t / δ) * H t| ≤
      (2 * B_g + (eVariationOn g (Icc 1 2)).toReal) * supNormR H := by
  have hMH0 : 0 ≤ supNormR H := supNormR_nonneg_of_periodic hH_cont hH_per
  rcases le_or_gt δ 1 with hδ_le | hδ
  · have hb : ∀ t ∈ uIoc δ (2 * δ), ‖g (t / δ) * H t‖ ≤ B_g * supNormR H := by
      rw [uIoc_of_le (by linarith)]
      intro t ht
      have ht_div : t / δ ∈ Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hδ0).mpr ht.1.le, (div_le_iff₀ hδ0).mpr ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBg _ ht_div) (abs_le_supNormR_of_periodic hH_cont hH_per t)
        (abs_nonneg _) hBg0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have hsub : 2 * δ - δ = δ := by ring
    rw [Real.norm_eq_abs, hsub, abs_of_pos hδ0] at hle
    have h1 : B_g * supNormR H * δ ≤ B_g * supNormR H * 1 :=
      mul_le_mul_of_nonneg_left hδ_le (mul_nonneg hBg0 hMH0)
    have h2 : 0 ≤ (eVariationOn g (Icc 1 2)).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hg_int_sub : ∀ c d : ℝ, δ ≤ c → c ≤ d → d ≤ 2 * δ →
      IntervalIntegrable (fun t ↦ g (t / δ) * H t) volume c d := by
    intro c d hδc hcd hd2δ
    have hmaps : MapsTo (fun t ↦ t / δ) (Icc δ (2 * δ)) (Icc 1 2) := by
      intro t ht
      exact ⟨(one_le_div hδ0).mpr ht.1, (div_le_iff₀ hδ0).mpr (by linarith [ht.2])⟩
    have hmono : MonotoneOn (fun t ↦ t / δ) (Icc δ (2 * δ)) :=
      fun x _ y _ hxy ↦ div_le_div_of_nonneg_right hxy hδ0.le
    have hbv_δ : BoundedVariationOn (fun t ↦ g (t / δ)) (Icc δ (2 * δ)) :=
      ne_top_of_le_ne_top hbv (eVariationOn.comp_le_of_monotoneOn g (fun t ↦ t / δ) hmono hmaps)
    have hsub : uIcc c d ⊆ Icc δ (2 * δ) := by
      rw [uIcc_of_le hcd]
      exact Icc_subset_Icc hδc hd2δ
    exact (hbv_δ.intervalIntegrable hsub).mul_continuousOn hH_cont.continuousOn
  let m₁ : ℤ := ⌈δ⌉
  let m₂ : ℤ := ⌊2 * δ⌋
  have hm₁_ge : δ ≤ (m₁ : ℝ) := Int.le_ceil δ
  have hm₁_lt : (m₁ : ℝ) < δ + 1 := Int.ceil_lt_add_one δ
  have hm₂_le : (m₂ : ℝ) ≤ 2 * δ := Int.floor_le (2 * δ)
  have hm₂_gt : 2 * δ - 1 < (m₂ : ℝ) := Int.sub_one_lt_floor (2 * δ)
  have hm₁_le_m₂ : m₁ ≤ m₂ := Int.le_floor.mpr (by linarith)
  let N : ℕ := (m₂ - m₁).toNat
  have hm₂_eq : (m₂ : ℝ) = (m₁ : ℝ) + (N : ℝ) := by
    have hN : (N : ℤ) = m₂ - m₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hm₁_le_m₂)
    have hcast : (N : ℝ) = (m₂ : ℝ) - (m₁ : ℝ) := by
      have hc := congrArg (Int.cast (R := ℝ)) hN
      simpa using hc
    linarith
  have hm₁_le_m₂_real : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₁_le_m₂
  have hsplit_all : (∫ t in δ..(2 * δ), g (t / δ) * H t) =
      (∫ t in δ..(m₁ : ℝ), g (t / δ) * H t) +
        (∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t) +
        (∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub δ m₁ le_rfl hm₁_ge (hm₁_le_m₂_real.trans hm₂_le))
      (hg_int_sub m₁ m₂ hm₁_ge hm₁_le_m₂_real hm₂_le)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_int_sub δ m₂ le_rfl (hm₁_ge.trans hm₁_le_m₂_real) hm₂_le)
      (hg_int_sub m₂ (2 * δ) (hm₁_ge.trans hm₁_le_m₂_real) hm₂_le le_rfl)
    linarith
  have hpiece1 : |∫ t in δ..(m₁ : ℝ), g (t / δ) * H t| ≤ B_g * supNormR H := by
    have hb : ∀ t ∈ uIoc δ (m₁ : ℝ), ‖g (t / δ) * H t‖ ≤ B_g * supNormR H := by
      rw [uIoc_of_le hm₁_ge]
      intro t ht
      have ht_div : t / δ ∈ Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hδ0).mpr ht.1.le,
          (div_le_iff₀ hδ0).mpr (ht.2.trans (hm₁_le_m₂_real.trans hm₂_le))⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBg _ ht_div) (abs_le_supNormR_of_periodic hH_cont hH_per t)
        (abs_nonneg _) hBg0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm₁_ge)] at hle
    have hlen : (m₁ : ℝ) - δ ≤ 1 := by linarith
    calc |∫ t in δ..(m₁ : ℝ), g (t / δ) * H t|
        ≤ B_g * supNormR H * ((m₁ : ℝ) - δ) := hle
      _ ≤ B_g * supNormR H * 1 := mul_le_mul_of_nonneg_left hlen (mul_nonneg hBg0 hMH0)
      _ = B_g * supNormR H := mul_one _
  have hpiece3 : |∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t| ≤ B_g * supNormR H := by
    have hb : ∀ t ∈ uIoc (m₂ : ℝ) (2 * δ), ‖g (t / δ) * H t‖ ≤ B_g * supNormR H := by
      rw [uIoc_of_le hm₂_le]
      intro t ht
      have ht_div : t / δ ∈ Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hδ0).mpr ((hm₁_ge.trans hm₁_le_m₂_real).trans ht.1.le),
          (div_le_iff₀ hδ0).mpr ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hBg _ ht_div) (abs_le_supNormR_of_periodic hH_cont hH_per t)
        (abs_nonneg _) hBg0
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm₂_le)] at hle
    have hlen : 2 * δ - (m₂ : ℝ) ≤ 1 := by linarith
    calc |∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t|
        ≤ B_g * supNormR H * (2 * δ - (m₂ : ℝ)) := hle
      _ ≤ B_g * supNormR H * 1 := mul_le_mul_of_nonneg_left hlen (mul_nonneg hBg0 hMH0)
      _ = B_g * supNormR H := mul_one _
  have hpiece2 : |∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t| ≤
      (eVariationOn g (Icc 1 2)).toReal * supNormR H := by
    rw [hm₂_eq]
    have hdecomp : ∀ n : ℕ, n ≤ N →
        (∫ t in (m₁ : ℝ)..((m₁ : ℝ) + (n : ℝ)), g (t / δ) * H t) =
          ∑ j ∈ Finset.range n,
            ∫ t in ((m₁ : ℝ) + (j : ℝ))..((m₁ : ℝ) + ((j + 1 : ℕ) : ℝ)), g (t / δ) * H t := by
      intro n hn
      induction n with
      | zero => simp
      | succ k ih =>
        have hk_le : k ≤ N := Nat.le_of_succ_le hn
        rw [Finset.sum_range_succ, ← ih hk_le]
        have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
        have hk1_real : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hg_int_sub m₁ ((m₁ : ℝ) + (k : ℝ)) hm₁_ge (by linarith [Nat.cast_nonneg (α := ℝ) k])
            (by linarith))
          (hg_int_sub ((m₁ : ℝ) + (k : ℝ)) ((m₁ : ℝ) + ((k + 1 : ℕ) : ℝ))
            (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; linarith)
            (by linarith))).symm
    rw [hdecomp N le_rfl]
    let node : ℕ → ℝ := fun j ↦ ((m₁ : ℝ) + (j : ℝ)) / δ
    have hnode_mono : Monotone node := by
      intro i j hij
      have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (by linarith) hδ0.le
    have hnode_sub : ∀ j ≤ N, node j ∈ Icc (1 : ℝ) 2 := by
      intro j hj
      have hj' : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
      exact ⟨(one_le_div hδ0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]),
        (div_le_iff₀ hδ0).mpr (by linarith)⟩
    have hterm_bound : ∀ j ∈ Finset.range N,
        |∫ t in ((m₁ : ℝ) + (j : ℝ))..((m₁ : ℝ) + ((j + 1 : ℕ) : ℝ)), g (t / δ) * H t| ≤
          (eVariationOn g (Icc (node j) (node (j + 1)))).toReal * supNormR H := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      set a_j := (m₁ : ℝ) + (j : ℝ)
      have ha_j1 : (m₁ : ℝ) + ((j + 1 : ℕ) : ℝ) = a_j + 1 := by simp [a_j]; ring
      rw [ha_j1]
      have hH_zero : ∫ t in a_j..(a_j + 1), H t = 0 := by
        rw [hH_per.intervalIntegral_add_eq a_j 0, zero_add, ← unitPeriodMean_def, hH_mean]
      have hsub_int : (∫ t in a_j..(a_j + 1), g (t / δ) * H t) =
          ∫ t in a_j..(a_j + 1), (g (t / δ) - g (node j)) * H t := by
        have hint1 : IntervalIntegrable (fun t ↦ g (t / δ) * H t) volume a_j (a_j + 1) := by
          have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj_lt
          have h1 : a_j + 1 = (m₁ : ℝ) + ((j + 1 : ℕ) : ℝ) := by simp [a_j]; ring
          exact hg_int_sub a_j (a_j + 1) (by simp [a_j]; linarith [Nat.cast_nonneg (α := ℝ) j])
            (by linarith) (by linarith)
        have hint2 : IntervalIntegrable (fun t ↦ g (node j) * H t) volume a_j (a_j + 1) :=
          (hH_cont.intervalIntegrable a_j (a_j + 1)).const_mul (g (node j))
        have hdiff_eq : (fun t ↦ (g (t / δ) - g (node j)) * H t) =
            fun t ↦ g (t / δ) * H t - g (node j) * H t := by ext t; ring
        rw [hdiff_eq, intervalIntegral.integral_sub hint1 hint2,
          intervalIntegral.integral_const_mul, hH_zero, mul_zero, sub_zero]
      rw [hsub_int]
      have hsub_j : Icc (node j) (node (j + 1)) ⊆ Icc 1 2 :=
        Icc_subset_Icc (hnode_sub j hj_lt.le).1 (hnode_sub (j + 1) hj_lt).2
      have hfin_j : eVariationOn g (Icc (node j) (node (j + 1))) ≠ ⊤ :=
        ne_top_of_le_ne_top hbv (eVariationOn.mono g hsub_j)
      have hb : ∀ t ∈ uIoc a_j (a_j + 1),
          ‖(g (t / δ) - g (node j)) * H t‖ ≤
            (eVariationOn g (Icc (node j) (node (j + 1)))).toReal * supNormR H := by
        rw [uIoc_of_le (by linarith)]
        intro t ht
        have ht_mem : t / δ ∈ Icc (node j) (node (j + 1)) := by
          refine ⟨div_le_div_of_nonneg_right ht.1.le hδ0.le, ?_⟩
          have hnode1 : node (j + 1) = (a_j + 1) / δ := by simp [node, a_j]; ring
          rw [hnode1]
          exact div_le_div_of_nonneg_right ht.2 hδ0.le
        have hj_mem : node j ∈ Icc (node j) (node (j + 1)) :=
          left_mem_Icc.mpr (hnode_mono (Nat.le_succ j))
        have hedist := eVariationOn.edist_le g ht_mem hj_mem
        have hdist : |g (t / δ) - g (node j)| ≤
            (eVariationOn g (Icc (node j) (node (j + 1)))).toReal := by
          rw [← Real.dist_eq, dist_edist]
          exact ENNReal.toReal_mono hfin_j hedist
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hdist (abs_le_supNormR_of_periodic hH_cont hH_per t)
          (abs_nonneg _) ENNReal.toReal_nonneg
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
      simpa [Real.norm_eq_abs] using hle
    calc |∑ j ∈ Finset.range N,
            ∫ t in ((m₁ : ℝ) + (j : ℝ))..((m₁ : ℝ) + ((j + 1 : ℕ) : ℝ)), g (t / δ) * H t|
        ≤ ∑ j ∈ Finset.range N,
            |∫ t in ((m₁ : ℝ) + (j : ℝ))..((m₁ : ℝ) + ((j + 1 : ℕ) : ℝ)), g (t / δ) * H t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range N,
            (eVariationOn g (Icc (node j) (node (j + 1)))).toReal * supNormR H :=
          Finset.sum_le_sum hterm_bound
      _ = (∑ j ∈ Finset.range N,
            (eVariationOn g (Icc (node j) (node (j + 1)))).toReal) * supNormR H := by
          rw [← Finset.sum_mul]
      _ ≤ (eVariationOn g (Icc 1 2)).toReal * supNormR H := by
          refine mul_le_mul_of_nonneg_right ?_ hMH0
          have hne_top : ∀ j ∈ Finset.range N,
              eVariationOn g (Icc (node j) (node (j + 1))) ≠ ⊤ := by
            intro j hj
            have hj_lt : j < N := Finset.mem_range.mp hj
            exact ne_top_of_le_ne_top hbv
              (eVariationOn.mono g (Icc_subset_Icc (hnode_sub j hj_lt.le).1
                (hnode_sub (j + 1) hj_lt).2))
          rw [← ENNReal.toReal_sum hne_top, eVariationOn.sum' g hnode_mono]
          exact ENNReal.toReal_mono hbv
            (eVariationOn.mono g (Icc_subset_Icc (hnode_sub 0 (Nat.zero_le N)).1
              (hnode_sub N le_rfl).2))
  rw [hsplit_all]
  have htri : |(∫ t in δ..(m₁ : ℝ), g (t / δ) * H t) +
        (∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t) +
        (∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t)| ≤
      |∫ t in δ..(m₁ : ℝ), g (t / δ) * H t| +
        |∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t| +
        |∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t| := by
    have ht1 := abs_add_le ((∫ t in δ..(m₁ : ℝ), g (t / δ) * H t) +
      (∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t))
      (∫ t in (m₂ : ℝ)..(2 * δ), g (t / δ) * H t)
    have ht2 := abs_add_le (∫ t in δ..(m₁ : ℝ), g (t / δ) * H t)
      (∫ t in (m₁ : ℝ)..(m₂ : ℝ), g (t / δ) * H t)
    linarith
  linarith [htri, hpiece1, hpiece2, hpiece3]

private theorem continuousOn_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | insert a s' ha ih =>
    have h1 : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s')
    have h2 : ContinuousOn (fun x ↦ ∑ i ∈ s', f i x) t :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s', f i x) =
        fun x ↦ f a x + ∑ i ∈ s', f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem boundedVariationOn_primitive_of_bv {K' F : ℝ → ℝ}
    (hbv : BoundedVariationOn K' (Icc 1 2))
    (hF : ∀ x ∈ Icc (1 : ℝ) 2, F x = ∫ s in (1 : ℝ)..x, K' s) :
    BoundedVariationOn F (Icc 1 2) := by
  let B₀ : ℝ := |K' 1| + (eVariationOn K' (Icc 1 2)).toReal
  have hB₀ : 0 ≤ B₀ := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hsup : ∀ s ∈ Icc (1 : ℝ) 2, |K' s| ≤ B₀ := by
    intro s hs
    have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := left_mem_Icc.mpr one_lt_two.le
    have hd : |K' s - K' 1| ≤ (eVariationOn K' (Icc 1 2)).toReal := by
      rw [← Real.dist_eq, dist_edist]
      exact ENNReal.toReal_mono hbv (eVariationOn.edist_le K' hs h1)
    calc |K' s| = |(K' s - K' 1) + K' 1| := by ring_nf
      _ ≤ |K' s - K' 1| + |K' 1| := abs_add_le _ _
      _ ≤ B₀ := by dsimp only [B₀]; linarith
  have hint : ∀ c d : ℝ, 1 ≤ c → c ≤ d → d ≤ 2 → IntervalIntegrable K' volume c d :=
    fun c d h1c hcd hd2 ↦
      hbv.intervalIntegrable (by rw [uIcc_of_le hcd]; exact Icc_subset_Icc h1c hd2)
  have hev : eVariationOn F (Icc 1 2) ≤ ENNReal.ofReal B₀ := by
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    have hstep : ∀ i < n, edist (F (u (i + 1))) (F (u i)) ≤
        ENNReal.ofReal (B₀ * (u (i + 1) - u i)) := by
      intro i _
      have hi0 := hu_mem i
      have hi1 := hu_mem (i + 1)
      have hle_u : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      rw [edist_dist, Real.dist_eq, hF _ hi1, hF _ hi0]
      have hsub := intervalIntegral.integral_interval_sub_left
        (hint 1 (u (i + 1)) le_rfl hi1.1 hi1.2) (hint 1 (u i) le_rfl hi0.1 hi0.2)
      rw [hsub]
      have hb : ∀ s ∈ uIoc (u i) (u (i + 1)), ‖K' s‖ ≤ B₀ := by
        rw [uIoc_of_le hle_u]
        intro s hs
        rw [Real.norm_eq_abs]
        exact hsup s ⟨hi0.1.trans hs.1.le, hs.2.trans hi1.2⟩
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_u)] at hle_int
      exact ENNReal.ofReal_le_ofReal hle_int
    have hsum_tel : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, B₀ * (u (i + 1) - u i) = B₀ * (u m - u 0) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    calc ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (B₀ * (u (i + 1) - u i)) :=
          Finset.sum_le_sum (fun i hi ↦ hstep i (Finset.mem_range.mp hi))
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, B₀ * (u (i + 1) - u i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
            mul_nonneg hB₀ (sub_nonneg.mpr (hu_mono (Nat.le_succ i))))]
      _ = ENNReal.ofReal (B₀ * (u n - u 0)) := by rw [hsum_tel n]
      _ ≤ ENNReal.ofReal B₀ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hlen : u n - u 0 ≤ 1 := by linarith [(hu_mem n).2, (hu_mem 0).1]
          calc B₀ * (u n - u 0) ≤ B₀ * 1 := mul_le_mul_of_nonneg_left hlen hB₀
            _ = B₀ := mul_one B₀
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hev

/-- $(q+1)$-fold integration-by-parts identity on $[1, 2]$ against the iterated zero-mean
primitives of $F_0$. -/
private theorem integral_kernel_inv_pow_ibp {q r : ℕ} {K K' F₀ : ℝ → ℝ} {δ : ℝ}
    (hKq : ContDiffOn ℝ q K (Icc 1 2))
    (hzero : ∀ l ≤ q, iteratedDerivWithin l K (Icc 1 2) 1 = 0 ∧
      iteratedDerivWithin l K (Icc 1 2) 2 = 0)
    (hK'bv : BoundedVariationOn K' (Icc 1 2))
    (hK'int : ∀ x ∈ Icc (1 : ℝ) 2, iteratedDerivWithin q K (Icc 1 2) x = ∫ s in (1 : ℝ)..x, K' s)
    (hδ0 : 0 < δ) (hF₀_cont : Continuous F₀) :
    (∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) =
      (-1 : ℝ) ^ (q + 1) * (δ ^ (q + 1))⁻¹ *
        ∫ u in (1 : ℝ)..2, leibnizTopBV K K' q r u * zeroMeanPrimitive F₀ (q + 1) (u * δ) := by
  have hu_uniq : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc one_lt_two
  rcases (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hu_uniq).mp hKq with
    ⟨hKq_cont_deriv, hKq_diff_deriv⟩
  let Φ : ℕ → ℝ → ℝ := fun k u ↦
    (δ ^ (q + 1 - k))⁻¹ * zeroMeanPrimitive F₀ (q + 1 - k) (u * δ)
  have hΦ_deriv : ∀ k ≤ q, ∀ u : ℝ, HasDerivAt (Φ k) (Φ (k + 1) u) u := by
    intro k hk u
    have hsub_k : q + 1 - k = (q + 1 - (k + 1)) + 1 := by omega
    have hd1 : HasDerivAt (fun y ↦ zeroMeanPrimitive F₀ (q + 1 - k) (y * δ))
        (zeroMeanPrimitive F₀ (q + 1 - (k + 1)) (u * δ) * δ) u := by
      have hd_prim : HasDerivAt (zeroMeanPrimitive F₀ (q + 1 - k))
          (zeroMeanPrimitive F₀ (q + 1 - (k + 1)) (u * δ)) (u * δ) := by
        rw [hsub_k]
        exact hasDerivAt_zeroMeanPrimitive_succ hF₀_cont (q + 1 - (k + 1)) (u * δ)
      have hcomp : HasDerivAt (zeroMeanPrimitive F₀ (q + 1 - k) ∘ fun y ↦ y * δ)
          (zeroMeanPrimitive F₀ (q + 1 - (k + 1)) (u * δ) * (1 * δ)) u :=
        HasDerivAt.comp u hd_prim ((hasDerivAt_id u).mul_const δ)
      exact hcomp.congr_deriv (by ring)
    refine (hd1.const_mul (δ ^ (q + 1 - k))⁻¹).congr_deriv ?_
    simp only [Φ]
    rw [hsub_k, pow_succ, mul_inv]
    field_simp [hδ0.ne']
  have hΦ_cont : ∀ k ≤ q + 1, Continuous (Φ k) := by
    intro k _
    exact continuous_const.mul
      ((continuous_zeroMeanPrimitive hF₀_cont (q + 1 - k)).comp
        (continuous_id.mul continuous_const))
  have hibp_q : ∀ k ≤ q,
      (∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) =
        (-1 : ℝ) ^ k * ∫ u in (1 : ℝ)..2, leibnizStage K r k u * Φ (q - k + 1) u := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_zero]
      refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
      simp [leibnizStage, invPowDeriv_zero, Φ]
    | succ m ih =>
      have hm_lt : m < q := hk
      have hm_le : m ≤ q := hm_lt.le
      rw [ih hm_le]
      have hqm : q - m + 1 = (q - (m + 1) + 1) + 1 := by omega
      have hqm_le : q - (m + 1) + 1 ≤ q := by omega
      have hu_cont_m : ContinuousOn (leibnizStage K r m) (Icc 1 2) := by
        unfold leibnizStage
        refine continuousOn_finsetSum _ (fun j hj ↦ ?_)
        have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact (continuousOn_const.mul (hKq_cont_deriv (m - j) (by omega))).mul
          (continuousOn_invPowDeriv r j)
      have hu_deriv : ∀ u ∈ Ioo (1 : ℝ) 2,
          HasDerivAt (leibnizStage K r m) (leibnizStage K r (m + 1) u) u :=
        fun u hu ↦ (hasDerivWithinAt_leibnizStage hKq hm_lt
          (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have hv_deriv : ∀ u ∈ Ioo (1 : ℝ) 2,
          HasDerivAt (Φ (q - (m + 1) + 1)) (Φ (q - m + 1) u) u := by
        intro u _
        rw [hqm]
        exact hΦ_deriv (q - (m + 1) + 1) hqm_le u
      have hu'_cont : ContinuousOn (leibnizStage K r (m + 1)) (uIcc 1 2) := by
        rw [uIcc_of_le one_lt_two.le]
        unfold leibnizStage
        refine continuousOn_finsetSum _ (fun j hj ↦ ?_)
        have hj_le : j ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact (continuousOn_const.mul (hKq_cont_deriv (m + 1 - j) (by omega))).mul
          (continuousOn_invPowDeriv r j)
      have hv'_cont : ContinuousOn (Φ (q - m + 1)) (uIcc 1 2) :=
        (hΦ_cont (q - m + 1) (by omega)).continuousOn
      have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (by rw [uIcc_of_le one_lt_two.le]; exact hu_cont_m)
        (hΦ_cont (q - (m + 1) + 1) (by omega)).continuousOn
        (by rw [min_eq_left one_lt_two.le, max_eq_right one_lt_two.le]; exact hu_deriv)
        (by rw [min_eq_left one_lt_two.le, max_eq_right one_lt_two.le]; exact hv_deriv)
        hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
      have hW1 : leibnizStage K r m 1 = 0 := by
        unfold leibnizStage
        refine Finset.sum_eq_zero (fun j _ ↦ ?_)
        rw [(hzero (m - j) (by omega)).1, mul_zero, zero_mul]
      have hW2 : leibnizStage K r m 2 = 0 := by
        unfold leibnizStage
        refine Finset.sum_eq_zero (fun j _ ↦ ?_)
        rw [(hzero (m - j) (by omega)).2, mul_zero, zero_mul]
      rw [hW1, hW2, zero_mul, zero_mul, sub_self, zero_sub] at hstep
      rw [hstep, pow_succ]
      ring
  have hibp_final : (∫ u in (1 : ℝ)..2, leibnizStage K r q u * Φ 1 u) =
      -∫ u in (1 : ℝ)..2, leibnizTopBV K K' q r u * Φ 0 u := by
    have hsplit_stage : ∀ u ∈ uIcc (1 : ℝ) 2,
        leibnizStage K r q u * Φ 1 u =
          (∫ s in (1 : ℝ)..u, K' s) * (invPowDeriv r 0 u * Φ 1 u) +
            (∑ m ∈ Finset.Icc 1 q,
              (q.choose m : ℝ) * iteratedDerivWithin (q - m) K (Icc 1 2) u *
                invPowDeriv r m u) * Φ 1 u := by
      intro u hu
      rw [uIcc_of_le one_lt_two.le] at hu
      unfold leibnizStage
      have hrange : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        hK'int u hu, add_mul, mul_assoc]
    rw [intervalIntegral.integral_congr hsplit_stage]
    have hU_cont : ContinuousOn (fun u ↦ ∫ s in (1 : ℝ)..u, K' s) (Icc 1 2) := by
      have heq : EqOn (iteratedDerivWithin q K (Icc 1 2))
          (fun u ↦ ∫ s in (1 : ℝ)..u, K' s) (Icc 1 2) := fun u hu ↦ hK'int u hu
      exact (hKq_cont_deriv q le_rfl).congr (fun u hu ↦ (heq hu).symm)
    have hc_m0 : ContinuousOn (fun u ↦ (∫ s in (1 : ℝ)..u, K' s) *
        (invPowDeriv r 0 u * Φ 1 u)) (uIcc 1 2) := by
      rw [uIcc_of_le one_lt_two.le]
      exact hU_cont.mul ((continuousOn_invPowDeriv r 0).mul (hΦ_cont 1 (by omega)).continuousOn)
    let R_rest := fun u ↦ ∑ m ∈ Finset.Icc 1 q,
      (q.choose m : ℝ) * iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r m u
    let R_rest' := fun u ↦ ∑ m ∈ Finset.Icc 1 q,
      (q.choose m : ℝ) *
        (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
          iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)
    have hR_deriv : ∀ u ∈ Icc (1 : ℝ) 2, HasDerivWithinAt R_rest (R_rest' u) (Icc 1 2) u := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      have hterm : ∀ m ∈ Finset.Icc 1 q,
          HasDerivWithinAt
            (fun x ↦ (q.choose m : ℝ) * iteratedDerivWithin (q - m) K (Icc 1 2) x *
              invPowDeriv r m x)
            ((q.choose m : ℝ) *
              (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
                iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u))
            (Icc 1 2) u := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2 : m ≤ q := (Finset.mem_Icc.mp hm).2
        have hdK : HasDerivWithinAt (iteratedDerivWithin (q - m) K (Icc 1 2))
            (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u) (Icc 1 2) u := by
          rw [iteratedDerivWithin_succ]
          exact (hKq_diff_deriv (q - m) (by omega) u hu).hasDerivWithinAt
        have hdP : HasDerivWithinAt (invPowDeriv r m) (invPowDeriv r (m + 1) u) (Icc 1 2) u :=
          (hasDerivAt_invPowDeriv hu_pos).hasDerivWithinAt
        refine ((hdK.const_mul (q.choose m : ℝ)).mul hdP).congr_deriv ?_
        ring
      have hsum := HasDerivWithinAt.sum hterm
      have hfn : (∑ m ∈ Finset.Icc 1 q, fun x ↦
          (q.choose m : ℝ) * iteratedDerivWithin (q - m) K (Icc 1 2) x * invPowDeriv r m x) =
          R_rest := by
        ext x; simp [R_rest]
      rwa [hfn] at hsum
    have hR_cont : ContinuousOn R_rest (Icc 1 2) :=
      fun u hu ↦ (hR_deriv u hu).continuousWithinAt
    have hR'_cont : ContinuousOn R_rest' (Icc 1 2) := by
      refine continuousOn_finsetSum _ (fun m hm ↦ ?_)
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ q := (Finset.mem_Icc.mp hm).2
      exact continuousOn_const.mul
        (((hKq_cont_deriv (q - m + 1) (by omega)).mul (continuousOn_invPowDeriv r m)).add
        ((hKq_cont_deriv (q - m) (by omega)).mul (continuousOn_invPowDeriv r (m + 1))))
    have hc_rest : ContinuousOn (fun u ↦ R_rest u * Φ 1 u) (uIcc 1 2) := by
      rw [uIcc_of_le one_lt_two.le]
      exact hR_cont.mul (hΦ_cont 1 (by omega)).continuousOn
    rw [intervalIntegral.integral_add (μ := volume) hc_m0.intervalIntegrable
      hc_rest.intervalIntegrable]
    let Ψ := fun u ↦ invPowDeriv r 0 u * Φ 0 u
    let Ψ' := fun u ↦ invPowDeriv r 1 u * Φ 0 u + invPowDeriv r 0 u * Φ 1 u
    have hΨ_deriv : ∀ u ∈ Icc (1 : ℝ) 2, HasDerivWithinAt Ψ (Ψ' u) (Icc 1 2) u := by
      intro u hu
      have hu_pos : 0 < u := by linarith [hu.1]
      exact (hasDerivAt_invPowDeriv hu_pos).hasDerivWithinAt.mul
        (hΦ_deriv 0 (Nat.zero_le q) u).hasDerivWithinAt
    have hΨ'_cont : ContinuousOn Ψ' (Icc 1 2) :=
      ((continuousOn_invPowDeriv r 1).mul (hΦ_cont 0 (by omega)).continuousOn).add
        ((continuousOn_invPowDeriv r 0).mul (hΦ_cont 1 (by omega)).continuousOn)
    have hzero2 : ∫ s in (1 : ℝ)..2, K' s = 0 := by
      rw [← hK'int 2 (right_mem_Icc.mpr one_lt_two.le), (hzero q le_rfl).2]
    have hbv_ibp := integral_bv_primitive_mul_deriv hK'bv hzero2 hΨ_deriv hΨ'_cont
    have hm0_split : (∫ u in (1 : ℝ)..2, (∫ s in (1 : ℝ)..u, K' s) *
          (invPowDeriv r 0 u * Φ 1 u)) =
        (∫ u in (1 : ℝ)..2, (∫ s in (1 : ℝ)..u, K' s) * Ψ' u) -
          ∫ u in (1 : ℝ)..2,
            iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u := by
      have hc_a : ContinuousOn (fun u ↦ (∫ s in (1 : ℝ)..u, K' s) * Ψ' u) (uIcc 1 2) := by
        rw [uIcc_of_le one_lt_two.le]; exact hU_cont.mul hΨ'_cont
      have hc_b : ContinuousOn (fun u ↦ (∫ s in (1 : ℝ)..u, K' s) *
          (invPowDeriv r 1 u * Φ 0 u)) (uIcc 1 2) := by
        rw [uIcc_of_le one_lt_two.le]
        exact hU_cont.mul ((continuousOn_invPowDeriv r 1).mul (hΦ_cont 0 (by omega)).continuousOn)
      have heq_sub : (fun u ↦ (∫ s in (1 : ℝ)..u, K' s) * (invPowDeriv r 0 u * Φ 1 u)) =
          fun u ↦ (∫ s in (1 : ℝ)..u, K' s) * Ψ' u -
            (∫ s in (1 : ℝ)..u, K' s) * (invPowDeriv r 1 u * Φ 0 u) := by
        ext u; simp only [Ψ']; ring
      rw [heq_sub, intervalIntegral.integral_sub hc_a.intervalIntegrable hc_b.intervalIntegrable]
      congr 1
      refine intervalIntegral.integral_congr (fun u hu ↦ ?_)
      rw [uIcc_of_le one_lt_two.le] at hu
      rw [← hK'int u hu]; ring
    have hrest_ibp : (∫ u in (1 : ℝ)..2, R_rest u * Φ 1 u) =
        -∫ u in (1 : ℝ)..2, R_rest' u * Φ 0 u := by
      have hu_d : ∀ u ∈ Ioo (1 : ℝ) 2, HasDerivAt R_rest (R_rest' u) u :=
        fun u hu ↦ (hR_deriv u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      have hv_d : ∀ u ∈ Ioo (1 : ℝ) 2, HasDerivAt (Φ 0) (Φ 1 u) u :=
        fun u _ ↦ hΦ_deriv 0 (Nat.zero_le q) u
      have hu'_i : IntervalIntegrable R_rest' volume 1 2 := by
        have hc : ContinuousOn R_rest' (uIcc 1 2) := by rwa [uIcc_of_le one_lt_two.le]
        exact hc.intervalIntegrable
      have hv'_i : IntervalIntegrable (Φ 1) volume 1 2 :=
        (hΦ_cont 1 (by omega)).intervalIntegrable 1 2
      have hst := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (by rw [uIcc_of_le one_lt_two.le]; exact hR_cont)
        (hΦ_cont 0 (by omega)).continuousOn
        (by rw [min_eq_left one_lt_two.le, max_eq_right one_lt_two.le]; exact hu_d)
        (by rw [min_eq_left one_lt_two.le, max_eq_right one_lt_two.le]; exact hv_d)
        hu'_i hv'_i
      have hR1 : R_rest 1 = 0 := Finset.sum_eq_zero (fun m hm ↦ by
        have hm2 : m ≤ q := (Finset.mem_Icc.mp hm).2
        rw [(hzero (q - m) (by omega)).1, mul_zero, zero_mul])
      have hR2 : R_rest 2 = 0 := Finset.sum_eq_zero (fun m hm ↦ by
        have hm2 : m ≤ q := (Finset.mem_Icc.mp hm).2
        rw [(hzero (q - m) (by omega)).2, mul_zero, zero_mul])
      rw [hR1, hR2, zero_mul, zero_mul, sub_self, zero_sub] at hst
      exact hst
    rw [hm0_split, hbv_ibp, hrest_ibp]
    have hint_k' : IntervalIntegrable (fun u ↦ K' u * Ψ u) volume 1 2 :=
      (hK'bv.intervalIntegrable (by rw [uIcc_of_le one_lt_two.le])).mul_continuousOn
        (by rw [uIcc_of_le one_lt_two.le]
            exact (continuousOn_invPowDeriv r 0).mul (hΦ_cont 0 (by omega)).continuousOn)
    have hint_q : IntervalIntegrable
        (fun u ↦ iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u) volume 1 2 := by
      have hc : ContinuousOn
          (fun u ↦ iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u) (uIcc 1 2) := by
        rw [uIcc_of_le one_lt_two.le]
        exact ((hKq_cont_deriv q le_rfl).mul
          (continuousOn_invPowDeriv r 1)).mul (hΦ_cont 0 (by omega)).continuousOn
      exact hc.intervalIntegrable
    have hint_r' : IntervalIntegrable (fun u ↦ R_rest' u * Φ 0 u) volume 1 2 := by
      have hc : ContinuousOn (fun u ↦ R_rest' u * Φ 0 u) (uIcc 1 2) := by
        rw [uIcc_of_le one_lt_two.le]
        exact hR'_cont.mul (hΦ_cont 0 (by omega)).continuousOn
      exact hc.intervalIntegrable
    have hcomb : -(∫ u in (1 : ℝ)..2, K' u * Ψ u) -
          (∫ u in (1 : ℝ)..2, iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u) +
          -(∫ u in (1 : ℝ)..2, R_rest' u * Φ 0 u) =
        -∫ u in (1 : ℝ)..2,
          (K' u * Ψ u + iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u +
            R_rest' u * Φ 0 u) := by
      rw [intervalIntegral.integral_add (hint_k'.add hint_q) hint_r',
        intervalIntegral.integral_add hint_k' hint_q]
      ring
    rw [hcomb, neg_inj]
    refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
    simp only [Ψ, leibnizTopBV, R_rest']
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · have hicc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by simp
      have hicc1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by rfl
      rw [hicc0, hicc1]
      simp; ring
    · have hicc_split1 : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hicc_split2 : Finset.Icc 1 q = insert 1 (Finset.Icc 2 q) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_pascal :
          iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u +
            ∑ m ∈ Finset.Icc 1 q, (q.choose m : ℝ) *
              (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
                iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u) =
          ∑ m ∈ Finset.Icc 1 (q + 1),
            ((q + 1).choose m : ℝ) * iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u *
              invPowDeriv r m u := by
        simp only [mul_add, Finset.sum_add_distrib]
        have hshift_sum : ∑ m ∈ Finset.Icc 1 q, (q.choose m : ℝ) *
            (iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u) =
            (∑ m ∈ Finset.Icc 2 q, (q.choose (m - 1) : ℝ) *
              (iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * invPowDeriv r m u)) +
            iteratedDerivWithin 0 K (Icc 1 2) u * invPowDeriv r (q + 1) u := by
          have hbij : ∑ m ∈ Finset.Icc 1 q, (q.choose m : ℝ) *
              (iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u) =
              ∑ k ∈ Finset.Icc 2 (q + 1), (q.choose (k - 1) : ℝ) *
                (iteratedDerivWithin (q + 1 - k) K (Icc 1 2) u * invPowDeriv r k u) := by
            refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
              (fun k hk ↦ ⟨k - 1, ?_, by simp only [Finset.mem_Icc] at hk; omega⟩)
              (fun m hm ↦ ?_)
            · simp only [Finset.mem_Icc] at hm ⊢; omega
            · simp only [Finset.mem_Icc] at hk ⊢; omega
            · simp only [Nat.add_sub_cancel]
              have hm2 : m ≤ q := (Finset.mem_Icc.mp hm).2
              have hsub : q + 1 - (m + 1) = q - m := by omega
              rw [hsub]
          rw [hbij]
          have hsplit_k : Finset.Icc 2 (q + 1) = insert (q + 1) (Finset.Icc 2 q) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_k, Finset.sum_insert (by simp)]
          simp [add_comm]
        rw [hshift_sum, hicc_split1, Finset.sum_insert (by simp)]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self]
        rw [hicc_split2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.choose_one_right, Nat.sub_add_cancel hqpos]
        have hmid : (∑ m ∈ Finset.Icc 2 q, (q.choose m : ℝ) *
              (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u)) +
            (∑ m ∈ Finset.Icc 2 q, (q.choose (m - 1) : ℝ) *
              (iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * invPowDeriv r m u)) =
            ∑ m ∈ Finset.Icc 2 q, ((q + 1).choose m : ℝ) *
              iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * invPowDeriv r m u := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun m hm ↦ ?_)
          have hm_le : m ≤ q := (Finset.mem_Icc.mp hm).2
          have hm_ge : 2 ≤ m := (Finset.mem_Icc.mp hm).1
          have hsub1 : q - m + 1 = q + 1 - m := by omega
          have hchoose : (q + 1).choose m = q.choose m + q.choose (m - 1) := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            simpa [add_comm] using Nat.choose_succ_succ q k
          rw [hsub1, hchoose, Nat.cast_add]
          ring
        push_cast
        linarith [hmid]
      calc K' u * (invPowDeriv r 0 u * Φ 0 u) +
            iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u * Φ 0 u +
            (∑ m ∈ Finset.Icc 1 q, (q.choose m : ℝ) *
              (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
                iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)) * Φ 0 u
          = K' u * invPowDeriv r 0 u * Φ 0 u +
              (iteratedDerivWithin q K (Icc 1 2) u * invPowDeriv r 1 u +
                ∑ m ∈ Finset.Icc 1 q, (q.choose m : ℝ) *
                  (iteratedDerivWithin (q - m + 1) K (Icc 1 2) u * invPowDeriv r m u +
                    iteratedDerivWithin (q - m) K (Icc 1 2) u * invPowDeriv r (m + 1) u)) *
                Φ 0 u := by ring
        _ = (K' u * invPowDeriv r 0 u +
              ∑ m ∈ Finset.Icc 1 (q + 1),
                ((q + 1).choose m : ℝ) * iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u *
                  invPowDeriv r m u) * Φ 0 u := by
              rw [hsum_pascal, add_mul]
  rw [hibp_q q le_rfl, Nat.sub_self, zero_add, hibp_final]
  have hpull : (∫ u in (1 : ℝ)..2, leibnizTopBV K K' q r u * Φ 0 u) =
      (δ ^ (q + 1))⁻¹ * ∫ u in (1 : ℝ)..2,
        leibnizTopBV K K' q r u * zeroMeanPrimitive F₀ (q + 1) (u * δ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
    simp only [Φ, Nat.sub_zero]
    ring
  rw [hpull, pow_succ]
  ring

/-- Kernel-dependent base constant controlling the uniform norm and bounded variation of
`leibnizTopBV`. -/
private noncomputable def kernelDecayBaseConst (q : ℕ) (K K' : ℝ → ℝ) : ℝ :=
  let B₀ := |K' 1| + (eVariationOn K' (Icc 1 2)).toReal
  let V₀ := (eVariationOn K' (Icc 1 2)).toReal
  let Bm := fun m : ℕ ↦
    |iteratedDerivWithin (q + 1 - m) K (Icc 1 2) 1| +
      (eVariationOn (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (Icc 1 2)).toReal
  let Vm := fun m : ℕ ↦
    (eVariationOn (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (Icc 1 2)).toReal
  ((q + 1 : ℕ) : ℝ) ^ (q + 1) *
    ((B₀ + V₀) + ∑ m ∈ Finset.Icc 1 (q + 1), ((q + 1).choose m : ℝ) * (2 * Bm m + Vm m))

private theorem kernelDecayBaseConst_nonneg (q : ℕ) (K K' : ℝ → ℝ) :
    0 ≤ kernelDecayBaseConst q K K' := by
  unfold kernelDecayBaseConst
  refine mul_nonneg (by positivity) (add_nonneg ?_ ?_)
  · exact add_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · refine Finset.sum_nonneg (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_)
    exact add_nonneg (mul_nonneg zero_le_two (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg))
      ENNReal.toReal_nonneg

private theorem leibnizTopBV_bv_bounds {q r : ℕ} {K K' : ℝ → ℝ}
    (hKq : ContDiffOn ℝ q K (Icc 1 2))
    (hK'bv : BoundedVariationOn K' (Icc 1 2))
    (hK'int : ∀ x ∈ Icc (1 : ℝ) 2, iteratedDerivWithin q K (Icc 1 2) x = ∫ s in (1 : ℝ)..x, K' s)
    (hr : 1 ≤ r) :
    BoundedVariationOn (leibnizTopBV K K' q r) (Icc 1 2) ∧
      ∃ B_gr : ℝ, 0 ≤ B_gr ∧
        (∀ u ∈ Icc (1 : ℝ) 2, |leibnizTopBV K K' q r u| ≤ B_gr) ∧
        2 * B_gr + (eVariationOn (leibnizTopBV K K' q r) (Icc 1 2)).toReal ≤
          3 * kernelDecayBaseConst q K K' * (r : ℝ) ^ (q + 1) := by
  have hu_uniq : UniqueDiffOn ℝ (Icc (1 : ℝ) 2) := uniqueDiffOn_Icc one_lt_two
  have hKm_bv : ∀ m ∈ Finset.Icc 1 (q + 1),
      BoundedVariationOn (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (Icc 1 2) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ q + 1 := (Finset.mem_Icc.mp hm).2
    rcases eq_or_lt_of_le hm1 with rfl | hm_gt1
    · rw [Nat.add_sub_cancel]
      exact boundedVariationOn_primitive_of_bv hK'bv hK'int
    · have hkl : (q + 1 - m) + 1 ≤ q := by omega
      have hcd_sub : ContDiffOn ℝ ((q + 1 - m) + 1 : ℕ) K (Icc 1 2) :=
        hKq.of_le (by exact_mod_cast hkl)
      rcases (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu_uniq).mp hcd_sub
        with ⟨_, hsm⟩
      have hsm' : ContDiffOn ℝ 1
          (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (uIcc 1 2) := by
        rwa [uIcc_of_le one_lt_two.le]
      simpa [uIcc_of_le one_lt_two.le] using hsm'.absolutelyContinuousOnInterval.boundedVariationOn
  have hinv_antitone : ∀ n : ℕ, AntitoneOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) := by
    intro n x hx y _ hxy
    have hx0 : 0 < x ^ n := pow_pos (by linarith [hx.1]) n
    exact inv_anti₀ hx0 (pow_le_pow_left₀ (by linarith [hx.1]) hxy n)
  have hinv_le_one : ∀ n : ℕ, ∀ u ∈ Icc (1 : ℝ) 2, |(u ^ n)⁻¹| ≤ 1 := by
    intro n u hu
    rw [abs_of_pos (inv_pos.mpr (pow_pos (by linarith [hu.1]) n))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu.1)
  have hinv_evar_le_one : ∀ n : ℕ, eVariationOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) ≤ 1 := by
    intro n
    have hanti := hinv_antitone n
    have hneg_mono : MonotoneOn (fun u : ℝ ↦ -((u ^ n)⁻¹)) (Icc 1 2) := fun x hx y hy hxy ↦
      neg_le_neg (hanti hx hy hxy)
    have heq_evar : eVariationOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) =
        eVariationOn (fun u : ℝ ↦ -((u ^ n)⁻¹)) (Icc 1 2) := by
      simp only [eVariationOn, edist_dist, dist_neg_neg]
    rw [heq_evar]
    have h1_mem : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := left_mem_Icc.mpr one_lt_two.le
    have h2_mem : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := right_mem_Icc.mpr one_lt_two.le
    have heq := hneg_mono.eVariationOn_eq h1_mem h2_mem
    rw [inter_self] at heq
    rw [heq]
    have hdiff : -(((2 : ℝ) ^ n)⁻¹) - -(((1 : ℝ) ^ n)⁻¹) ≤ 1 := by
      have hp : 0 ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
      simp only [one_pow, inv_one]
      linarith
    exact (ENNReal.ofReal_le_ofReal hdiff).trans_eq ENNReal.ofReal_one
  have hbv_mul_inv : ∀ (h : ℝ → ℝ) (n : ℕ), BoundedVariationOn h (Icc 1 2) →
      let B_h := |h 1| + (eVariationOn h (Icc 1 2)).toReal
      let V_h := (eVariationOn h (Icc 1 2)).toReal
      BoundedVariationOn (fun u ↦ h u * (u ^ n)⁻¹) (Icc 1 2) ∧
        (∀ u ∈ Icc (1 : ℝ) 2, |h u * (u ^ n)⁻¹| ≤ B_h) ∧
        (eVariationOn (fun u ↦ h u * (u ^ n)⁻¹) (Icc 1 2)).toReal ≤ B_h + V_h := by
    intro h n hh B_h V_h
    have hBh0 : 0 ≤ B_h := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    have hh_sup : ∀ u ∈ Icc (1 : ℝ) 2, |h u| ≤ B_h := by
      intro u hu
      have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := left_mem_Icc.mpr one_lt_two.le
      have hed := eVariationOn.edist_le h hu h1
      have hd : |h u - h 1| ≤ V_h := by
        rw [← Real.dist_eq, dist_edist]
        exact ENNReal.toReal_mono hh hed
      calc |h u| = |(h u - h 1) + h 1| := by ring_nf
        _ ≤ |h u - h 1| + |h 1| := abs_add_le _ _
        _ ≤ V_h + |h 1| := add_le_add hd le_rfl
        _ = B_h := add_comm _ _
    have hψ_bv : BoundedVariationOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hinv_evar_le_one n)
    have hmul_bv : BoundedVariationOn (fun u ↦ h u * (u ^ n)⁻¹) (Icc 1 2) :=
      hh.mul hψ_bv
    refine ⟨hmul_bv, ?_, ?_⟩
    · intro u hu
      rw [abs_mul]
      calc |h u| * |(u ^ n)⁻¹| ≤ B_h * 1 :=
            mul_le_mul (hh_sup u hu) (hinv_le_one n u hu) (abs_nonneg _) hBh0
        _ = B_h := mul_one _
    · have hf_enorm : ∀ u ∈ Icc (1 : ℝ) 2, ‖h u‖ₑ ≤ ENNReal.ofReal B_h := by
        intro u hu
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hh_sup u hu)
      have hg_enorm : ∀ u ∈ Icc (1 : ℝ) 2, ‖(u ^ n)⁻¹‖ₑ ≤ ENNReal.ofReal 1 := by
        intro u hu
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hinv_le_one n u hu)
      have hev := eVariationOn_fun_mul_le hf_enorm hg_enorm
      have hrhs_le : ENNReal.ofReal B_h * eVariationOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) +
            ENNReal.ofReal 1 * eVariationOn h (Icc 1 2) ≤
          ENNReal.ofReal (B_h + V_h) := by
        calc ENNReal.ofReal B_h * eVariationOn (fun u : ℝ ↦ (u ^ n)⁻¹) (Icc 1 2) +
              ENNReal.ofReal 1 * eVariationOn h (Icc 1 2)
            ≤ ENNReal.ofReal B_h * 1 + 1 * ENNReal.ofReal V_h := by
              gcongr
              · exact hinv_evar_le_one n
              · simp
              · simp [V_h, ENNReal.ofReal_toReal hh]
          _ = ENNReal.ofReal (B_h + V_h) := by
              rw [mul_one, one_mul, ← ENNReal.ofReal_add hBh0 ENNReal.toReal_nonneg]
      have htot := hev.trans hrhs_le
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
        (ENNReal.toReal_ofReal (add_nonneg hBh0 ENNReal.toReal_nonneg))
  let B₀ : ℝ := |K' 1| + (eVariationOn K' (Icc 1 2)).toReal
  let V₀ : ℝ := (eVariationOn K' (Icc 1 2)).toReal
  let Bm : ℕ → ℝ := fun m ↦
    |iteratedDerivWithin (q + 1 - m) K (Icc 1 2) 1| +
      (eVariationOn (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (Icc 1 2)).toReal
  let Vm : ℕ → ℝ := fun m ↦
    (eVariationOn (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (Icc 1 2)).toReal
  have hB₀_nonneg : 0 ≤ B₀ := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  let S_pow : ℝ := ((q + 1 : ℕ) : ℝ) ^ (q + 1) * (r : ℝ) ^ (q + 1)
  have hS_pos : 0 ≤ S_pow := by positivity
  rcases hbv_mul_inv K' r hK'bv with ⟨hbv0, hsup0, hevar0⟩
  let term_m : ℕ → ℝ → ℝ := fun m u ↦
    ((q + 1).choose m : ℝ) * ((-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) *
      (iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * (u ^ (r + m))⁻¹)
  have hgr_eq : leibnizTopBV K K' q r =
      fun u ↦ K' u * (u ^ r)⁻¹ + ∑ m ∈ Finset.Icc 1 (q + 1), term_m m u := by
    ext u
    simp only [leibnizTopBV, invPowDeriv_zero]
    congr 1
    refine Finset.sum_congr rfl (fun _ _ ↦ ?_)
    simp only [term_m, invPowDeriv]
    ring
  have hevar_add : ∀ (f₁ f₂ : ℝ → ℝ),
      eVariationOn (fun u ↦ f₁ u + f₂ u) (Icc 1 2) ≤
        eVariationOn f₁ (Icc 1 2) + eVariationOn f₂ (Icc 1 2) := by
    intro f₁ f₂
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    calc ∑ i ∈ Finset.range n, edist (f₁ (u (i + 1)) + f₂ (u (i + 1))) (f₁ (u i) + f₂ (u i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (f₁ (u (i + 1))) (f₁ (u i)) + edist (f₂ (u (i + 1))) (f₂ (u i))) := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          simp only [eDist_eq_eNorm_sub]
          have hsub : f₁ (u (i + 1)) + f₂ (u (i + 1)) - (f₁ (u i) + f₂ (u i)) =
              (f₁ (u (i + 1)) - f₁ (u i)) + (f₂ (u (i + 1)) - f₂ (u i)) := by ring
          rw [hsub]
          exact eNorm_add_le _ _
      _ = (∑ i ∈ Finset.range n, edist (f₁ (u (i + 1))) (f₁ (u i))) +
            ∑ i ∈ Finset.range n, edist (f₂ (u (i + 1))) (f₂ (u i)) := Finset.sum_add_distrib
      _ ≤ eVariationOn f₁ (Icc 1 2) + eVariationOn f₂ (Icc 1 2) :=
          add_le_add (eVariationOn.sum_le hu_mono hu_mem) (eVariationOn.sum_le hu_mono hu_mem)
  have hevar_smul : ∀ (c : ℝ) (h : ℝ → ℝ),
      eVariationOn (fun u ↦ c * h u) (Icc 1 2) ≤
        ENNReal.ofReal |c| * eVariationOn h (Icc 1 2) := by
    intro c h
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    calc ∑ i ∈ Finset.range n, edist (c * h (u (i + 1))) (c * h (u i))
        = ∑ i ∈ Finset.range n, ENNReal.ofReal |c| * edist (h (u (i + 1))) (h (u i)) := by
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
            ENNReal.ofReal_mul (abs_nonneg c)]
      _ = ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (h (u (i + 1))) (h (u i)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal |c| * eVariationOn h (Icc 1 2) :=
          mul_le_mul_of_nonneg_left (eVariationOn.sum_le hu_mono hu_mem) zero_le
  have hevar_finset : ∀ (s : Finset ℕ),
      eVariationOn (fun u ↦ ∑ m ∈ s, term_m m u) (Icc 1 2) ≤
        ∑ m ∈ s, eVariationOn (term_m m) (Icc 1 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eVariationOn]
    | insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      exact (hevar_add _ _).trans (add_le_add le_rfl ih)
  let sum_B : ℝ := ∑ m ∈ Finset.Icc 1 (q + 1), ((q + 1).choose m : ℝ) * Bm m
  let sum_BV : ℝ := ∑ m ∈ Finset.Icc 1 (q + 1), ((q + 1).choose m : ℝ) * (Bm m + Vm m)
  let B_gr : ℝ := S_pow * (B₀ + sum_B)
  have hsumB_nonneg : 0 ≤ sum_B :=
    Finset.sum_nonneg fun m _ ↦
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
  have hsumBV_nonneg : 0 ≤ sum_BV :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  have hBgr_nonneg : 0 ≤ B_gr := mul_nonneg hS_pos (add_nonneg hB₀_nonneg hsumB_nonneg)
  have h1_le_S : 1 ≤ S_pow := by
    have h1 : (1 : ℕ) ≤ (q + 1) ^ (q + 1) * r ^ (q + 1) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos q)) (Nat.pow_pos hr)
    dsimp only [S_pow]
    exact_mod_cast h1
  have habs_coeff : ∀ m : ℕ,
      |((q + 1).choose m : ℝ) * ((-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ))| =
        ((q + 1).choose m : ℝ) * ∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ) := by
    intro m
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  have hgr_sup : ∀ u ∈ Icc (1 : ℝ) 2, |leibnizTopBV K K' q r u| ≤ B_gr := by
    intro u hu
    rw [hgr_eq]
    have h0_le : |K' u * (u ^ r)⁻¹| ≤ S_pow * B₀ := by
      calc |K' u * (u ^ r)⁻¹| ≤ 1 * B₀ := by rw [one_mul]; exact hsup0 u hu
        _ ≤ S_pow * B₀ := mul_le_mul_of_nonneg_right h1_le_S hB₀_nonneg
    have hm_le : ∀ m ∈ Finset.Icc 1 (q + 1),
        |term_m m u| ≤ S_pow * (((q + 1).choose m : ℝ) * Bm m) := by
      intro m hm
      rcases hbv_mul_inv (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (r + m) (hKm_bv m hm) with
        ⟨_, hsupm, _⟩
      have htm : |term_m m u| =
          ((q + 1).choose m : ℝ) * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) *
            |iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * (u ^ (r + m))⁻¹| := by
        dsimp only [term_m]
        rw [abs_mul, habs_coeff m]
      rw [htm]
      have hprod := prod_rising_le_pow hr (Finset.mem_Icc.mp hm).2
      calc ((q + 1).choose m : ℝ) * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) *
            |iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u * (u ^ (r + m))⁻¹|
          ≤ ((q + 1).choose m : ℝ) * S_pow * Bm m := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
              (hsupm u hu) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hS_pos)
        _ = S_pow * (((q + 1).choose m : ℝ) * Bm m) := by ring
    calc |K' u * (u ^ r)⁻¹ + ∑ m ∈ Finset.Icc 1 (q + 1), term_m m u|
        ≤ |K' u * (u ^ r)⁻¹| + ∑ m ∈ Finset.Icc 1 (q + 1), |term_m m u| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ S_pow * B₀ +
            ∑ m ∈ Finset.Icc 1 (q + 1), S_pow * (((q + 1).choose m : ℝ) * Bm m) :=
          add_le_add h0_le (Finset.sum_le_sum hm_le)
      _ = B_gr := by
          dsimp only [B_gr, sum_B]
          rw [← Finset.mul_sum, ← mul_add]
  have htot_enn : eVariationOn (leibnizTopBV K K' q r) (Icc 1 2) ≤
      ENNReal.ofReal (S_pow * ((B₀ + V₀) + sum_BV)) := by
    rw [hgr_eq]
    refine (hevar_add _ _).trans ((add_le_add le_rfl (hevar_finset _)).trans ?_)
    have h0_enn : eVariationOn (fun u ↦ K' u * (u ^ r)⁻¹) (Icc 1 2) ≤
        ENNReal.ofReal (S_pow * (B₀ + V₀)) := by
      rw [← ENNReal.ofReal_toReal hbv0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (eVariationOn (fun u ↦ K' u * (u ^ r)⁻¹) (Icc 1 2)).toReal
          ≤ 1 * (B₀ + V₀) := by rw [one_mul]; exact hevar0
        _ ≤ S_pow * (B₀ + V₀) :=
          mul_le_mul_of_nonneg_right h1_le_S (add_nonneg hB₀_nonneg ENNReal.toReal_nonneg)
    have hm_enn : ∀ m ∈ Finset.Icc 1 (q + 1),
        eVariationOn (term_m m) (Icc 1 2) ≤
          ENNReal.ofReal (S_pow * (((q + 1).choose m : ℝ) * (Bm m + Vm m))) := by
      intro m hm
      rcases hbv_mul_inv (iteratedDerivWithin (q + 1 - m) K (Icc 1 2)) (r + m) (hKm_bv m hm)
        with ⟨hbvm, _, hevarm⟩
      refine (hevar_smul _ _).trans ?_
      rw [← ENNReal.ofReal_toReal hbvm, ← ENNReal.ofReal_mul (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [habs_coeff m]
      have hprod := prod_rising_le_pow hr (Finset.mem_Icc.mp hm).2
      calc ((q + 1).choose m : ℝ) * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) *
            (eVariationOn (fun u ↦ iteratedDerivWithin (q + 1 - m) K (Icc 1 2) u *
              (u ^ (r + m))⁻¹) (Icc 1 2)).toReal
          ≤ ((q + 1).choose m : ℝ) * S_pow * (Bm m + Vm m) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
              hevarm ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos)
        _ = S_pow * (((q + 1).choose m : ℝ) * (Bm m + Vm m)) := by ring
    refine (add_le_add h0_enn (Finset.sum_le_sum hm_enn)).trans ?_
    have hsum_eq : (∑ m ∈ Finset.Icc 1 (q + 1),
          ENNReal.ofReal (S_pow * (((q + 1).choose m : ℝ) * (Bm m + Vm m)))) =
        ENNReal.ofReal (S_pow * sum_BV) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ mul_nonneg hS_pos
        (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)))]
      dsimp only [sum_BV]
      rw [← Finset.mul_sum]
    rw [hsum_eq, ← ENNReal.ofReal_add
      (mul_nonneg hS_pos (add_nonneg hB₀_nonneg ENNReal.toReal_nonneg))
      (mul_nonneg hS_pos hsumBV_nonneg), ← mul_add]
  have hgr_bv : BoundedVariationOn (leibnizTopBV K K' q r) (Icc 1 2) :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot_enn
  have harg_nonneg : 0 ≤ S_pow * ((B₀ + V₀) + sum_BV) :=
    mul_nonneg hS_pos (add_nonneg (add_nonneg hB₀_nonneg ENNReal.toReal_nonneg) hsumBV_nonneg)
  have hevar_gr : (eVariationOn (leibnizTopBV K K' q r) (Icc 1 2)).toReal ≤
      S_pow * ((B₀ + V₀) + sum_BV) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn).trans_eq
      (ENNReal.toReal_ofReal harg_nonneg)
  refine ⟨hgr_bv, B_gr, hBgr_nonneg, hgr_sup, ?_⟩
  have hV0_nonneg : 0 ≤ V₀ := ENNReal.toReal_nonneg
  let sum_2BV : ℝ := ∑ m ∈ Finset.Icc 1 (q + 1), ((q + 1).choose m : ℝ) * (2 * Bm m + Vm m)
  have hsum_cmp : 2 * sum_B + sum_BV ≤ 3 * sum_2BV := by
    dsimp only [sum_B, sum_BV, sum_2BV]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun m _ ↦ ?_)
    have hBm0 : 0 ≤ Bm m := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    have hVm0 : 0 ≤ Vm m := ENNReal.toReal_nonneg
    have hc0 : 0 ≤ ((q + 1).choose m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have heq_M : 3 * kernelDecayBaseConst q K K' * (r : ℝ) ^ (q + 1) =
      S_pow * (3 * (B₀ + V₀) + 3 * sum_2BV) := by
    change 3 * (((q + 1 : ℕ) : ℝ) ^ (q + 1) * ((B₀ + V₀) + sum_2BV)) * (r : ℝ) ^ (q + 1) =
      S_pow * (3 * (B₀ + V₀) + 3 * sum_2BV)
    dsimp only [S_pow]
    ring
  have hlin : 2 * B_gr + S_pow * ((B₀ + V₀) + sum_BV) ≤
      S_pow * (3 * (B₀ + V₀) + 3 * sum_2BV) := by
    have heq_lhs : 2 * B_gr + S_pow * ((B₀ + V₀) + sum_BV) =
        S_pow * ((3 * B₀ + V₀) + (2 * sum_B + sum_BV)) := by
      dsimp only [B_gr]
      ring
    rw [heq_lhs]
    exact mul_le_mul_of_nonneg_left (by linarith) hS_pos
  linarith [hevar_gr, hlin, heq_M]

/-- Oscillatory decay estimate for negative-moment averaging kernels valid for all positive
scales $0 < \varepsilon$ and $0 < \eta$. -/
theorem averaging_kernel_decay_estimate_pos {p q : ℕ} {K : ℝ → ℝ} (hK : IsAveragingKernel p q K) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∀ {r : ℕ}, 1 ≤ r →
      ∀ {f : ℝ → ℝ}, Continuous f → Periodic f 1 →
        |upsilonIntegral K f ε r η| ≤
          if r ≤ p then
            C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹
          else
            C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ +
              |unitPeriodMean f| * supNormIcc 1 2 K * (η ^ r)⁻¹ := by
  rcases (isAveragingKernelOn_def p q 1 2 K).mp ((isAveragingKernel_def p q K).mp hK) with
    ⟨_, _, hKq, hzero, ⟨K', hK'bv, hK'int⟩, _, hmom⟩
  let C₁ : ℝ := 6 * kernelDecayBaseConst q K K'
  refine ⟨C₁, mul_nonneg (by norm_num) (kernelDecayBaseConst_nonneg q K K'), ?_⟩
  intro ε η hε hη0 r hr f hf_cont hf_per
  let δ := η / ε
  have hδ0 : 0 < δ := div_pos hη0 hε
  let F₀ : ℝ → ℝ := fun s ↦ f s - unitPeriodMean f
  have hF₀_cont : Continuous F₀ := hf_cont.sub continuous_const
  have hF₀_per : Periodic F₀ 1 := fun s ↦ by simp [F₀, hf_per s]
  have hF₀_mean : unitPeriodMean F₀ = 0 := by
    rw [unitPeriodMean_def]
    simp only [F₀]
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const]
    simp [unitPeriodMean_def]
  have hK_cont : ContinuousOn K (Icc 1 2) := hKq.continuousOn
  have hupsilon_split : upsilonIntegral K f ε r η =
      (η ^ r)⁻¹ * (∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) +
        unitPeriodMean f * (η ^ r)⁻¹ * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ := by
    rw [upsilonIntegral_def]
    have hsub := intervalIntegral.integral_comp_div (a := η) (b := 2 * η)
      (fun u ↦ (1 / η) * K u * ((u * η) ^ r)⁻¹ * f (u * δ)) hη0.ne'
    have h1 : η / η = 1 := div_self hη0.ne'
    have h2 : 2 * η / η = 2 := mul_div_cancel_right₀ 2 hη0.ne'
    rw [h1, h2, smul_eq_mul] at hsub
    have hlhs : (∫ x in η..(2 * η), rescaledKernel K η x * (x ^ r)⁻¹ * f (x / ε)) =
        ∫ x in η..(2 * η), (1 / η) * K (x / η) * ((x / η * η) ^ r)⁻¹ * f (x / η * δ) := by
      refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
      have hx1 : x / η * η = x := div_mul_cancel₀ x hη0.ne'
      have hx2 : x / η * δ = x / ε := by simp only [δ]; field_simp [hη0.ne', hε.ne']
      rw [rescaledKernel_apply, hx1, hx2]
    rw [hlhs, hsub]
    have hfactor : (∫ u in (1 : ℝ)..2, (1 / η) * K u * ((u * η) ^ r)⁻¹ * f (u * δ)) =
        (1 / η) * (η ^ r)⁻¹ * ∫ u in (1 : ℝ)..2,
          (K u * (u ^ r)⁻¹ * F₀ (u * δ) + unitPeriodMean f * (K u * (u ^ r)⁻¹)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
      simp only [F₀, mul_pow, mul_inv]
      ring
    have hc1 : ContinuousOn (fun u ↦ K u * (u ^ r)⁻¹ * F₀ (u * δ)) (uIcc 1 2) := by
      rw [uIcc_of_le one_lt_two.le]
      refine (hK_cont.mul ((continuousOn_id.pow r).inv₀
        (fun u hu ↦ pow_ne_zero r (by simp; linarith [hu.1])))).mul ?_
      exact (hF₀_cont.comp (continuous_id.mul continuous_const)).continuousOn
    have hc2 : ContinuousOn (fun u ↦ unitPeriodMean f * (K u * (u ^ r)⁻¹)) (uIcc 1 2) := by
      rw [uIcc_of_le one_lt_two.le]
      exact continuousOn_const.mul (hK_cont.mul ((continuousOn_id.pow r).inv₀
        (fun u hu ↦ pow_ne_zero r (by simp; linarith [hu.1]))))
    rw [hfactor]
    have hadd := intervalIntegral.integral_add (μ := volume) (a := (1 : ℝ)) (b := 2)
      hc1.intervalIntegrable hc2.intervalIntegrable
    rw [hadd, intervalIntegral.integral_const_mul]
    have hη_canc : η * ((1 / η) * (η ^ r)⁻¹) = (η ^ r)⁻¹ := by field_simp [hη0.ne']
    calc η * ((1 / η) * (η ^ r)⁻¹ * ((∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) +
            unitPeriodMean f * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹))
        = (η * ((1 / η) * (η ^ r)⁻¹)) * ((∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) +
            unitPeriodMean f * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹) := by ring
      _ = (η ^ r)⁻¹ * (∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)) +
            unitPeriodMean f * (η ^ r)⁻¹ * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ := by
            rw [hη_canc]; ring
  have hibp_all := integral_kernel_inv_pow_ibp (r := r) hKq hzero hK'bv hK'int hδ0 hF₀_cont
  rcases leibnizTopBV_bv_bounds hKq hK'bv hK'int hr with
    ⟨hgr_bv, B_gr, hBgr0, hgr_sup, hgr_tot⟩
  let g_r := leibnizTopBV K K' q r
  let H := zeroMeanPrimitive F₀ (q + 1)
  have hH_cont : Continuous H := continuous_zeroMeanPrimitive hF₀_cont (q + 1)
  have hH_per : Periodic H 1 := periodic_zeroMeanPrimitive hF₀_cont hF₀_per hF₀_mean (q + 1)
  have hH_mean : unitPeriodMean H = 0 := unitPeriodMean_zeroMeanPrimitive_succ hF₀_cont q
  have hH_sup : supNormR H ≤ 2 * supNormR f :=
    supNormR_le_of_forall_abs_le (abs_zeroMeanPrimitive_sub_mean_le hf_cont hf_per (q + 1))
  have hcov_t : (∫ u in (1 : ℝ)..2, g_r u * H (u * δ)) =
      δ⁻¹ * ∫ t in δ..(2 * δ), g_r (t / δ) * H t := by
    have hsub := intervalIntegral.integral_comp_div (a := δ) (b := 2 * δ)
      (fun u ↦ g_r u * H (u * δ)) hδ0.ne'
    have h1 : δ / δ = 1 := div_self hδ0.ne'
    have h2 : 2 * δ / δ = 2 := mul_div_cancel_right₀ 2 hδ0.ne'
    rw [h1, h2, smul_eq_mul] at hsub
    have hcongr : (∫ t in δ..(2 * δ), g_r (t / δ) * H (t / δ * δ)) =
        ∫ t in δ..(2 * δ), g_r (t / δ) * H t := by
      refine intervalIntegral.integral_congr (fun t _ ↦ ?_)
      rw [div_mul_cancel₀ t hδ0.ne']
    rw [hcongr] at hsub
    field_simp [hδ0.ne'] at hsub ⊢
    linarith
  have hpart1 : |(η ^ r)⁻¹ * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹ * F₀ (u * δ)| ≤
      C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ := by
    rw [hibp_all]
    change |(η ^ r)⁻¹ * ((-1 : ℝ) ^ (q + 1) * (δ ^ (q + 1))⁻¹ *
        ∫ u in (1 : ℝ)..2, g_r u * H (u * δ))| ≤ _
    rw [hcov_t, abs_mul, abs_mul, abs_mul, abs_mul]
    simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hη0 r)),
      abs_of_pos (inv_pos.mpr (pow_pos hδ0 (q + 1))),
      abs_of_pos (inv_pos.mpr hδ0)]
    have hosc := abs_integral_bv_oscillatory_le hδ0 hgr_bv hBgr0 hgr_sup hH_cont hH_per hH_mean
    have hM0 : 0 ≤ kernelDecayBaseConst q K K' := kernelDecayBaseConst_nonneg q K K'
    have hcore : |∫ t in δ..(2 * δ), g_r (t / δ) * H t| ≤
        C₁ * supNormR f * (r : ℝ) ^ (q + 1) := by
      calc |∫ t in δ..(2 * δ), g_r (t / δ) * H t|
          ≤ (2 * B_gr + (eVariationOn g_r (Icc 1 2)).toReal) * supNormR H := hosc
        _ ≤ (3 * kernelDecayBaseConst q K K' * (r : ℝ) ^ (q + 1)) * (2 * supNormR f) :=
            mul_le_mul hgr_tot hH_sup (supNormR_nonneg_of_periodic hH_cont hH_per)
              (by positivity)
        _ = C₁ * supNormR f * (r : ℝ) ^ (q + 1) := by dsimp only [C₁]; ring
    have hscale : (δ ^ (q + 1))⁻¹ * δ⁻¹ = (ε / η) ^ (q + 2) := by
      simp only [δ, div_pow, pow_succ]
      field_simp [hη0.ne', hε.ne']
    calc (η ^ r)⁻¹ * ((δ ^ (q + 1))⁻¹ * (δ⁻¹ * |∫ t in δ..(2 * δ), g_r (t / δ) * H t|))
        = ((δ ^ (q + 1))⁻¹ * δ⁻¹) * |∫ t in δ..(2 * δ), g_r (t / δ) * H t| * (η ^ r)⁻¹ := by ring
      _ = (ε / η) ^ (q + 2) * |∫ t in δ..(2 * δ), g_r (t / δ) * H t| * (η ^ r)⁻¹ := by
          rw [hscale]
      _ ≤ (ε / η) ^ (q + 2) * (C₁ * supNormR f * (r : ℝ) ^ (q + 1)) * (η ^ r)⁻¹ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcore (by positivity)) (by positivity)
      _ = C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ := by ring
  split_ifs with hrp
  · rw [hupsilon_split, hmom r hr hrp, mul_zero, add_zero]
    exact hpart1
  · rw [hupsilon_split]
    have hinv_le : ∀ u ∈ Icc (1 : ℝ) 2, |(u ^ r)⁻¹| ≤ 1 := by
      intro u hu
      rw [abs_of_pos (inv_pos.mpr (pow_pos (by linarith [hu.1]) r))]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu.1)
    have hpart2 : |unitPeriodMean f * (η ^ r)⁻¹ * ∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹| ≤
        |unitPeriodMean f| * supNormIcc 1 2 K * (η ^ r)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hη0 r))]
      have hMK0 : 0 ≤ supNormIcc 1 2 K := supNormIcc_nonneg one_lt_two.le hK_cont
      have hb : ∀ u ∈ uIoc (1 : ℝ) 2, ‖K u * (u ^ r)⁻¹‖ ≤ supNormIcc 1 2 K := by
        rw [uIoc_of_le one_lt_two.le]
        intro u hu
        have hu_icc : u ∈ Icc (1 : ℝ) 2 := Ioc_subset_Icc_self hu
        rw [Real.norm_eq_abs, abs_mul]
        calc |K u| * |(u ^ r)⁻¹| ≤ supNormIcc 1 2 K * 1 :=
              mul_le_mul (abs_le_supNormIcc hK_cont hu_icc) (hinv_le u hu_icc)
                (abs_nonneg _) hMK0
          _ = supNormIcc 1 2 K := mul_one _
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hle' : |∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹| ≤ supNormIcc 1 2 K := by
        rw [Real.norm_eq_abs] at hle
        norm_num at hle
        exact hle
      calc |unitPeriodMean f| * (η ^ r)⁻¹ * |∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹|
          = |unitPeriodMean f| * |∫ u in (1 : ℝ)..2, K u * (u ^ r)⁻¹| * (η ^ r)⁻¹ := by ring
        _ ≤ |unitPeriodMean f| * supNormIcc 1 2 K * (η ^ r)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle' (abs_nonneg _)) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

/-- Oscillatory decay estimate for negative-moment averaging kernels
(`averaging_kernels.tex`):
for any $K \in \mathbb{K}^{-p, q}([1, 2])$, there exists a constant $C_1 \ge 0$ depending only on
$q$ and $K$ (independent of $\varepsilon$, $\eta$, $r$, and $f$) such that for every continuous
$1$-periodic $f : \mathbb{R} \to \mathbb{R}$, $0 < \varepsilon < \eta$, and positive integer
$r \ge 1$,
$$|\Upsilon_r(\eta)| \le \begin{cases}
  C_1 \|f\|_\infty r^{q+1} (\varepsilon / \eta)^{q+2} \eta^{-r}, & r \le p, \\
  C_1 \|f\|_\infty r^{q+1} (\varepsilon / \eta)^{q+2} \eta^{-r} +
    |\langle f \rangle| \|K\|_{L^\infty([1, 2])} \eta^{-r}, & r > p.
\end{cases}$$ -/
theorem averaging_kernel_decay_estimate {p q : ℕ} {K : ℝ → ℝ} (hK : IsAveragingKernel p q K) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {ε η : ℝ}, 0 < ε → ε < η →
      ∀ {r : ℕ}, 1 ≤ r →
      ∀ {f : ℝ → ℝ}, Continuous f → Periodic f 1 →
        |upsilonIntegral K f ε r η| ≤
          if r ≤ p then
            C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹
          else
            C₁ * supNormR f * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ +
              |unitPeriodMean f| * supNormIcc 1 2 K * (η ^ r)⁻¹ := by
  obtain ⟨C₁, hC₁, hbound⟩ := averaging_kernel_decay_estimate_pos hK
  refine ⟨C₁, hC₁, ?_⟩
  intro ε η hε hη r hr f hf_cont hf_per
  exact hbound hε (hε.trans hη) hr hf_cont hf_per

end Papers.arxiv_2308_07563
