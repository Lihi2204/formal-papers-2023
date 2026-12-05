module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.DENystromConvergence
public import Papers.arxiv_2306_15175.CollocationError
public import Papers.arxiv_2306_15175.DEConvergence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Double-Exponential Sinc-Collocation Method Convergence

Formalization of Section 4.2 (`\label{thm:DE-Sinc-collocation}`) and Section 6.2 of Okayama,
Hara, and Goto (`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`) inside
`namespace Papers.«arxiv-2306.15175»` under standard Lean axioms.

Unlike the SE-Sinc-collocation method, `\label{thm:DE-Sinc-collocation}` holds without
restriction for all `0 < α ≤ 1` and all `β > 0`: normalizing the Hölder exponents on
`deDomainHol d` to `μ = min α β ≤ 1` and combining `thm_deSinc_boundary_hoelder`,
`thm_deSinc_Nystrom`, Stenger's bound (`sum_abs_sincBasis_le`), and exponential tail bounds
for the `(M, N) = (deTruncM α β d n, deTruncN α β d n)` truncation yields the full
`O((C + CHat * ‖B⁻¹‖) * arsinh(d n / μ) * log(n + 1) * exp(-π d n / arsinh(d n / μ)))` rate.
(The `(n, n)` symmetric truncation variant is formalized in `DECollocationSymm`.)

## Main declarations

* `norm_sub_deSincCollocationLimit_le`: terminal-value error bound `‖p^(φ) - 0‖ ≤ E_nys`.
* `nat_pow_mul_exp_neg_pi_div_le`: comparison of `n^k * exp(-π d n / γ)` against the DE rate.
* `thm_deSinc_collocation`, `thm_deSinc_collocation_of_ode`, `thm_deSinc_collocation_max_sSup`:
  unrestricted DE-Sinc-collocation convergence theorem (`\label{thm:DE-Sinc-collocation}`) on
  `(M, N) = (deTruncM α β d n, deTruncN α β d n)` for all `0 < α ≤ 1` and `β > 0`.
* `deSincCollocation_witness`: coupled `m = 1` non-vacuity witness.
-/

public section

open Complex Real Set Filter Topology MeasureTheory Finset Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_2306_15175

private lemma deTruncM_eq (α β d : ℝ) (n : ℕ) :
    deTruncM α β d n = if min α β = α then n else Nat.ceil (Real.arsinh
      ((β / α) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) / deStep d (min α β) n) := rfl
private lemma deTruncN_eq (α β d : ℝ) (n : ℕ) :
    deTruncN α β d n = if min α β = α then Nat.ceil (Real.arsinh
      ((α / β) * Real.sinh ((n : ℝ) * deStep d (min α β) n)) / deStep d (min α β) n) else n := rfl
private lemma deTransformDeriv_eq (x : ℝ) : deTransformDeriv x = Real.pi * Real.cosh x *
    Real.exp (Real.pi * Real.sinh x) / (1 + Real.exp (Real.pi * Real.sinh x)) := rfl
private lemma sincIndefInt_eq (j : ℤ) (h x : ℝ) : sincIndefInt j h x =
    h * (1 / 2 + Real.sineIntegral (Real.pi * (x - (j : ℝ) * h) / h) / Real.pi) := rfl
private lemma deSincNystromApprox_eq {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h t : ℝ) (i : Fin m) :
    deSincNystromApprox r K g yNodes M N h t i = r i + ∑ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
        g (deTransform ((j : ℝ) * h)) i) *
      ((deTransformDeriv ((j : ℝ) * h) : ℂ) * (sincIndefInt j h (deInv t) : ℂ)) := rfl
private lemma deSincCollocationLimit_eq {m : ℕ} (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (g : ℂ → Fin m → ℂ) (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) (h : ℝ) (i : Fin m) :
    deSincCollocationLimit r K g yNodes M N h i = r i + (h : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ))
      (N : ℤ), ((∑ k : Fin m, K (deTransform ((j : ℝ) * h)) i k * yNodes j k) +
      g (deTransform ((j : ℝ) * h)) i) * (deTransformDeriv ((j : ℝ) * h) : ℂ) := rfl
private lemma deSincNystromSystemMatrix_eq {m : ℕ} (K : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (M N : ℕ) (h : ℝ) : deSincNystromSystemMatrix K M N h = 1 - Matrix.of fun p q ↦ (h : ℂ) *
      nystromIndefMatrix M N p.2 q.2 *
      (deTransformDeriv (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h) : ℂ) *
      K (deTransform (((q.2.val : ℤ) - (M : ℤ) : ℝ) * h)) p.1 q.1 := rfl

/-! ### 1. Terminal-Value Limit, Exponential Comparison, and Hölder Normalization -/

/-- Terminal-value error bound for the DE-Sinc-collocation limit `deSincCollocationLimit`:
if `y_i(t)` decays exponentially as `t → ∞` (`β > 0`) and the DE-Sinc-Nyström approximation
tracks `y_i(t)` within `E_nys` for all `t > 0`, then `‖p_i^(φ) - 0‖ ≤ E_nys`. -/
theorem norm_sub_deSincCollocationLimit_le {m : ℕ} (r : Fin m → ℂ)
    (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (M N : ℕ) {h : ℝ} (hh : 0 < h)
    (y : Fin m → ℂ → ℂ) {E_nys H β : ℝ} (hβ : 0 < β) (i : Fin m)
    (hnys : ∀ t : ℝ, 0 < t →
      ‖y i (t : ℂ) - deSincNystromApprox r K g yNodes M N h t i‖ ≤ E_nys)
    (hy_exp : ∀ t : ℝ, 0 < t → ‖y i (t : ℂ)‖ ≤ H * ‖Complex.exp (-(t : ℂ))‖ ^ β) :
    ‖deSincCollocationLimit r K g yNodes M N h i - 0‖ ≤ E_nys := by
  have hy_lim : Tendsto (fun t : ℝ ↦ y i (t : ℂ)) atTop (𝓝 0) := by
    have h_neg : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ)
    have h_exp : Tendsto (fun t : ℝ ↦ H * Real.exp (-β * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h_neg).const_mul H
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine (hy_exp t ht).trans_eq ?_
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2; ring
  have h_diff :
      Tendsto (fun t : ℝ ↦ ‖deSincNystromApprox r K g yNodes M N h t i - y i (t : ℂ)‖)
        atTop (𝓝 ‖deSincCollocationLimit r K g yNodes M N h i - 0‖) :=
    ((tendsto_deSincNystromApprox_atTop r K g yNodes M N hh i).sub hy_lim).norm
  refine le_of_tendsto h_diff ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_sub_rev]
  exact hnys t ht

/-- Comparison of `n^k * exp(-π d n / γ)` against the Double-Exponential decay rate
`(arsinh(d n / μ) / n) * exp(-π d n / arsinh(d n / μ))` for all `d, μ, γ > 0` and `k : ℕ`. -/
theorem nat_pow_mul_exp_neg_pi_div_le {d μ γ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hγ : 0 < γ)
    (k : ℕ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ k * Real.exp (-Real.pi * d * (n : ℝ) / γ) ≤
        C * (Real.arsinh (d * (n : ℝ) / μ) / (n : ℝ)) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  let c : ℝ := Real.pi * d / (2 * γ)
  have hc : 0 < c := by dsimp [c]; positivity
  let C₁ : ℝ := ((Nat.factorial (k + 1) : ℝ) / (2 * γ * c ^ (k + 1)))
  let S2 := Real.sinh (2 * γ)
  have hS2 : 0 < S2 := Real.sinh_pos_iff.mpr (by positivity)
  let C₂ : ℝ := ((μ / d) * S2) ^ k * ((μ / d) * (S2 / (2 * γ))) *
    Real.exp (Real.pi * μ * (S2 / (2 * γ)))
  refine ⟨C₁ + C₂, by dsimp [C₁, C₂]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set x := d * (n : ℝ) / μ
  have hx : 0 < x := by dsimp [x]; positivity
  set r := Real.arsinh x
  have hr : 0 < r := Real.arsinh_pos_iff.mpr hx
  suffices hle : ((n : ℝ) ^ (k + 1) / r) *
      Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r) ≤ C₁ + C₂ by
    have hexp : Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r) *
        Real.exp (-Real.pi * d * (n : ℝ) / r) = Real.exp (-Real.pi * d * (n : ℝ) / γ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (n : ℝ) ^ k * Real.exp (-Real.pi * d * (n : ℝ) / γ)
        = (((n : ℝ) ^ (k + 1) / r) *
            Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r)) *
            ((r / (n : ℝ)) * Real.exp (-Real.pi * d * (n : ℝ) / r)) := by
          rw [← hexp, pow_succ]; field_simp [hn_pos.ne', hr.ne']
      _ ≤ (C₁ + C₂) * (r / (n : ℝ)) * Real.exp (-Real.pi * d * (n : ℝ) / r) :=
          (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  by_cases hr2 : 2 * γ ≤ r
  · have harg : -Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r ≤ -c * (n : ℝ) := by
      have h1 : Real.pi * d * (n : ℝ) / r ≤ Real.pi * d * (n : ℝ) / (2 * γ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr2
      calc -Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r
          ≤ -Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / (2 * γ) := by linarith
        _ = -c * (n : ℝ) := by dsimp [c]; ring
    have hpoly : (c * (n : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤
        Real.exp (c * (n : ℝ)) :=
      (Finset.single_le_sum (f := fun i ↦ (c * (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans
        (Real.sum_le_exp_of_nonneg (by positivity) (k + 2))
    have hnpow : (n : ℝ) ^ (k + 1) * Real.exp (-c * (n : ℝ)) ≤
        (Nat.factorial (k + 1) : ℝ) / c ^ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-c * (n : ℝ))).le
      rw [← Real.exp_add, show c * (n : ℝ) + -c * (n : ℝ) = 0 by ring, Real.exp_zero,
        mul_pow, div_mul_eq_mul_div, div_le_one (by positivity)] at h1
      rw [le_div_iff₀ (pow_pos hc _)]
      nlinarith [show (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) by positivity]
    calc ((n : ℝ) ^ (k + 1) / r) *
          Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r)
        ≤ ((n : ℝ) ^ (k + 1) / (2 * γ)) * Real.exp (-c * (n : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hr2)
            (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
      _ = ((n : ℝ) ^ (k + 1) * Real.exp (-c * (n : ℝ))) / (2 * γ) := by ring
      _ ≤ C₁ := by
          dsimp [C₁]; rw [div_le_iff₀ (by positivity)]
          calc (n : ℝ) ^ (k + 1) * Real.exp (-c * (n : ℝ))
              ≤ (Nat.factorial (k + 1) : ℝ) / c ^ (k + 1) := hnpow
            _ = (Nat.factorial (k + 1) : ℝ) / (2 * γ * c ^ (k + 1)) * (2 * γ) := by
                field_simp [hγ.ne']
      _ ≤ C₁ + C₂ := le_add_of_le_of_nonneg le_rfl (by dsimp [C₂]; positivity)
  · push Not at hr2
    have hx_le : x ≤ S2 := (Real.sinh_arsinh x).symm.trans_le
      (Real.sinh_strictMono.monotone hr2.le)
    have hq_le := monotoneOn_tildeQ hx hS2 hx_le
    rw [tildeQ_def, tildeQ_def, Real.arsinh_sinh] at hq_le
    have hnr_le : (n : ℝ) / r ≤ (μ / d) * (S2 / (2 * γ)) := by
      rw [show (n : ℝ) / r = (μ / d) * (x / r) by dsimp [x]; field_simp [hd.ne', hμ.ne', hr.ne']]
      exact mul_le_mul_of_nonneg_left hq_le (by positivity)
    have hn_le : (n : ℝ) ≤ (μ / d) * S2 := by
      rw [show (n : ℝ) = (μ / d) * x by dsimp [x]; field_simp [hd.ne', hμ.ne']]
      exact mul_le_mul_of_nonneg_left hx_le (by positivity)
    have harg : -Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r ≤
        Real.pi * μ * (S2 / (2 * γ)) := by
      have h1 : Real.pi * d * (n : ℝ) / r ≤ Real.pi * μ * (S2 / (2 * γ)) := by
        rw [show Real.pi * d * (n : ℝ) / r = Real.pi * μ * (x / r) by
          dsimp [x]; field_simp [hd.ne', hμ.ne', hr.ne']]
        exact mul_le_mul_of_nonneg_left hq_le (by positivity)
      have h0 : -Real.pi * d * (n : ℝ) / γ ≤ 0 := by
        rw [neg_mul, neg_mul]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hγ.le
      linarith
    calc ((n : ℝ) ^ (k + 1) / r) *
          Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r)
        = ((n : ℝ) ^ k * ((n : ℝ) / r)) *
            Real.exp (-Real.pi * d * (n : ℝ) / γ + Real.pi * d * (n : ℝ) / r) := by
          rw [pow_succ]; ring
      _ ≤ C₂ := by
          dsimp [C₂]; gcongr
      _ ≤ C₁ + C₂ := le_add_of_nonneg_of_le (by dsimp [C₁]; positivity) le_rfl

private lemma hoelder_exponent_normalize {m : ℕ} {d α β H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (_hα1 : α ≤ 1) (hβ0 : 0 < β) (hH : 0 < H)
    {y : Fin m → ℂ → ℂ} {r : Fin m → ℂ}
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ H' > 0,
      (∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H' * ‖z‖ ^ min α β) ∧
      (∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H' * ‖Complex.exp (-z)‖ ^ min α β) := by
  set μ := min α β
  have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsin_lt : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsin_pos],
      by nlinarith [Real.pi_pos, hsin_lt]⟩
  let M_e : ℝ := 1 / Real.cos ((Real.pi / 2) * Real.sin d)
  have hMe1 : 1 ≤ M_e := one_le_one_div hcos_pos (Real.cos_le_one _)
  have hMe_bmu : 1 ≤ M_e ^ (β - μ) := Real.one_le_rpow hMe1 (sub_nonneg.mpr (min_le_right α β))
  let R_sum : ℝ := ∑ i : Fin m, ‖r i‖
  let H' : ℝ := H * M_e ^ (β - μ) + H * M_e ^ β + R_sum
  have hH_le : H ≤ H' := by
    have h1 : H ≤ H * M_e ^ (β - μ) := le_mul_of_one_le_right hH.le hMe_bmu
    have h2 : 0 ≤ H * M_e ^ β + R_sum := by
      have : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    dsimp [H']; linarith
  have hexp_all : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H' * ‖Complex.exp (-z)‖ ^ μ :=
    fun i z hz ↦ by
      have hexp_pos : 0 < ‖Complex.exp (-z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      have hpow : ‖Complex.exp (-z)‖ ^ β =
          ‖Complex.exp (-z)‖ ^ (β - μ) * ‖Complex.exp (-z)‖ ^ μ := by
        rw [← Real.rpow_add hexp_pos, sub_add_cancel]
      have hbd : ‖Complex.exp (-z)‖ ^ (β - μ) ≤ M_e ^ (β - μ) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
          (sub_nonneg.mpr (min_le_right α β))
      have h1 : ‖y i z‖ ≤ (H * M_e ^ (β - μ)) * ‖Complex.exp (-z)‖ ^ μ := by
        calc ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β := hy_exp i z hz
          _ = H * ‖Complex.exp (-z)‖ ^ (β - μ) * ‖Complex.exp (-z)‖ ^ μ := by rw [hpow]; ring
          _ ≤ (H * M_e ^ (β - μ)) * ‖Complex.exp (-z)‖ ^ μ := by gcongr
      have hHmu_le : H * M_e ^ (β - μ) ≤ H' := by
        have hRnn : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hHMb : 0 ≤ H * M_e ^ β := by positivity
        dsimp [H']; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hHmu_le (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨H', lt_of_lt_of_le hH hH_le, fun i z hz ↦ ?_, hexp_all⟩
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hpow : ‖z‖ ^ α ≤ ‖z‖ ^ μ := by
      rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
      · rw [← hz0, Real.zero_rpow hα0.ne', Real.zero_rpow hμ0.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hzpos hz1 (min_le_left α β)
    exact (hy_r i z hz).trans (mul_le_mul hH_le hpow (by positivity) (hH.le.trans hH_le))
  · have hzmu : 1 ≤ ‖z‖ ^ μ := Real.one_le_rpow hz1.le hμ0.le
    have hri : ‖r i‖ ≤ R_sum := Finset.single_le_sum (fun k _ ↦ norm_nonneg (r k))
      (Finset.mem_univ i)
    have h1 : ‖y i z‖ ≤ H * M_e ^ β := (hy_exp i z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz)
        hβ0.le) hH.le)
    have h2 : ‖y i z - r i‖ ≤ H' := by
      have htri : ‖y i z - r i‖ ≤ ‖y i z‖ + ‖r i‖ := norm_sub_le _ _
      have hHM : 0 ≤ H * M_e ^ (β - μ) := by positivity
      dsimp [H']; linarith
    exact h2.trans (le_mul_of_one_le_right (hH.le.trans hH_le) hzmu)

/-! ### 2. Perturbation Bound and Missing-Tail Estimates on `(M, N)` -/

private lemma de_collocation_perturbation_bound {m n M N : ℕ} (_hn : 1 ≤ n) (hM : M ≤ n)
    (hN : N ≤ n) {h t E_nys : ℝ} (hh : 0 < h) (ht : 0 < t) (y : Fin m → ℂ → ℂ)
    (r : Fin m → ℂ) (K : ℂ → Matrix (Fin m) (Fin m) ℂ) (g : ℂ → Fin m → ℂ)
    (yNodes : ℤ → Fin m → ℂ) (i : Fin m) (p : ℂ)
    (hyNodes : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖yNodes j i - y i (deTransform ((j : ℝ) * h))‖ ≤ E_nys)
    (hp : ‖deSincCollocationLimit r K g yNodes M N h i - p‖ ≤ E_nys) :
    ‖(boundaryInterp p (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        (y i (deTransform ((k : ℝ) * h)) - (r i + p * (Real.exp (Real.pi * Real.sinh
          ((k : ℝ) * h)) : ℂ)) / (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
        (sincBasis k h (deInv t) : ℂ)) -
      deSincCollocationApprox r K g yNodes M N h t i‖ ≤
      (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
        E_nys := by
  have hE : 0 ≤ E_nys := (norm_nonneg _).trans hp
  let pHat := deSincCollocationLimit r K g yNodes M N h i
  let e : ℤ → ℝ := fun k ↦ Real.exp (Real.pi * Real.sinh ((k : ℝ) * h))
  let w : ℤ → ℝ := fun k ↦ e k / (1 + e k)
  have he : ∀ k, 0 < e k := fun k ↦ Real.exp_pos _
  have hdiff : (boundaryInterp p (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      (y i (deTransform ((k : ℝ) * h)) - (r i + p * (e k : ℂ)) / (1 + (e k : ℂ))) *
      (sincBasis k h (deInv t) : ℂ)) - deSincCollocationApprox r K g yNodes M N h t i =
      (p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)) +
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), ((y i (deTransform ((k : ℝ) * h)) - yNodes k i) -
        (p - pHat) * (w k : ℂ)) * (sincBasis k h (deInv t) : ℂ) := by
    rw [deSincCollocationApprox_def]; dsimp only [pHat, e]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · simp only [boundaryInterp_def]
      field_simp [Complex.exp_ne_zero (t : ℂ)]; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ)) ≠ 0 := by
        exact_mod_cast (by linarith [he k] : 1 + e k ≠ 0)
      rw [show (w k : ℂ) = (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ) /
        (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ)) by
        dsimp [w, e]; push_cast; rfl]
      field_simp [hne]; ring
  rw [hdiff]
  have hbnd : ‖(p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ))‖ ≤ E_nys := by
    have hexp_le : ‖(Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)‖ ≤ 1 := by
      have hepos := Real.exp_pos t
      rw [show (Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ) =
        (((Real.exp t - 1) / Real.exp t : ℝ) : ℂ) by rw [← Complex.ofReal_exp]; push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by
          linarith [Real.one_le_exp ht.le]) hepos.le)]
      exact (div_le_one hepos).mpr (by linarith)
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_mul hp hexp_le (norm_nonneg _) hE).trans_eq (mul_one _)
  have hsum : ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), ((y i (deTransform ((k : ℝ) * h)) -
      yNodes k i) - (p - pHat) * (w k : ℂ)) * (sincBasis k h (deInv t) : ℂ)‖ ≤
      2 * E_nys * ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis k h (deInv t)| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hw_norm : ‖(w k : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp [w]; positivity [he k])]
      exact (div_le_one (by linarith [he k])).mpr (by linarith [he k])
    have hcoeff : ‖(y i (deTransform ((k : ℝ) * h)) - yNodes k i) - (p - pHat) * (w k : ℂ)‖ ≤
        2 * E_nys := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_sub_rev (y i _), norm_mul, norm_sub_rev p]
      linarith [hyNodes k hk, mul_le_mul hp hw_norm (norm_nonneg _) hE]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)).trans_eq (by ring)
  have hsub : ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis k h (deInv t)| ≤
      (2 / Real.pi) * (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) (by omega))
      fun _ _ _ ↦ abs_nonneg _).trans (sum_abs_sincBasis_le n hh (deInv t))
  calc ‖(p - pHat) * ((Complex.exp (t : ℂ) - 1) / Complex.exp (t : ℂ)) +
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), ((y i (deTransform ((k : ℝ) * h)) - yNodes k i) -
          (p - pHat) * (w k : ℂ)) * (sincBasis k h (deInv t) : ℂ)‖
      ≤ E_nys + 2 * E_nys * ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), |sincBasis k h (deInv t)| :=
        (norm_add_le _ _).trans (add_le_add hbnd hsum)
    _ ≤ E_nys + 2 * E_nys * ((2 / Real.pi) *
          (3 / 2 + Real.eulerMascheroniConstant + Real.log ((n : ℝ) + 1))) := by gcongr
    _ = (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
          E_nys := by ring

private lemma deBoundary_trunc_tail_bound {m : ℕ} {d α β H : ℝ}
    (hd0 : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hH : 0 < H)
    {y : Fin m → ℂ → ℂ} {r : Fin m → ℂ}
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C_tail > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n
      ∀ i : Fin m, ∀ t : ℝ, 0 < t →
        ‖deSincBoundaryApprox (y i) 0 (r i) n h t - (boundaryInterp 0 (r i) (t : ℂ) +
          ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), (y i (deTransform ((k : ℝ) * h)) -
            (r i : ℂ) / (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
            (sincBasis k h (deInv t) : ℂ))‖ ≤
          C_tail * Real.arsinh (d * (n : ℝ) / μ) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  obtain ⟨C_one, hC_one_pos, hpow1⟩ := nat_pow_mul_exp_neg_pi_div_le hd0 hμ0 zero_lt_one 1
  obtain ⟨C_beta, hC_beta_pos, hpowB⟩ := nat_pow_mul_exp_neg_pi_div_le hd0 hμ0 hβ0 1
  let R_sum : ℝ := ∑ i : Fin m, ‖r i‖
  have hRnn : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C_tail : ℝ := (2 * H) * C_one + (H * C_one + (H + R_sum) * C_beta)
  refine ⟨C_tail, by dsimp [C_tail]; positivity, fun n hn i t _ ↦ ?_⟩
  set M := deTruncM α β d n; set N := deTruncN α β d n; set h := deStep d μ n
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hMle : M ≤ n := deTruncM_le hα0 hβ0 hd0 hn
  have hNle : N ≤ n := deTruncN_le hα0 hβ0 hd0 hn
  let term : ℤ → ℂ := fun k ↦ (y i (deTransform ((k : ℝ) * h)) - (r i : ℂ) /
    (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) * (sincBasis k h (deInv t) : ℂ)
  have hsplit : deSincBoundaryApprox (y i) 0 (r i) n h t - (boundaryInterp 0 (r i) (t : ℂ) +
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), term k) =
      (∑ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term k) +
      ∑ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term k := by
    rw [deSincBoundaryApprox_def]
    simp only [zero_mul, add_zero, add_sub_add_left_eq_sub]
    have hsub1 : Finset.Icc (-(M : ℤ)) (N : ℤ) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hsd1 : Finset.Icc (-(n : ℤ)) (n : ℤ) \ Finset.Icc (-(M : ℤ)) (N : ℤ) =
        Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1) ∪ Finset.Icc ((N : ℤ) + 1) (n : ℤ) := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1))
        (Finset.Icc ((N : ℤ) + 1) (n : ℤ)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.sum_sdiff hsub1, hsd1, Finset.sum_union hdisj, add_sub_cancel_right]
  have hterm_eq : ∀ k : ℤ, term k = (y i (deTransform ((k : ℝ) * h)) *
      (1 - Complex.exp (-(deTransform ((k : ℝ) * h) : ℂ))) +
      (y i (deTransform ((k : ℝ) * h)) - r i) *
        Complex.exp (-(deTransform ((k : ℝ) * h) : ℂ))) * (sincBasis k h (deInv t) : ℂ) := by
    intro k; dsimp [term]; congr 1
    have hpos : (0 : ℝ) < 1 + Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) := by positivity
    have hne : ((1 + Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    rw [deTransform_def, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log hpos]
    push_cast; field_simp [hne]; ring
  have hreal_bd : ∀ u : ℝ, 0 < u → ‖1 - Complex.exp (-(u : ℂ))‖ ≤ min 1 u ∧
      ‖Complex.exp (-(u : ℂ))‖ = Real.exp (-u) ∧ Real.exp (-u) ≤ 1 := fun u hu ↦ by
    have h1 : 1 - Real.exp (-u) ≤ min 1 u := le_min (by linarith [Real.exp_pos (-u)])
      (by linarith [Real.add_one_le_exp (-u)])
    have hnn : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    refine ⟨?_, ?_, Real.exp_le_one_iff.mpr (by linarith)⟩
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]; exact h1
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
  have hleft_bd : ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term k‖ ≤
      (2 * H) * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)) := by
    by_cases heq : min α β = α
    · have hMeq : M = n := by
        dsimp [M]; rw [deTruncM_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd heq h')]
      have hEmp : Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmp, Finset.sum_empty, norm_zero]; positivity
    · have hμ_eq : μ = β := min_eq_right (lt_of_not_ge fun hle ↦ heq (min_eq_left hle)).le
      have hMeq : M = Nat.ceil (Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) / h) := by
        dsimp [M]; rw [deTruncM_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
      have hM_sinh : d * (n : ℝ) / α ≤ Real.sinh ((M : ℝ) * h) := by
        have hc : Real.arsinh ((β / α) * Real.sinh ((n : ℝ) * h)) ≤ (M : ℝ) * h := by
          rw [hMeq]; exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
        have hsh := (Real.sinh_arsinh _).symm.trans_le (Real.sinh_strictMono.monotone hc)
        have hnh : Real.sinh ((n : ℝ) * h) = d * (n : ℝ) / β := by
          dsimp [h]; rw [nat_mul_deStep d μ hn, Real.sinh_arsinh, hμ_eq]
        rw [hnh] at hsh; rwa [show (β / α) * (d * (n : ℝ) / β) = d * (n : ℝ) / α by
          field_simp [hα0.ne', hβ0.ne']] at hsh
      have hterm_le : ∀ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1),
          ‖term k‖ ≤ (2 * H) * Real.exp (-Real.pi * d * (n : ℝ)) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        set x := (k : ℝ) * h; set z := deTransform x
        have hz_pos : 0 < z := deTransform_pos x
        have hx_le : x ≤ -((M : ℝ) * h) := by
          have hk' : (k : ℝ) ≤ -(M : ℝ) := by exact_mod_cast (by omega : k ≤ -(M : ℤ))
          dsimp [x]; linarith [mul_le_mul_of_nonneg_right hk' hh.le]
        have hsinh_le : Real.sinh x ≤ -(d * (n : ℝ) / α) :=
          (Real.sinh_strictMono.monotone hx_le).trans (by rw [Real.sinh_neg]; linarith)
        have hexp_sinh : Real.exp (Real.pi * Real.sinh x) ≤
            Real.exp (-Real.pi * d * (n : ℝ) / α) := by
          refine Real.exp_le_exp.mpr ?_
          calc Real.pi * Real.sinh x ≤ Real.pi * -(d * (n : ℝ) / α) :=
                mul_le_mul_of_nonneg_left hsinh_le Real.pi_pos.le
            _ = -Real.pi * d * (n : ℝ) / α := by ring
        have hz_le_exp : z ≤ Real.exp (-Real.pi * d * (n : ℝ) / α) := by
          have h1 : Real.log (1 + Real.exp (Real.pi * Real.sinh x)) ≤
              Real.exp (Real.pi * Real.sinh x) :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
          exact h1.trans hexp_sinh
        have hz_le_1 : z ≤ Real.exp (-Real.pi * d * (n : ℝ)) := hz_le_exp.trans (Real.exp_le_exp.mpr
          (by
            rw [show -Real.pi * d * (n : ℝ) / α = -(Real.pi * d * (n : ℝ) / α) by ring,
              show -Real.pi * d * (n : ℝ) = -(Real.pi * d * (n : ℝ)) by ring]
            exact neg_le_neg (le_div_self (by positivity) hα0 hα1)))
        obtain ⟨h1me, he_eq, he_le1⟩ := hreal_bd z hz_pos
        have hy_z : ‖y i (z : ℂ)‖ ≤ H :=
          (hy_exp i (z : ℂ) (ofReal_mem_deDomainHol hd0 hz_pos)).trans
            (mul_le_of_le_one_right hH.le <| by
              rw [he_eq]; exact Real.rpow_le_one (Real.exp_pos _).le he_le1 hβ0.le)
        have hyr_z : ‖y i (z : ℂ) - r i‖ ≤ H * Real.exp (-Real.pi * d * (n : ℝ)) :=
          (hy_r i (z : ℂ) (ofReal_mem_deDomainHol hd0 hz_pos)).trans (by
            rw [Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
            calc H * z ^ α ≤ H * (Real.exp (-Real.pi * d * (n : ℝ) / α)) ^ α :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz_pos.le hz_le_exp hα0.le) hH.le
              _ = H * Real.exp (-Real.pi * d * (n : ℝ)) := by
                  rw [← Real.exp_mul, show (-Real.pi * d * (n : ℝ) / α) * α =
                    -Real.pi * d * (n : ℝ) by field_simp [hα0.ne']])
        rw [hterm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (norm_nonneg _)
          (abs_sincBasis_le_one k h (deInv t))).trans ?_
        have hsum_bd : ‖y i (z : ℂ) * (1 - Complex.exp (-(z : ℂ)))‖ +
            ‖(y i (z : ℂ) - r i) * Complex.exp (-(z : ℂ))‖ ≤
            (2 * H) * Real.exp (-Real.pi * d * (n : ℝ)) := by
          rw [norm_mul, norm_mul, he_eq]
          have hA := mul_le_mul hy_z (h1me.trans (min_le_right 1 z)) (norm_nonneg _) hH.le
          have hB := mul_le_mul hyr_z he_le1 (Real.exp_pos _).le (by positivity)
          linarith [hA.trans (mul_le_mul_of_nonneg_left hz_le_1 hH.le)]
        exact (norm_add_le _ _).trans hsum_bd
      have hcard : ((Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1)).card : ℝ) ≤ (n : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : (-(M : ℤ) - 1 + 1 - -(n : ℤ)).toNat ≤ n)
      calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term k‖
          ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1),
              (2 * H) * Real.exp (-Real.pi * d * (n : ℝ)) := Finset.sum_le_sum hterm_le
        _ ≤ (2 * H) * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hright_bd : ‖∑ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term k‖ ≤
      H * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)) +
        (H + R_sum) * (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ) / β) := by
    by_cases heq : min α β = α
    · have hNeq : N = Nat.ceil (Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) / h) := by
        dsimp [N]; rw [deTruncN_eq, ite_eq_left_iff.mpr (fun h' ↦ absurd heq h')]
      have hN_sinh : d * (n : ℝ) / β ≤ Real.sinh ((N : ℝ) * h) := by
        have hc : Real.arsinh ((α / β) * Real.sinh ((n : ℝ) * h)) ≤ (N : ℝ) * h := by
          rw [hNeq]; exact (div_le_iff₀ hh).mp (Nat.le_ceil _)
        have hsh := (Real.sinh_arsinh _).symm.trans_le (Real.sinh_strictMono.monotone hc)
        have hnh : Real.sinh ((n : ℝ) * h) = d * (n : ℝ) / α := by
          dsimp [h]; rw [nat_mul_deStep d μ hn, Real.sinh_arsinh]; simp only [μ, heq]
        rw [hnh] at hsh; rwa [show (α / β) * (d * (n : ℝ) / α) = d * (n : ℝ) / β by
          field_simp [hα0.ne', hβ0.ne']] at hsh
      have hterm_le : ∀ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ),
          ‖term k‖ ≤ H * Real.exp (-Real.pi * d * (n : ℝ)) +
            (H + R_sum) * Real.exp (-Real.pi * d * (n : ℝ) / β) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        set x := (k : ℝ) * h; set z := deTransform x
        have hz_pos : 0 < z := deTransform_pos x
        have hx_ge : (N : ℝ) * h ≤ x := by
          have hk' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (N : ℤ) ≤ k)
          dsimp [x]; exact mul_le_mul_of_nonneg_right hk' hh.le
        have hsinh_ge : d * (n : ℝ) / β ≤ Real.sinh x :=
          hN_sinh.trans (Real.sinh_strictMono.monotone hx_ge)
        have hez_le : Real.exp (-z) ≤ Real.exp (-Real.pi * d * (n : ℝ) / β) := by
          rw [show z = Real.log (1 + Real.exp (Real.pi * Real.sinh x)) from rfl,
            Real.exp_neg, Real.exp_log (by positivity)]
          calc (1 + Real.exp (Real.pi * Real.sinh x))⁻¹
              ≤ (Real.exp (Real.pi * Real.sinh x))⁻¹ :=
                inv_anti₀ (Real.exp_pos _) (by linarith)
            _ = Real.exp (-(Real.pi * Real.sinh x)) := (Real.exp_neg _).symm
            _ ≤ Real.exp (-Real.pi * d * (n : ℝ) / β) := by
                refine Real.exp_le_exp.mpr ?_
                calc -(Real.pi * Real.sinh x)
                    ≤ -(Real.pi * (d * (n : ℝ) / β)) :=
                      neg_le_neg (mul_le_mul_of_nonneg_left hsinh_ge Real.pi_pos.le)
                  _ = -Real.pi * d * (n : ℝ) / β := by ring
        obtain ⟨h1me, he_eq, he_le1⟩ := hreal_bd z hz_pos
        have hy_z : ‖y i (z : ℂ)‖ ≤ H * Real.exp (-Real.pi * d * (n : ℝ)) :=
          (hy_exp i (z : ℂ) (ofReal_mem_deDomainHol hd0 hz_pos)).trans (by
            rw [he_eq]
            calc H * Real.exp (-z) ^ β
                ≤ H * (Real.exp (-Real.pi * d * (n : ℝ) / β)) ^ β :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hez_le
                    hβ0.le) hH.le
              _ = H * Real.exp (-Real.pi * d * (n : ℝ)) := by
                  rw [← Real.exp_mul, show (-Real.pi * d * (n : ℝ) / β) * β =
                    -Real.pi * d * (n : ℝ) by field_simp [hβ0.ne']])
        have hyr_z : ‖y i (z : ℂ) - r i‖ ≤ H + R_sum := by
          have hy1 : ‖y i (z : ℂ)‖ ≤ H := (hy_exp i (z : ℂ)
            (ofReal_mem_deDomainHol hd0 hz_pos)).trans (mul_le_of_le_one_right hH.le (by
              rw [he_eq]; exact Real.rpow_le_one (Real.exp_pos _).le he_le1 hβ0.le))
          have hri : ‖r i‖ ≤ R_sum := Finset.single_le_sum (fun j _ ↦ norm_nonneg (r j))
            (Finset.mem_univ i)
          exact (norm_sub_le _ _).trans (add_le_add hy1 hri)
        rw [hterm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (norm_nonneg _)
          (abs_sincBasis_le_one k h (deInv t))).trans ?_
        have hA : ‖y i (z : ℂ) * (1 - Complex.exp (-(z : ℂ)))‖ ≤
            H * Real.exp (-Real.pi * d * (n : ℝ)) := by
          rw [norm_mul]
          exact (mul_le_mul hy_z (h1me.trans (min_le_left 1 z)) (norm_nonneg _)
            (by positivity)).trans_eq (mul_one _)
        have hB : ‖(y i (z : ℂ) - r i) * Complex.exp (-(z : ℂ))‖ ≤
            (H + R_sum) * Real.exp (-Real.pi * d * (n : ℝ) / β) := by
          rw [norm_mul, he_eq]
          exact mul_le_mul hyr_z hez_le (Real.exp_pos _).le
            (by have : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity)
        exact (norm_add_le _ _).trans (add_le_add hA hB)
      have hcard : ((Finset.Icc ((N : ℤ) + 1) (n : ℤ)).card : ℝ) ≤ (n : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (by omega : ((n : ℤ) + 1 - ((N : ℤ) + 1)).toNat ≤ n)
      have hnn : 0 ≤ H * Real.exp (-Real.pi * d * (n : ℝ)) +
          (H + R_sum) * Real.exp (-Real.pi * d * (n : ℝ) / β) := by
        have : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity
      calc ‖∑ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term k‖
          ≤ ∑ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), ‖term k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ),
              (H * Real.exp (-Real.pi * d * (n : ℝ)) +
                (H + R_sum) * Real.exp (-Real.pi * d * (n : ℝ) / β)) := Finset.sum_le_sum hterm_le
        _ ≤ (n : ℝ) * (H * Real.exp (-Real.pi * d * (n : ℝ)) +
              (H + R_sum) * Real.exp (-Real.pi * d * (n : ℝ) / β)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hnn
        _ = _ := by ring
    · have hNeq : N = n := by
        dsimp [N]; rw [deTruncN_eq, ite_eq_right_iff.mpr fun h' ↦ absurd h' heq]
      have hEmp : Finset.Icc ((N : ℤ) + 1) (n : ℤ) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hEmp, Finset.sum_empty, norm_zero]
      have : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow1' : (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ)) ≤
      C_one * Real.arsinh (d * (n : ℝ) / μ) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
    have h1 := hpow1 n hn; simp only [pow_one, div_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_self (Real.arsinh_pos_iff.mpr (by positivity)).le (by exact_mod_cast hn))
      hC_one_pos.le) (Real.exp_pos _).le)
  have hpowB' : (n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ) / β) ≤
      C_beta * Real.arsinh (d * (n : ℝ) / μ) *
        Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
    have h1 := hpowB n hn; simp only [pow_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_self (Real.arsinh_pos_iff.mpr (by positivity)).le (by exact_mod_cast hn))
      hC_beta_pos.le) (Real.exp_pos _).le)
  have hRnn : 0 ≤ R_sum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖deSincBoundaryApprox (y i) 0 (r i) n h t -
        (boundaryInterp 0 (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), term k)‖
      ≤ ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (-(M : ℤ) - 1), term k‖ +
          ‖∑ k ∈ Finset.Icc ((N : ℤ) + 1) (n : ℤ), term k‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (2 * H) * ((n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ))) +
          (H * ((n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ))) +
            (H + R_sum) * ((n : ℝ) * Real.exp (-Real.pi * d * (n : ℝ) / β))) := by
        linarith [hleft_bd, hright_bd]
    _ ≤ (2 * H) * (C_one * Real.arsinh (d * (n : ℝ) / μ) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))) +
          (H * (C_one * Real.arsinh (d * (n : ℝ) / μ) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))) +
            (H + R_sum) * (C_beta * Real.arsinh (d * (n : ℝ) / μ) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)))) := by
        gcongr
    _ = C_tail * Real.arsinh (d * (n : ℝ) / μ) *
          Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
        dsimp [C_tail]; ring

/-! ### 3. Main DE-Sinc-Collocation Theorems (`\label{thm:DE-Sinc-collocation}`) -/

/-- **DE-Sinc-collocation convergence theorem** (`\label{thm:DE-Sinc-collocation}`): for all
`0 < α ≤ 1` and all `β > 0`, under the hypotheses of `thm_deSinc_Nystrom` together with Hölder
boundary decay toward `r` at `0` and `0` at `∞` on `deDomainHol d`, `deSincCollocationApprox`
with `(M, N) = (deTruncM α β d n, deTruncN α β d n)` converges at rate
`O((C + CHat * ‖B⁻¹‖) * arsinh(d n / μ) * log(n + 1) * exp(-π d n / arsinh(d n / μ)))`. -/
theorem thm_deSinc_collocation {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes M N h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  set μ := min α β; have hμ0 : 0 < μ := lt_min hα0 hβ0
  have hμ1 : μ ≤ 1 := (min_le_left α β).trans hα1
  obtain ⟨C_n, hC_n_pos, CHat_n, hCHat_n_pos, hnys⟩ := thm_deSinc_Nystrom hd0 hd hα0 hα1 hβ0
    hMK hcy hcg hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq
  obtain ⟨H', hH'_pos, hy_r', hy_exp'⟩ :=
    hoelder_exponent_normalize hd0 hd hα0 hα1 hβ0 hH hy_r hy_exp
  obtain ⟨C_tail, hC_tail_pos, htail_bd⟩ :=
    deBoundary_trunc_tail_bound hd0 hα0 hα1 hβ0 hH hy_r hy_exp
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsin_lt : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hsin_pos],
      by nlinarith [Real.pi_pos, hsin_lt]⟩
  have hcD_pos : 0 < cD d / Real.log (1 + cD d) := by
    have hc1 : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
    exact div_pos (by linarith) (Real.log_pos (by linarith))
  have hcosd : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have hars_d : 0 < Real.arsinh (d / μ) := Real.arsinh_pos_iff.mpr (div_pos hd0 hμ0)
  have h1m : 0 < 1 - Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) := by
    have hlt : Real.exp (-2 * Real.pi * d / Real.arsinh (d / μ)) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hd0]) hars_d)
    linarith
  have hconst_pos : 0 < deSincConstExact 1 d μ := by rw [deSincConstExact_def]; positivity
  let C_bd : ℝ := (H' / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
    ((cD d / Real.log (1 + cD d)) ^ μ + 1) * deSincConstExact 1 d μ
  have hC_bd_pos : 0 < C_bd := by dsimp [C_bd]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hγ_pos : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  let K_st : ℝ := ((Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi) / Real.log 2 +
    4 / Real.pi
  have hK_st_pos : 0 < K_st := by dsimp [K_st]; positivity
  refine ⟨C_bd / (Real.arsinh (d / μ) * Real.log 2) + C_tail / Real.log 2 + K_st * C_n,
    by positivity, K_st * CHat_n, by positivity, ?_⟩
  intro n hn; dsimp only
  set M := deTruncM α β d n; set N := deTruncN α β d n
  set h := deStep d (min α β) n; set B := deSincNystromSystemMatrix K M N h
  intro hB yNodes hsys i t ht
  have hh : 0 < h := deStep_pos hd0 hμ0 hn
  have hars_pos : 0 < Real.arsinh (d * (n : ℝ) / μ) :=
    Real.arsinh_pos_iff.mpr (div_pos (mul_pos hd0 (Nat.cast_pos.mpr hn)) hμ0)
  set S := Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ))
  set R_ars := Real.arsinh (d * (n : ℝ) / μ) * S
  have hS_nn : 0 ≤ S := (Real.exp_pos _).le
  have hR_nn : 0 ≤ R_ars := mul_nonneg hars_pos.le hS_nn
  set E_nys := (C_n + CHat_n * ‖B⁻¹‖) * R_ars
  have hE_nys_nn : 0 ≤ E_nys := by dsimp [E_nys]; positivity
  have hnys_pt : ∀ s : ℝ, 0 < s →
      ‖y i (s : ℂ) - deSincNystromApprox r K g yNodes M N h s i‖ ≤ E_nys := fun s hs ↦ by
    have h1 := hnys n hn hB yNodes hsys i s hs
    simpa [M, N, h, B, E_nys, R_ars, S, μ, mul_assoc] using h1
  have hp_bd : ‖deSincCollocationLimit r K g yNodes M N h i - 0‖ ≤ E_nys :=
    norm_sub_deSincCollocationLimit_le r K g yNodes M N hh y hβ0 i hnys_pt
      (fun s hs ↦ hy_exp i (s : ℂ) (ofReal_mem_deDomainHol hd0 hs))
  have hyNodes_bd : ∀ j ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
      ‖yNodes j i - y i (deTransform ((j : ℝ) * h))‖ ≤ E_nys := fun j hj ↦ by
    have hcol := (deNystrom_system_iff_collocation r K g yNodes M N hh).mp hsys i j hj
    rw [hcol, norm_sub_rev]
    exact hnys_pt (deTransform ((j : ℝ) * h)) (deTransform_pos _)
  have hpert := de_collocation_perturbation_bound hn (deTruncM_le hα0 hβ0 hd0 hn)
    (deTruncN_le hα0 hβ0 hd0 hn) hh ht y r K g yNodes i 0 hyNodes_bd hp_bd
  simp only [zero_mul, add_zero] at hpert
  have htail_i : ‖deSincBoundaryApprox (y i) 0 (r i) n h t -
      (boundaryInterp 0 (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        (y i (deTransform ((k : ℝ) * h)) - (r i : ℂ) /
          (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
        (sincBasis k h (deInv t) : ℂ))‖ ≤ C_tail * R_ars := by
    simpa [M, N, h, R_ars, S, μ, mul_assoc] using htail_bd n hn i t ht
  have hbd_i : ‖y i (t : ℂ) - deSincBoundaryApprox (y i) 0 (r i) n h t‖ ≤ C_bd * S := by
    have hy_r'' : ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H' * ‖z‖ ^ μ := hy_r' i
    have hy_exp'' : ∀ z ∈ deDomainHol d, ‖y i z - 0‖ ≤ H' * ‖Complex.exp (-z)‖ ^ μ :=
      fun z hz ↦ by simpa only [sub_zero] using hy_exp' i z hz
    have h1 := thm_deSinc_boundary_hoelder hd0 hd hH'_pos hμ0 hμ1 (hy_diff i) hy_r'' hy_exp'' hn
      ht
    simpa [h, C_bd, S] using h1
  have htri1 : ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes M N h t i‖ ≤
      C_bd * S + C_tail * R_ars +
        (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
          E_nys := by
    calc ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes M N h t i‖
        ≤ ‖y i (t : ℂ) - deSincBoundaryApprox (y i) 0 (r i) n h t‖ +
            ‖deSincBoundaryApprox (y i) 0 (r i) n h t -
              deSincCollocationApprox r K g yNodes M N h t i‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖y i (t : ℂ) - deSincBoundaryApprox (y i) 0 (r i) n h t‖ +
            (‖deSincBoundaryApprox (y i) 0 (r i) n h t -
                (boundaryInterp 0 (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
                  (y i (deTransform ((k : ℝ) * h)) - (r i : ℂ) /
                    (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
                  (sincBasis k h (deInv t) : ℂ))‖ +
              ‖(boundaryInterp 0 (r i) (t : ℂ) + ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
                  (y i (deTransform ((k : ℝ) * h)) - (r i : ℂ) /
                    (1 + (Real.exp (Real.pi * Real.sinh ((k : ℝ) * h)) : ℂ))) *
                  (sincBasis k h (deInv t) : ℂ)) -
                deSincCollocationApprox r K g yNodes M N h t i‖) :=
          add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ C_bd * S + (C_tail * R_ars +
            (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi) *
              E_nys) := add_le_add hbd_i (add_le_add htail_i hpert)
      _ = _ := by ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hars_div : 1 ≤ Real.arsinh (d * (n : ℝ) / μ) / Real.arsinh (d / μ) :=
    (one_le_div hars_d).mpr (Real.arsinh_strictMono.monotone
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right hd0.le hn1) hμ0.le))
  have hlog_div : 1 ≤ Real.log ((n : ℝ) + 1) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by linarith))
  have h1_le : C_bd * S ≤
      (C_bd / (Real.arsinh (d / μ) * Real.log 2)) * Real.log ((n : ℝ) + 1) * R_ars := by
    have hmul : 1 ≤ (Real.arsinh (d * (n : ℝ) / μ) / Real.arsinh (d / μ)) *
        (Real.log ((n : ℝ) + 1) / Real.log 2) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hmul hC_bd_pos.le
    rw [mul_one] at h2
    exact (mul_le_mul_of_nonneg_right h2 hS_nn).trans_eq
      (by dsimp [R_ars]; field_simp [hars_d.ne', hlog2_pos.ne'])
  have h2_le : C_tail * R_ars ≤ (C_tail / Real.log 2) * Real.log ((n : ℝ) + 1) * R_ars :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC_tail_pos.le hlog_div)
      hR_nn).trans_eq (by ring)
  have hst_le : 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) /
      Real.pi ≤ K_st * Real.log ((n : ℝ) + 1) := by
    have hc_nn : 0 ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi := by positivity
    calc 1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) / Real.pi
        = (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi * 1 +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by field_simp [Real.pi_ne_zero]; ring
      _ ≤ (Real.pi + 6 + 4 * Real.eulerMascheroniConstant) / Real.pi *
            (Real.log ((n : ℝ) + 1) / Real.log 2) +
            (4 / Real.pi) * Real.log ((n : ℝ) + 1) := by gcongr
      _ = K_st * Real.log ((n : ℝ) + 1) := by dsimp [K_st]; ring
  have h3_le : (1 + (6 + 4 * Real.eulerMascheroniConstant + 4 * Real.log ((n : ℝ) + 1)) /
      Real.pi) * E_nys ≤ K_st * Real.log ((n : ℝ) + 1) * E_nys :=
    mul_le_mul_of_nonneg_right hst_le hE_nys_nn
  exact (htri1.trans (add_le_add (add_le_add h1_le h2_le) h3_le)).trans_eq
    (by dsimp [E_nys, R_ars]; ring)

/-- ODE-hypothesis form of `thm_deSinc_collocation` (`\label{thm:DE-Sinc-collocation}`). -/
theorem thm_deSinc_collocation_of_ode {m : ℕ} {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_cont : ∀ i : Fin m, ContinuousOn (fun t : ℝ ↦ y i (t : ℂ)) (Set.Ici 0))
    (hy_init : ∀ i : Fin m, y i 0 = r i)
    (hy_ode : ∀ i : Fin m, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin m, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t)
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h → ∀ i : Fin m, ∀ t : ℝ, 0 < t →
          ‖y i (t : ℂ) - deSincCollocationApprox r K g yNodes M N h t i‖ ≤
            (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
              Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) :=
  thm_deSinc_collocation hd0 hd hα0 hα1 hβ0 hMK hcy hcg hH hK_diff hK_bd hy_diff hy_bd
    hg_diff hg_bd (volterra_eq_of_ode_de hd0 hα0 hα1 hβ0 hMK hcy hcg hK_diff hK_bd hy_diff
      hy_bd hg_diff hg_bd hy_cont hy_init hy_ode) hy_r hy_exp

/-- Uniform $\max_{1 \le i \le m} \sup_{t \in (0, \infty)}$ form of `thm_deSinc_collocation`
(`\label{thm:DE-Sinc-collocation}`). -/
theorem thm_deSinc_collocation_max_sSup {m : ℕ} (hm : 0 < m) {d α β M_K c_y c_g H : ℝ}
    (hd0 : 0 < d) (hd : d < Real.pi / 2) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hMK : 0 < M_K) (hcy : 0 < c_y) (hcg : 0 < c_g) (hH : 0 < H)
    {K : ℂ → Matrix (Fin m) (Fin m) ℂ} {y : Fin m → ℂ → ℂ} {g : ℂ → Fin m → ℂ} {r : Fin m → ℂ}
    (hK_diff : ∀ i j : Fin m, DifferentiableOn ℂ (fun z ↦ K z i j) (deDomainHol d))
    (hK_bd : ∀ i j : Fin m, ∀ z ∈ deDomainHol d, ‖K z i j‖ ≤ M_K)
    (hy_diff : ∀ i : Fin m, DifferentiableOn ℂ (y i) (deDomainHol d))
    (hy_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖y i z‖ ≤ c_y * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hg_diff : ∀ i : Fin m, DifferentiableOn ℂ (fun z ↦ g z i) (deDomainHol d))
    (hg_bd : ∀ i : Fin m, ∀ z ∈ deDomainHol d,
      ‖g z i‖ ≤ c_g * ‖z / (1 + z)‖ ^ (α - 1) * ‖Complex.exp (-z)‖ ^ β)
    (hy_eq : ∀ i : Fin m, ∀ t : ℝ, 0 < t → y i (t : ℂ) = r i + ∫ s in (0 : ℝ)..t,
      ((∑ k : Fin m, K (s : ℂ) i k * y k (s : ℂ)) + g (s : ℂ) i))
    (hy_r : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z - r i‖ ≤ H * ‖z‖ ^ α)
    (hy_exp : ∀ i : Fin m, ∀ z ∈ deDomainHol d, ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ β) :
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let μ := min α β; let M := deTruncM α β d n; let N := deTruncN α β d n
      let h := deStep d μ n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det → ∀ yNodes : ℤ → Fin m → ℂ,
        B *ᵥ deNystromVec M yNodes = deNystromRhs r g M N h →
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          (fun i ↦ sSup (Set.range fun t : Set.Ioi (0 : ℝ) ↦
            ‖y i (t.1 : ℂ) - deSincCollocationApprox r K g yNodes M N h t.1 i‖)) ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh (d * (n : ℝ) / μ) * Real.log ((n : ℝ) + 1) *
            Real.exp (-Real.pi * d * (n : ℝ) / Real.arsinh (d * (n : ℝ) / μ)) := by
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hpt⟩ := thm_deSinc_collocation hd0 hd hα0 hα1 hβ0
    hMK hcy hcg hH hK_diff hK_bd hy_diff hy_bd hg_diff hg_bd hy_eq hy_r hy_exp
  refine ⟨C, hC_pos, CHat, hCHat_pos, fun n hn hB yNodes hsys ↦ Finset.sup'_le _ _ fun i _ ↦
    csSup_le ⟨_, ⟨⟨1, zero_lt_one⟩, rfl⟩⟩ (Set.forall_mem_range.mpr fun t ↦ ?_)⟩
  have h1 := hpt n hn; dsimp only at h1
  exact h1 hB yNodes hsys i t.1 t.2

/-! ### 4. Standing-Hypothesis Non-Vacuity Witness -/

/-- Coupled `m = 1` non-vacuity witness for `thm_deSinc_collocation_of_ode`: `y(t) = e^{-t}`
solves `y'(t) = -(1/20) e^{-t} y(t) + (-e^{-t} + (1/20) e^{-2t})`, `y(0) = 1` on `[0, ∞)`
with all `deDomainHol (1 / 2)` analyticity and Hölder decay assumptions (`α = 1`, `β = 1`,
`d = 1 / 2`), `IsUnit B.det` holds for all `n ≥ 1`, and `deSincCollocationApprox` converges at
rate `O((C + CHat * ‖B⁻¹‖) * arsinh((1/2) n) * log(n + 1) * exp(-π (1/2) n / arsinh((1/2) n)))`. -/
theorem deSincCollocation_witness :
    let K : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun z _ _ ↦ -(1 / 20 : ℂ) * Complex.exp (-z)
    let y : Fin 1 → ℂ → ℂ := fun _ z ↦ Complex.exp (-z)
    let g : ℂ → Fin 1 → ℂ := fun z _ ↦ -Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))
    let r : Fin 1 → ℂ := fun _ ↦ 1
    ∃ C > 0, ∃ CHat > 0, ∀ n : ℕ, 1 ≤ n →
      let M := deTruncM 1 1 (1 / 2) n; let N := deTruncN 1 1 (1 / 2) n
      let h := deStep (1 / 2) 1 n; let B := deSincNystromSystemMatrix K M N h
      IsUnit B.det ∧ ∀ t : ℝ, 0 < t →
        ‖y 0 (t : ℂ) -
            deSincCollocationApprox r K g (deNystromSol r K g M N h) M N h t 0‖ ≤
          (C + CHat * ‖B⁻¹‖) * Real.arsinh ((1 / 2 : ℝ) * (n : ℝ)) * Real.log ((n : ℝ) + 1) *
            Real.exp (-Real.pi * (1 / 2 : ℝ) * (n : ℝ) /
              Real.arsinh ((1 / 2 : ℝ) * (n : ℝ))) := by
  intro K y g r
  have hd0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hd : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_ge : (1 / 2 : ℝ) < Real.cos ((Real.pi / 2) * Real.sin (1 / 2)) := by
    have hsin_nn : 0 ≤ Real.sin (1 / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
    simpa [Real.cos_pi_div_three] using Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, Real.sin_le (by norm_num : (0 : ℝ) ≤
        1 / 2)] : (Real.pi / 2) * Real.sin (1 / 2) < Real.pi / 3)
  have hexp_dom : ∀ z ∈ deDomainHol (1 / 2), ‖Complex.exp (-z)‖ ≤ 2 := fun z hz ↦
    (norm_exp_neg_le_of_mem_deDomainHol hd0 hd hz).trans
      (by rw [div_le_iff₀ (by linarith)]; linarith)
  have h120 : ‖(1 / 20 : ℂ)‖ = 1 / 20 := by rw [norm_div, norm_one]; norm_num
  have hK_bd : ∀ i j : Fin 1, ∀ z ∈ deDomainHol (1 / 2), ‖K z i j‖ ≤ 1 / 10 := fun _ _ z hz ↦ by
    dsimp [K]; rw [norm_mul, norm_neg, h120]; linarith [hexp_dom z hz]
  have hg_bd : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2),
      ‖g z i‖ ≤ (11 / 10 : ℝ) * ‖z / (1 + z)‖ ^ ((1 : ℝ) - 1) * ‖Complex.exp (-z)‖ ^ (1 : ℝ) :=
    fun _ z hz ↦ by
      simp only [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]
      have h2 : Complex.exp (-(2 * z)) = Complex.exp (-z) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hle := hexp_dom z hz; dsimp [g]
      calc ‖-Complex.exp (-z) + (1 / 20 : ℂ) * Complex.exp (-(2 * z))‖
          ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (‖Complex.exp (-z)‖ * ‖Complex.exp (-z)‖) := by
            refine (norm_add_le _ _).trans_eq ?_; rw [norm_neg, norm_mul, h2, norm_mul, h120]
        _ ≤ ‖Complex.exp (-z)‖ + (1 / 20 : ℝ) * (2 * ‖Complex.exp (-z)‖) := by gcongr
        _ = (11 / 10 : ℝ) * ‖Complex.exp (-z)‖ := by ring
  have hy_init : ∀ i : Fin 1, y i 0 = r i := fun _ ↦ by simp [y, r]
  have hy_ode : ∀ i : Fin 1, ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ y i (s : ℂ))
      ((∑ k : Fin 1, K (t : ℂ) i k * y k (t : ℂ)) + g (t : ℂ) i) t := fun _ t _ ↦ by
    refine (((Complex.hasDerivAt_exp (-(t : ℂ))).comp (t : ℂ)
      (hasDerivAt_id (t : ℂ)).neg).comp_ofReal).congr_deriv ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, K, y, g]
    rw [show -(2 * (t : ℂ)) = -(t : ℂ) + -(t : ℂ) by ring, Complex.exp_add]; ring
  let H : ℝ := max 1 (cD (1 / 2) / Real.log (1 + cD (1 / 2)))
  have hH_ge1 : 1 ≤ H := le_max_left 1 _
  have hy_r : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2), ‖y i z - r i‖ ≤ H * ‖z‖ ^ (1 : ℝ) :=
    fun _ z hz ↦ by
      dsimp [y, r]; rw [norm_sub_rev, Real.rpow_one]
      exact (norm_one_sub_exp_neg_le_of_mem_deDomainHol_maki hd0 hd hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg z))
  have hy_exp : ∀ i : Fin 1, ∀ z ∈ deDomainHol (1 / 2),
      ‖y i z‖ ≤ H * ‖Complex.exp (-z)‖ ^ (1 : ℝ) := fun _ z _ ↦ by
    dsimp [y]; rw [Real.rpow_one]; exact le_mul_of_one_le_left (norm_nonneg _) hH_ge1
  obtain ⟨C, hC_pos, CHat, hCHat_pos, hmain⟩ := thm_deSinc_collocation_of_ode (r := r) hd0 hd
    zero_lt_one le_rfl zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one
    (by norm_num : (0 : ℝ) < 11 / 10) (lt_of_lt_of_le zero_lt_one hH_ge1)
    (fun _ _ ↦ by dsimp [K]; fun_prop) hK_bd (fun _ ↦ by dsimp [y]; fun_prop)
    (fun _ z _ ↦ by simp [y]) (fun _ ↦ by dsimp [g]; fun_prop) hg_bd
    (fun _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ))).continuousOn)
    hy_init hy_ode hy_r hy_exp
  obtain ⟨_, _, _, _, hw⟩ := deSincNystrom_witness
  refine ⟨C, hC_pos, CHat, hCHat_pos, fun n hn ↦ ?_⟩
  have hB : IsUnit (deSincNystromSystemMatrix K (deTruncM 1 1 (1 / 2) n)
      (deTruncN 1 1 (1 / 2) n) (deStep (1 / 2) 1 n)).det := (hw n hn).1
  refine ⟨hB, fun t ht ↦ ?_⟩
  set M := deTruncM 1 1 (1 / 2) n; set N := deTruncN 1 1 (1 / 2) n
  have hmin : min (1 : ℝ) 1 = 1 := min_self 1
  have hB' : IsUnit (deSincNystromSystemMatrix K M N (deStep (1 / 2) (min (1 : ℝ) 1) n)).det := by
    rw [hmin]; exact hB
  have hpt := hmain n hn hB' _ (deNystrom_sol_spec r K g M N _ hB') 0 t ht
  rw [hmin, div_one] at hpt; exact hpt

end Papers.arxiv_2306_15175
